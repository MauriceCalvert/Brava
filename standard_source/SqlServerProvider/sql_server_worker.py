"""SQL Server provider for the Brava SQL v1 pipe protocol."""

from decimal import Decimal
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Sql"))
from sql_worker_protocol import (
    GREETING, batch_reply, parameter, read_requests, reject,
    statement_arguments, statement_result, write_frame,
)


SQL_TOKEN = re.compile(
    r"\s+|--[^\r\n]*|/\*|'(?:[^']|'')*'|\[(?:[^\]]|\]\])*\]|"
    r'"(?:[^"]|"")*"|[\w@$#]+|[^\s]', re.UNICODE
)
COMMENT_BOUNDARY = re.compile(r"/\*|\*/")
START_WORDS = {"SELECT", "INSERT", "UPDATE", "DELETE", "WITH", "CREATE", "ALTER", "DROP"}
BLOCKED_WORDS = {
    "BEGIN", "COMMIT", "ROLLBACK", "SAVE", "EXEC", "EXECUTE", "USE", "GO",
    "IMPLICIT_TRANSACTIONS", "XACT_ABORT", "NOCOUNT", "ANSI_DEFAULTS", "FMTONLY",
    "OPENQUERY", "OPENROWSET", "OPENDATASOURCE", "BACKUP", "RESTORE", "DBCC",
    "SHUTDOWN", "RECONFIGURE", "CHECKPOINT", "KILL", "REORGANIZE", "RESUMABLE",
}


def sql_tokens(text):
    at = 0
    while at < len(text):
        match = SQL_TOKEN.match(text, at)
        token = match.group()
        at = match.end()
        if token == "/*":
            depth = 1
            for boundary in COMMENT_BOUNDARY.finditer(text, at):
                depth += 1 if boundary.group() == "/*" else -1
                if depth == 0:
                    at = boundary.end()
                    break
            if depth:
                raise ValueError("unterminated SQL comment")
        elif token.isspace() or token.startswith("--"):
            continue
        elif token in {"'", '"', "["}:
            raise ValueError("unterminated SQL literal or identifier")
        else:
            yield token.upper()


def validate_statement(text):
    if len(text.encode("utf-8")) > 65_536 or "\x00" in text:
        raise ValueError("statement text is too large or contains NUL")
    tokens = list(sql_tokens(text))
    if tokens and tokens[-1] == ";":
        tokens.pop()
    if not tokens or tokens[0] not in START_WORDS or ";" in tokens or BLOCKED_WORDS.intersection(tokens):
        raise ValueError("expected a single data statement or local table or index DDL")
    if tokens[0] in {"CREATE", "ALTER", "DROP"}:
        index = 1
        if tokens[0] == "CREATE":
            while index < len(tokens) and tokens[index] in {"UNIQUE", "CLUSTERED", "NONCLUSTERED"}:
                index += 1
        if index >= len(tokens) or tokens[index] not in {"TABLE", "INDEX"}:
            raise ValueError("only table and index DDL is supported")


def exact_decimal(text):
    value = Decimal(text)
    _, digits, exponent = value.as_tuple()
    scale = max(0, -exponent)
    precision = max(len(digits) + max(0, exponent), scale)
    if precision > 38:
        raise ValueError("SQL Server decimal precision exceeds 38 digits")
    return value


def run_statement(connection, sql, parameters, wants_rows, limit):
    cursor = connection.cursor()
    try:
        cursor.execute(sql, parameters)
        result = statement_result(cursor, wants_rows, limit)
        if cursor.nextset():
            raise ValueError("multiple SQL Server results from one statement")
        return result
    finally:
        cursor.close()


def prepare(request):
    sql, params, wants_rows = statement_arguments(request)
    validate_statement(sql)
    return sql, tuple(parameter(value, exact_decimal) for value in params), wants_rows


def configure(connection):
    cursor = connection.cursor()
    try:
        cursor.execute("SET XACT_ABORT ON; SET NOCOUNT OFF; SET QUOTED_IDENTIFIER ON")
    finally:
        cursor.close()


def serve(connection_variable, source, target):
    write_frame(target, GREETING)
    try:
        requests = [prepare(request) for request in read_requests(source)]
    except (ValueError, ArithmeticError, RecursionError) as failure:
        reject(target, str(failure))
        return
    connection_string = os.environ.get(connection_variable)
    if not connection_string:
        reject(target, "SQL Server connection environment variable is unset")
        return
    try:
        import pyodbc
    except ImportError:
        reject(target, "SQL Server worker requires pyodbc and an ODBC driver")
        return
    pyodbc.pooling = False
    try:
        connection = pyodbc.connect(connection_string, autocommit=False, timeout=5)
    except pyodbc.Error:
        reject(target, "SQL Server connection failed")
        return
    try:
        try:
            configure(connection)
            response = batch_reply(requests, lambda request, limit: run_statement(connection, *request, limit))
        except pyodbc.Error as failure:
            # A failed rollback leaves the outcome unknown. Keep connection
            # strings and driver diagnostics out of wire replies and logs.
            connection.rollback()
            state = failure.args[0] if failure.args else ""
            reason = "SQL Server rejected the batch"
            if isinstance(state, str) and re.fullmatch(r"[A-Z0-9]{5}", state):
                reason += f" (SQLSTATE {state})"
            reject(target, reason)
            return
        except (ValueError, ArithmeticError) as failure:
            connection.rollback()
            reject(target, str(failure))
            return
        connection.commit()
        write_frame(target, response)
    finally:
        connection.close()


if __name__ == "__main__":
    try:
        serve(sys.argv[1], sys.stdin.buffer, sys.stdout.buffer)
    except Exception:
        # A failure completing the transaction or its reply produces EOF.
        # Driver exceptions here can include sensitive connection data.
        sys.exit(1)

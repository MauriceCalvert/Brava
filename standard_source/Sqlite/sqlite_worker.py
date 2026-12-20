"""SQLite provider for the Brava SQL v1 pipe protocol."""

from pathlib import Path
import sqlite3
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Sql"))
from sql_worker_protocol import (
    GREETING, MAX_FRAME, batch_reply, parameter, read_frame, read_requests, reject,
    statement_arguments, statement_result, write_frame,
)


def reject_decimal(_text):
    raise ValueError("SQLite requires an explicit text or scaled integer convention for exact decimals")


def authorise(action, _first, _second, _database, _origin):
    if action in {sqlite3.SQLITE_TRANSACTION, sqlite3.SQLITE_SAVEPOINT,
                  sqlite3.SQLITE_ATTACH, sqlite3.SQLITE_DETACH, sqlite3.SQLITE_PRAGMA}:
        return sqlite3.SQLITE_DENY
    return sqlite3.SQLITE_OK


def run_statement(connection, request, size_left):
    sql, params, wants_rows = statement_arguments(request)
    cursor = connection.execute(sql, tuple(parameter(value, reject_decimal) for value in params))
    try:
        return statement_result(cursor, wants_rows, size_left)
    finally:
        cursor.close()


def execute_batch(connection, requests):
    connection.execute("BEGIN")
    connection.set_authorizer(authorise)
    try:
        return batch_reply(requests, lambda statement, limit: run_statement(connection, statement, limit))
    finally:
        connection.set_authorizer(None)


def serve(database, source, target):
    write_frame(target, GREETING)
    try:
        requests = read_requests(source)
        connection = sqlite3.connect(database, isolation_level=None, timeout=1.0)
    except (ValueError, sqlite3.Error, RecursionError) as failure:
        reject(target, str(failure))
        return
    try:
        connection.setlimit(sqlite3.SQLITE_LIMIT_LENGTH, MAX_FRAME)
        connection.setlimit(sqlite3.SQLITE_LIMIT_SQL_LENGTH, 65_536)
        connection.execute("PRAGMA foreign_keys=ON")
        try:
            response = execute_batch(connection, requests)
        except (sqlite3.Error, ValueError, OverflowError, RecursionError) as failure:
            if connection.in_transaction:
                connection.execute("ROLLBACK")
            reject(target, str(failure))
            return
        # A commit exception or a failure to write the acknowledgement is
        # deliberately left to the client to classify as an unknown outcome.
        connection.execute("COMMIT")
        write_frame(target, response)
    finally:
        connection.close()


if __name__ == "__main__":
    serve(sys.argv[1], sys.stdin.buffer, sys.stdout.buffer)

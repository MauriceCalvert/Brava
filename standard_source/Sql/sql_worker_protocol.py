"""Shared wire framing and value codecs for the Brava SQL v1 workers."""

from decimal import Decimal
import json
import math
import re


GREETING = b"brava-sql/1"
MAX_FRAME = 1_048_576
MAX_STATEMENTS = 32
MAX_PARAMETERS = 128
MAX_COLUMNS = 128
MAX_ROWS = 256
MAX_INTEGER = (1 << 63) - 1
MIN_INTEGER = -(1 << 63)
DECIMAL = re.compile(r"-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?")
RESULT_PREFIX = b'{"status":"complete","results":['


def read_frame(source):
    length = 0
    for index in range(3):
        raw = source.read(1)
        if not raw:
            raise ValueError("incomplete frame prefix")
        octet = raw[0]
        length |= (octet & 127) << (7 * index)
        if octet < 128:
            if length > MAX_FRAME or (index and octet == 0):
                raise ValueError("invalid frame length")
            payload = source.read(length)
            if len(payload) != length:
                raise ValueError("incomplete frame payload")
            return payload
    raise ValueError("overlong frame prefix")


def write_frame(target, payload):
    length = len(payload)
    if length > MAX_FRAME:
        raise ValueError("response exceeds frame limit")
    prefix = bytearray()
    while length >= 128:
        prefix.append((length & 127) | 128)
        length >>= 7
    prefix.append(length)
    target.write(prefix)
    target.write(payload)
    target.flush()


def encode(value):
    return json.dumps(value, ensure_ascii=False, allow_nan=False, separators=(",", ":")).encode("utf-8")


def unique_members(pairs):
    members = dict(pairs)
    if len(members) != len(pairs):
        raise ValueError("duplicate JSON member")
    return members


def read_requests(source):
    requests = json.loads(read_frame(source).decode("utf-8"), object_pairs_hook=unique_members)
    if not isinstance(requests, list) or not 1 <= len(requests) <= MAX_STATEMENTS:
        raise ValueError("invalid statement count")
    return requests


def statement_arguments(request):
    if not isinstance(request, dict) or set(request) != {"sql", "params", "rows"}:
        raise ValueError("invalid statement")
    sql, parameters, wants_rows = request["sql"], request["params"], request["rows"]
    if not isinstance(sql, str) or not sql or type(wants_rows) is not bool:
        raise ValueError("invalid statement text or mode")
    if not isinstance(parameters, list) or len(parameters) > MAX_PARAMETERS:
        raise ValueError("invalid parameter list or too many parameters")
    return sql, parameters, wants_rows


def parameter(value, exact_decimal):
    if value is None or isinstance(value, str):
        return value
    if type(value) is int and MIN_INTEGER <= value <= MAX_INTEGER:
        return value
    if not isinstance(value, dict) or len(value) != 1:
        raise ValueError("invalid parameter")
    if "blob" in value:
        octets = value["blob"]
        if not isinstance(octets, list) or any(type(item) is not int or not 0 <= item < 256 for item in octets):
            raise ValueError("invalid binary parameter")
        return bytes(octets)
    if "real" in value and isinstance(value["real"], str) and DECIMAL.fullmatch(value["real"]):
        real = float(value["real"])
        if math.isfinite(real):
            return real
    if "decimal" in value and isinstance(value["decimal"], str) and DECIMAL.fullmatch(value["decimal"]):
        return exact_decimal(value["decimal"])
    raise ValueError("invalid parameter")


def cell(value):
    if value is None or isinstance(value, str):
        return value
    if type(value) is bool:
        return int(value)
    if type(value) is int and MIN_INTEGER <= value <= MAX_INTEGER:
        return value
    if isinstance(value, (bytes, bytearray)):
        return {"blob": list(value)}
    if isinstance(value, float) and math.isfinite(value):
        return {"real": repr(value)}
    if isinstance(value, Decimal) and value.is_finite():
        return {"decimal": str(value)}
    raise ValueError("result value has no SQL wire representation")


def statement_result(cursor, wants_rows, size_left):
    if bool(cursor.description) != wants_rows:
        raise ValueError("statement result does not match its requested mode")
    columns = [column[0] for column in cursor.description] if wants_rows else []
    if len(columns) > MAX_COLUMNS:
        raise ValueError("result has too many columns")
    limit = size_left
    rows = []
    if wants_rows:
        for row in cursor:
            if len(rows) >= MAX_ROWS:
                raise ValueError("result has too many rows")
            encoded_row = encode([cell(value) for value in row])
            size_left -= len(encoded_row) + 1
            if size_left < 0:
                raise ValueError("response exceeds frame limit")
            rows.append(encoded_row)
    header = (b'{"columns":' + encode(columns)
              + b',"affected":' + str(max(0, cursor.rowcount)).encode("ascii"))
    result = header + b',"rows":[' + b','.join(rows) + b']}'
    if len(result) > limit:
        raise ValueError("response exceeds frame limit")
    return result


def batch_reply(requests, execute):
    results = []
    remaining = MAX_FRAME - len(RESULT_PREFIX) - 2
    for statement in requests:
        if results:
            remaining -= 1
        result = execute(statement, remaining)
        remaining -= len(result)
        if remaining < 0:
            raise ValueError("response exceeds frame limit")
        results.append(result)
    return RESULT_PREFIX + b','.join(results) + b']}'


def reject(target, reason):
    write_frame(target, encode({"status": "rejected", "reason": reason[:512]}))

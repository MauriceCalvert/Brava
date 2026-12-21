## 17.40 Sql

<!-- R-17-SQL-1, normal -->
`Sql` exposes `execute`, `query`, and `transaction`. Each takes a
`SqlProvider` and an absolute deadline. The provider identifies a
`Service.WorkerProgram` implementing the SQL wire protocol. Statements
carry SQL text, positional `SqlValue` parameters, and a flag selecting
whether rows are expected. SQL syntax belongs to the selected engine.
A transaction submits an ordered batch on one database connection and
commits only after all statements and their bounded results succeed.
An individual query or execute is a batch of one. Workers may open a
fresh database connection for each batch.

<!-- R-17-SQL-2, normal -->
A `StatementResult` contains column names in query order, typed rows,
and an affected-row count. `SqlValue` represents null, signed 64-bit
integer, text, bytes, finite approximate real, and exact decimal. The
last two carry decimal spelling as text. A provider can reject a type
it cannot bind faithfully. `Rejected` means the provider rejected the
batch without committing it. A failed transport after submission, or
an invalid reply, produces `OutcomeUnknown`. `InvalidRequest` and
`ServiceUnavailable` describe local rejection before submission.

<!-- R-17-SQL-3, normal -->
Version 1 starts with the greeting `brava-sql/1`. Request and reply
frames carry UTF-8 JSON. A request is an array of statement objects
with `sql`, `params`, and `rows` members. Each statement contains one
SQL statement. A successful reply has `status` equal to `complete` and
`results` in statement order. Each result has `columns`, `rows`, and
`affected` members. A definite rejection has `status` equal to
`rejected` and a `reason` string. Each of these object shapes has
exactly the listed members. SQL parameters and row cells use JSON
null, integer and string directly. A one-member object with `blob`,
`real`, or `decimal` carries a byte array, finite real spelling, or
exact decimal spelling respectively. Limits are 1 MiB per frame, 32
statements, 128 parameters or columns per statement, and 256 result
rows per statement.

<!-- R-17-SQL-4, normal -->
`Sqlite.sqlite_provider` constructs a provider for the supplied Python
interpreter, SQLite worker script, database path, and environment. The
worker uses the interpreter's SQLite library in its own process. It
opens one connection per batch and controls transaction boundaries.
Explicit transaction control, attachment changes, and `PRAGMA`
statements are rejected in a batch. Exact decimals require an explicit
SQLite schema convention such as text or scaled integers. The SQLite
worker rejects `SqlDecimal` parameters.

<!-- R-17-SQL-5, normal -->
`SqlServerProvider.sql_server_provider` constructs a provider for the supplied
Python interpreter, SQL Server worker script, connection environment
variable name, and environment. The worker uses `pyodbc` and a SQL
Server ODBC driver in its own process. It reads the connection string
from the named environment variable and opens one connection per batch.
Applications supply trusted SQL text and bind data as positional
parameters. The worker accepts supported queries, data changes, and
transactional table or index DDL. It rejects explicit transaction control,
resumable index operations, index reorganisation, and multiple results
from a statement. Rollback follows SQL Server semantics for generated
identity and sequence values. SQL Server `bit` results map to
`SqlInt` values of zero or one. SQL Server decimal parameters
support precision up to 38. A failed commit or an unconfirmed rollback
leaves the batch outcome unknown.

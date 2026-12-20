# database.brava — Compile-Time Validated SQL

## What this example is

A school administration programme that demonstrates brava's approach to SQL databases: the programmer writes SQL, the compiler validates it against a DDL schema file at compile time.

The example includes CRUD operations, JOIN queries, aggregate queries, and transactional enrolment — all with compile-time checking of table names, column names, column types, parameter bindings, and result-set coverage.


## Why this example exists

brava does not attempt to translate query chains into SQL at runtime (the LINQ-to-SQL / Entity Framework approach). That requires expression trees, runtime translation, and opaque failure modes ("this LINQ expression cannot be translated").

Instead, the programmer writes SQL directly. The compiler reads a DDL schema file checked into source control and validates every SQL string at compile time:

- Every table name is verified
- Every column name is verified
- Column types are checked against brava group fields
- SELECT results must cover the target group
- Parameters (`@name`) must match the provided params
- Typos are caught with "did you mean?" suggestions

SQL that passes the compiler is structurally correct. The database is never contacted with broken SQL.


## Structure

A package (or gateway) is a directory (§12.6), so the example is a directory:

| Section | Name | File | Pure? | Purpose |
|---------|------|------|-------|---------|
| 1 | `SqlServer`, `SqlServerMocked` | `SqlServer/`, `SqlServerMocked/` | No (`is separate` slots and their provider) | Thin wrapper over the database driver: connect, query, execute |
| 2 | `Db` | `Db/db.brava` | No (package) | Typed database access: `query`, `execute`, `Connection`, `Transaction`, `Row` |
| 3 | `SchoolTypes` | `SchoolTypes/school_types.brava` | Yes (package) | Groups matching schema tables: Student, Course, Enrolment |
| 4 | `SchoolRepository` | `SchoolRepository/school_repository.brava` | No (package) | All SQL queries with compile-time validation; row mapping |
| 5 | Query chains (future) | `database.brava` | — | Commented-out phase 2: `.where().select()` on `Table(T)` |
| 6 | `main` | `database.brava` | No (function) | Demo: add students, update scores, enrol, query |

`SqlServer`'s signatures use Brava types (R-16-HWTYPE-2). Driver handles are opaque named ranges. The driver operations are `is separate` slots (§12.14), and the build manifest binds their provider (R-12-IMPL-5). This example binds `SqlServerMocked`, a scripted stand-in that answers `main`'s queries with the rows the school database would hold, so the program builds and runs without a server and its output is deterministic. A production build can bind a Brava provider that exchanges messages with a separate ODBC worker through a gateway (R-16-TRAP-7).


## brava features demonstrated

### Compile-time SQL validation

Every SQL string is parsed by the compiler against the DDL schema. Given this code with four errors:

```
SELECT id, surname, first_nam, score, active
FROM student
WHERE id = @student_id
```

The compiler reports (all at compile time):
1. Unknown column `first_nam` — did you mean `first_name`?
2. Query result does not cover all fields of `Student` — missing: `email`
3. Parameter `@student_id` not found in params — available: `"id"`
4. Parameter `"id"` not used in query — query uses: `@student_id`

### Parameterised queries (injection-safe by construction)

The SQL string and parameter values are always sent separately. There is no function that sends unparameterised SQL. Injection is structurally impossible.

### Type-as-argument pattern

`query(c, Student, SQL, params, student_from_row)` passes the `Student` group as a type argument (`of: type R`, R-11-TYPEPARAM-1). The compiler checks that the SELECT columns match the group's fields. The last argument is the top-level function (§11.7) that maps one result row — its columns as text, in SELECT order — to a `Student`.

### Partial group mapping

Different queries on the same table can use different groups. `Student` has all columns; `StudentSummary` has only `surname`, `first_name`, `score`. The compiler checks each query individually.

### JOIN result groups

`StudentEnrolment` maps to a JOIN query, not a single table. The compiler validates column names against all tables in the FROM/JOIN clause.

### Transactions with `with` (S10.5)

```
with txn: Transaction = transaction(c)
    execute(txn, ENROL_SQL, ...)
    execute(txn, UPDATE_SQL, ...)
    commit(txn)
end with
```

If a panic occurs between INSERT and UPDATE, `release()` rolls back the transaction. If commit succeeds, the rollback in `release()` is a no-op.

### Releasable for connection lifecycle

`Connection` is `Releasable`. The `with` block guarantees `disconnect()` is called on all exit paths.


## The schema

```sql
CREATE TABLE student (
    id          INT PRIMARY KEY IDENTITY,
    surname     VARCHAR(50) NOT NULL,
    first_name  VARCHAR(50) NOT NULL,
    email       VARCHAR(100) NOT NULL,
    score       INT NOT NULL DEFAULT 0,
    active      BIT NOT NULL DEFAULT 1
);

CREATE TABLE course (
    id          INT PRIMARY KEY IDENTITY,
    name        VARCHAR(100) NOT NULL,
    credits     INT NOT NULL,
    department  VARCHAR(50) NOT NULL
);

CREATE TABLE enrolment (
    student_id  INT NOT NULL REFERENCES student(id),
    course_id   INT NOT NULL REFERENCES course(id),
    grade       VARCHAR(2),
    enrolled    DATE NOT NULL,
    PRIMARY KEY (student_id, course_id)
);
```


## Phase 2: query chains (future)

The same `.where().order_by().select()` syntax that works on `List(T)` would also work on `Table(T)`. The compiler would translate the chain to SQL at compile time — no expression trees, no runtime provider, no runtime surprises.

brava is better positioned for this than C# because the query chain is an AST node at compile time. The compiler walks its own AST, emits a SQL string constant, and rejects untranslatable expressions at compile time. The two approaches (hand-written SQL and query chains) would coexist.


## Expected output

With `SqlServerMocked` bound by `manifest.brava`:

```
Top students: 3
  Baker, Nina: 93
  Adams, John: 85
  Carter, Lucy: 78
Students with surname B*: 1
Found: Lucy Carter
  Mathematics: 3 courses, 18 credits
  Physics: 2 courses, 8 credits
Average score: 85
```

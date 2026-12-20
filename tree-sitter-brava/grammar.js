// grammar.js — Tree-sitter grammar for the brava programming language.
//
// Reference: brava.ebnf (authoritative; mirrored in summary.md) and the Go
// parser in llvm_compiler/parse/, which decides what code is accepted where
// the two differ. The normative text is docs/spec/*.md.
//
// This grammar is an editor grammar: it accepts the union of the EBNF and
// the forms the Go parser accepts, and leaves to the checker what the
// checker rejects (the `1` that is the only number of a unit expression,
// the operator-mixing rule of R-09-MIX-*, and the like). Statement
// boundaries are newlines in Brava; tree-sitter sees none, so a few
// constructs that the Go parser separates by a line end are resolved here
// by precedence (a `unit` / `scale` after a type's bounds is its measure
// clause, never the next declaration).
//
// Conventions:
//   _name  = hidden rule (does not appear in syntax tree)
//   name   = named node (appears in tree, available to queries)
//
// brava naming (§1.1, brava.ebnf "Identifiers"):
//   lowercase_name    → variable, function, parameter   (lc_id)
//   UPPERCASE_NAME    → constant, two or more characters  (UC_ID)
//   MixedCase         → type, class, group, contract, package, unit (Type_id)
//   T                 → type parameter: one capital letter (TYPE_PARAM)
//
// Contextual words (R-01-CONTEXTUAL-1) — `all`, `some`, `next`, `unit`,
// `scale`, `to`, `pi`, `modulo`, `centred`, `as`, `code`, `except`, `invariant`, `provides`,
// `separate`, `exported`, `intrinsic`, `impure`, `panics`, `timeout`,
// `overflow` — are string tokens extracted against the `word` token:
// tree-sitter lexes one as a keyword only in a parse state that admits
// it, and as a lowercase_identifier everywhere else, so `xs.all(p)`,
// `round(x, to = T)` and a variable named `scale` keep their meaning.

/// <reference types="tree-sitter-cli/dsl" />
// @ts-check

// Precedence, loosest first (brava.ebnf §6, R-09-PREC-1). `and`, `or`,
// `xor` and `implies` share one tier: mixing two of them needs
// parentheses (R-09-MIX-*), which the checker enforces.
const PREC = {
  QUANT:      0,   // all/some x in xs: body — the body extends to the right
  BOOL:       1,   // and or xor implies
  NOT:        2,   // not
  COMPARE:    3,   // == <> < > <= >= in
  RANGE:      4,   // ..
  CONCAT:     5,   // &
  TO:         6,   // x to U (unit conversion, §2.14)
  ADD:        7,   // + -
  MUL:        8,   // * /
  UNARY:      9,   // - + (prefix)
  EXP:       10,   // **  (right-assoc)
  POSTFIX:   11,   // . [] ? ?. '
  CALL:      12,   // f(...), T(...)
  UNIT:      13,   // * / ** inside a unit expression: binds before `to` ends
};

module.exports = grammar({
  name: 'brava',

  extras: $ => [/\s/, $.comment],

  word: $ => $.lowercase_identifier,

  supertypes: $ => [$._expression, $._statement, $._declaration, $._type_expr],

  inline: $ => [$._declaration_or_statement],

  conflicts: $ => [
    // A bodyless `function …` inside a gateway body can be a
    // `function_declaration` either in the body's repeat or as a nested
    // `_declaration`; resolved by lookahead.
    [$._declaration, $.gateway_declaration],
    // A bare identifier statement: `x` alone is an expression statement
    // (`_identifier`), but `x = …` / `x, y = …` is an assignment target.
    [$._identifier, $.assignment_target],
    // `type X is Type_id …` — the Type_id can be a range-bound
    // expression (`range_type_def`), a subtype base (`subtype_type_def`),
    // the first member of a union, or a parameterised type; resolved by
    // what follows. Also `A.B` (qualified name) against `A.f` / `A.MAX`
    // (member of a package).
    [$._identifier, $._type_name],
    [$._identifier, $.dotted_name],
    // `type X is ( A …` — an enumeration / variant list `(A, B(x: T))`
    // against a parenthesised range bound `(A)..B`.
    [$._identifier, $.enum_member],
    [$._literal, $.enum_member],
    // `Foo(Bar)` — parameterised type vs constructor call (same syntax),
    // reachable in a range bound and in every constructor expression;
    // the argument is a type or a value until the token after `)`.
    [$._identifier, $._type_expr],
    [$._expression, $._type_name],
    // `A.B` followed by `.`: a longer qualified name, or a member of it.
    [$.dotted_name],
    // A type's bounds followed by `unit` / `scale`: the measure clause.
    [$.range_type_def],
    [$.delta_type_def],
    [$.digits_type_def],
  ],

  rules: {

    // ================================================================
    // Source file (brava.ebnf §1)
    // ================================================================

    // source_file = package_decl | program_unit. A package file is one
    // package_declaration, which is a `_declaration`; the program form
    // admits the rest.
    source_file: $ => repeat($._top_level_item),

    _top_level_item: $ => choice(
      $.use_clause,
      $._declaration,
      $.function_definition,
      $.variable_declaration,
      $.constant_declaration,
      $.named_number,
    ),

    // ================================================================
    // Identifiers (brava.ebnf "Identifiers", §1.1)
    // ================================================================

    lowercase_identifier: _ => /[a-z][a-z0-9]*(_[a-z0-9]+)*/,
    // UC_ID: two or more characters (TRUE, FALSE, NONE included).
    uppercase_identifier: _ => /[A-Z]([A-Z0-9]|_[A-Z0-9])+/,
    // Type_id: mixed case, no `_`, two or more characters.
    type_identifier: _ => /[A-Z][A-Z0-9]*[a-z][A-Za-z0-9]*/,
    // TYPE_PARAM: a single capital letter, a whole token (R-01-IDENT_CASE-13).
    type_parameter: _ => /[A-Z]/,

    // The discard sink `_` (LHS, destructure and for-variable positions).
    discard: _ => '_',

    _identifier: $ => choice(
      $.lowercase_identifier,
      $.uppercase_identifier,
      $.type_identifier,
    ),

    dotted_name: $ => seq(
      $.type_identifier,
      repeat1(seq('.', $.type_identifier)),
    ),

    _type_name: $ => choice($.type_identifier, $.dotted_name),

    // ================================================================
    // Use clause
    // ================================================================

    use_clause: $ => seq('use', sep1($._type_name, ',')),

    // ================================================================
    // Declarations (brava.ebnf §2)
    // ================================================================

    _declaration: $ => choice(
      $.type_declaration,
      $.group_declaration,
      $.class_declaration,
      $.contract_declaration,
      $.package_declaration,
      $.gateway_declaration,
      $.function_declaration,
      $.unit_declaration,
      $.scale_declaration,
    ),

    // `type X is …` covers every kind: range, subtype, delta, digits,
    // enumeration (and variant list), code enumeration, union of
    // existing types, and a named parameterised type (`List(Byte)`,
    // R-02-NO_ANON-1).
    type_declaration: $ => seq(
      'type',
      field('name', $.type_identifier),
      optional($.type_parameters),
      'is',
      field('definition', $._type_definition),
    ),

    _type_definition: $ => choice(
      $.range_type_def,
      $.subtype_type_def,
      $.delta_type_def,
      $.digits_type_def,
      $.enum_type_def,
      $.code_enum_type_def,
      $.union_type_def,
      // `type Bytes is List(Byte)`: the same tokens as a constructor
      // call, which wins the `Foo(` shift in every expression; it is a
      // type definition when no `..` follows.
      alias($.constructor_expression, $.parameterized_type),
    ),

    // `type Index is 0..999`, `type Digit is "0".."9" except "5"`,
    // `type Millimetres is 0..60_000 unit Millimetre`.
    range_type_def: $ => prec.right(seq(
      field('low', $._expression), '..', field('high', $._expression),
      optional($.except_clause),
      optional($.measure),
    )),

    // `type PositiveIndex is Index 1..999` — subtype of a base type; it
    // has its base's unit (no measure clause). `Index -1..5` also reads as
    // a range from `Index - 1`; the subtype is the reading (Go parser).
    subtype_type_def: $ => prec.dynamic(1, seq(
      field('base', $._type_name),
      field('low', $._expression), '..', field('high', $._expression),
      optional($.except_clause),
    )),

    // Ada-style fixed-point exact-decimal: `delta D a..b` where D is a
    // real literal of the form 10^-K (R-02-DELTA-POWER-OF-10).
    // On a modular scale the type writes no range: `delta D scale S`
    // (R-02-MOD-2).
    delta_type_def: $ => prec.right(seq(
      'delta', field('delta', $.real_literal),
      choice(
        seq(
          field('low', $._expression), '..', field('high', $._expression),
          optional($.measure),
        ),
        seq('scale', field('scale', $._type_name)),
      ),
    )),

    // IEEE float: `digits N a..b`, the range mandatory (R-02-FLOAT-RANGE).
    // N is an integer literal or a named number: an expression here would
    // swallow a negative low bound (`digits 6 -1e38..1e38`).
    // The one form without bounds is `digits N scale S` on a modular scale
    // (R-02-MOD-2).
    digits_type_def: $ => prec.right(seq(
      'digits', field('digits', choice($.integer_literal, $.uppercase_identifier)),
      choice(
        seq(
          field('low', $._expression), '..', field('high', $._expression),
          optional($.measure),
        ),
        seq('scale', field('scale', $._type_name)),
      ),
    )),

    // `except` takes one value or run, or a parenthesised list of them
    // (R-02-EXCEPT-1).
    except_clause: $ => seq(
      'except',
      choice(
        prec(1, seq('(', sep1($._expression, ','), ')')),
        $._expression,
      ),
    ),

    // The measure clause of a range, delta or digits type (§2.14.2):
    // `unit U` makes its values quantities, `scale S` points on a scale.
    measure: $ => choice(
      seq('unit', field('unit', $.unit_expression)),
      seq('scale', field('scale', $._type_name)),
    ),

    // Enumeration and variant list (§2.5, §5.2): `(Red, Green)`,
    // `Comparable (Six, Seven)`, `(Clubs as "♣", "a".."z")`,
    // `(Circle(r: Radius), Empty)`. A list in which some member carries
    // data is a union of new variants; the two share this node.
    enum_type_def: $ => seq(
      optional(choice('Comparable', 'Cyclic')),
      '(',
      sep1(choice($.enum_member, $.union_variant), ','),
      ')',
    ),

    enum_member: $ => choice(
      seq($.type_identifier, optional(seq('as', $.string_literal))),
      seq($.string_literal, optional(seq('..', $.string_literal))),
    ),

    union_variant: $ => seq(
      $.type_identifier,
      '(', sep1($.field_def, ','), ')',
    ),

    // `code` enumeration (R-02-CODE-1): `code (0..127 except 92, Tab as 9)`.
    code_enum_type_def: $ => seq(
      optional('Comparable'),
      'code',
      '(',
      sep1($.code_entry, ','),
      ')',
    ),

    code_entry: $ => choice(
      seq(
        $._integer,
        optional(seq('..', $._integer)),
        optional($.except_clause),
      ),
      seq($.type_identifier, 'as', $._integer),
    ),

    // A union of existing types: `A | B | C` (R-05-SYNTAX-1).
    union_type_def: $ => seq(
      $._type_name,
      repeat1(seq('|', $._type_name)),
    ),

    // ================================================================
    // Units of measure (brava.ebnf §2.1a, spec §2.14)
    // ================================================================

    // `unit Metre as "m"`, `unit Newton as "N" is Kilogram * Metre / Second ** 2`.
    unit_declaration: $ => seq(
      'unit',
      field('name', $.type_identifier),
      optional(seq('as', field('symbol', $.string_literal))),
      optional(seq('is', field('definition', $.unit_definition))),
    ),

    // `scale Celsius as "°C" unit Kelvin`,
    // `scale Fahrenheit as "°F" unit Rankine from Celsius - 32 * Rankine`,
    // `scale Compass as "°" unit Degree modulo 360 * Degree` (a circle,
    // R-02-MOD-1; `centred` puts its residues in (-P/2, P/2]).
    scale_declaration: $ => seq(
      'scale',
      field('name', $.type_identifier),
      optional(seq('as', field('symbol', $.string_literal))),
      'unit', field('unit', $.unit_expression),
      optional(seq(
        'modulo', field('period', $.unit_definition),
        optional('centred'),
      )),
      optional(seq(
        'from',
        field('origin', $._type_name),
        field('operator', choice('+', '-')),
        field('offset', $.unit_definition),
      )),
    ),

    // A unit expression (R-02-UNIT-4) and a unit definition (R-02-UNIT-2)
    // share one shape here. The definition also takes real and integer
    // literals, named numbers and `pi`; a unit expression's only number is
    // `1`, which the checker enforces.
    unit_expression: $ => $._unit_expression,
    unit_definition: $ => $._unit_expression,

    _unit_expression: $ => choice(
      $._unit_term,
      $.unit_binary_expression,
    ),

    unit_binary_expression: $ => prec.left(PREC.UNIT, seq(
      field('left', $._unit_expression),
      field('operator', choice('*', '/')),
      field('right', $._unit_term),
    )),

    _unit_term: $ => choice(
      $._unit_atom,
      $.unit_power_expression,
    ),

    unit_power_expression: $ => prec(PREC.UNIT, seq(
      field('base', $._unit_atom),
      '**',
      field('power', $.unit_power),
    )),

    _unit_atom: $ => choice(
      // A unit; after `to`, a unit or a scale. Lower than `dotted_name`
      // so `Si.Metre` stays one name.
      prec(-1, $.type_identifier),
      $.dotted_name,
      $.type_parameter,          // the unit of a type parameter (R-11-TYPEPARAM-5)
      $.uppercase_identifier,    // named number or quantity (definitions)
      $.integer_literal,         // `1`, the unit one; any integer in a definition
      $.real_literal,            // definitions only
      $.pi,                      // definitions only: π exactly
      $.unit_parenthesized,
    ),

    pi: _ => 'pi',

    unit_parenthesized: $ => seq('(', $._unit_expression, ')'),

    // An exponent is an integer or a fraction `(p/q)`.
    unit_power: $ => choice(
      seq(optional('-'), $.integer_literal),
      seq('(', optional('-'), $.integer_literal, '/', $.integer_literal, ')'),
    ),

    // ================================================================
    // Groups
    // ================================================================

    group_declaration: $ => seq(
      'group',
      field('name', $.type_identifier),
      optional($.type_parameters),
      'is',
      optional($.contract_list),
      repeat($.field_def),
      repeat($.invariant_clause),
      'end', $.type_identifier,
    ),

    field_def: $ => seq(
      field('name', $.lowercase_identifier),
      ':',
      field('type', $._type_expr),
      optional(seq('=', field('default', $._expression))),
    ),

    // A group invariant (§4.8); `invariant` is contextual.
    invariant_clause: $ => seq('invariant', $._expression),

    contract_list: $ => sep1($._contract_item, ','),

    _contract_item: $ => seq(
      $.type_identifier,
      optional(seq('(', sep1($._identifier, ','), ')')),
    ),

    // ================================================================
    // Classes
    // ================================================================

    // `is` is optional on a class with no contracts; members before the
    // first zone keyword are public (Go parser).
    class_declaration: $ => seq(
      'class',
      field('name', $.type_identifier),
      optional($.type_parameters),
      optional(seq('is', optional($.contract_list))),
      optional('external'),
      repeat(choice('private', 'public', $._class_member)),
      'end', $.type_identifier,
    ),

    _class_member: $ => choice(
      $.constructor_declaration,
      $.field_def,
      $.function_definition,
      $.yield_function_definition,
      $.function_declaration,
      $.constant_field,
      $.type_declaration,
      $.group_declaration,
      $.class_declaration,
      $.callback_declaration,
      $.use_clause,
    ),

    constant_field: $ => seq(
      field('name', $.uppercase_identifier),
      ':',
      field('type', $._type_expr),
      optional(seq('=', $._expression)),
    ),

    // Constructors (§7.4): `require` only, a body of field assignments;
    // `from old: Name` first makes a template constructor (§7.4.2).
    constructor_declaration: $ => seq(
      'constructor',
      field('name', $.type_identifier),
      '(',
      optional(sep1(choice($.parameter, $.template_parameter), ',')),
      ')',
      repeat($.require_clause),
      'is',
      repeat($._declaration_or_statement),
      'end', $.type_identifier,
    ),

    template_parameter: $ => seq(
      'from',
      field('name', $.lowercase_identifier),
      ':',
      field('type', $.type_identifier),
    ),

    // ================================================================
    // Contracts
    // ================================================================

    contract_declaration: $ => seq(
      'contract',
      field('name', $.type_identifier),
      optional($.contract_composition),
      'is',
      repeat(choice($.function_declaration, $.function_definition)),
      'end', $.type_identifier,
    ),

    contract_composition: $ => seq(
      'is',
      sep1($._type_name, ','),
    ),

    // ================================================================
    // Packages
    // ================================================================

    // Zones may repeat in any order (Go parser); `use` clauses come first.
    package_declaration: $ => seq(
      'package',
      field('name', $._type_name),
      optional($.provides_clause),
      'is',
      repeat(choice('public', 'internal', 'private', $._package_member)),
      'end', $._type_name,
    ),

    // `provides P` (§12.14): the unit provides P's `is separate` slots.
    provides_clause: $ => seq('provides', $._type_name),

    _package_member: $ => choice(
      $._declaration,
      $.function_definition,
      $.external_function,
      $.separate_function,
      $.variable_declaration,
      $.constant_declaration,
      $.named_number,
      $.callback_declaration,
      $.layout_declaration,
      $.use_clause,
    ),

    // Named number (finding #232): a typeless UPPERCASE numeric constant,
    // or a named quantity (R-02-NAMEDNUM-6).
    named_number: $ => seq(
      field('name', $.uppercase_identifier),
      '=',
      field('value', $._expression),
    ),

    // ================================================================
    // Gateways
    // ================================================================

    gateway_declaration: $ => seq(
      'gateway',
      field('name', $.type_identifier),
      optional($.provides_clause),
      'is',
      repeat(choice(
        $.use_clause,
        $._declaration,
        $.function_definition,
        $.external_function,
        $.separate_function,
        $.callback_declaration,
        $.layout_declaration,
        $.variable_declaration,
        $.constant_declaration,
        $.named_number,
      )),
      'end', $.type_identifier,
    ),

    // Gateway bindings: `is external [lib sym]` binds a C function (or the
    // brava runtime when both strings are omitted); `is intrinsic "name"`
    // an LLVM intrinsic.
    external_function: $ => seq(
      $._function_header,
      'is',
      choice(
        seq('external', optional(seq($.string_literal, $.string_literal))),
        seq('intrinsic', repeat1($.string_literal)),
      ),
    ),

    // Separate body (§11.1.3): supplied by a provider unit at link.
    separate_function: $ => seq(
      $._function_header,
      'is',
      'separate',
    ),

    callback_declaration: $ => seq(
      'callback',
      field('name', $.lowercase_identifier),
      '(',
      optional(sep1($.parameter, ',')),
      ')',
      optional(seq('return', $._type_expr)),
      // R-16-CB-14
      optional(seq('overflow', choice('block', 'drop', 'overwrite'))),
    ),

    // Layout declaration (§16.11). The body syntax is provisional
    // (R-16-LAYOUT-3) and the EBNF has no production yet: the Go parser
    // keeps each line as its words, and so does this rule.
    layout_declaration: $ => seq(
      'layout',
      field('name', $.type_identifier),
      'is',
      repeat(choice(
        $._identifier,
        $.type_parameter,
        $._integer,
        $.real_literal,
        $.string_literal,
        '..', ':', ',', '(', ')', '[', ']', '=', '@', '.', '-', '+', '*', '/',
      )),
      'end', $.type_identifier,
    ),

    // ================================================================
    // Functions (brava.ebnf §3)
    // ================================================================

    // The header shared by every function form. The Go parser takes the
    // `require` and `ensure` clauses in any order.
    _function_header: $ => seq(
      'function',
      field('name', choice($.lowercase_identifier, $.operator_name)),
      $.parameter_list,
      optional($.return_type),
      optional($.panics_clause),
      repeat(choice($.require_clause, $.ensure_clause)),
    ),

    // Signature only (forward declaration, contract member).
    function_declaration: $ => $._function_header,

    // `is exported "symbol"` (§16.8, R-16-CEXP-1) makes a gateway
    // function a C symbol; `exported` is contextual after `is`.
    function_definition: $ => seq(
      $._function_header,
      'is',
      optional(seq('exported', field('symbol', $.string_literal))),
      repeat($._declaration_or_statement),
      'end', choice($.lowercase_identifier, $.operator_name),
    ),

    yield_function_definition: $ => seq(
      'function',
      field('name', $.lowercase_identifier),
      $.parameter_list,
      'yield', sep1($._type_expr, ','),
      repeat(choice($.require_clause, $.ensure_clause)),
      'is',
      repeat($._declaration_or_statement),
      'end', $.lowercase_identifier,
    ),

    operator_name: _ => token(seq('"', choice(
      '+', '-', '*', '/', '**',
      '==', '<>', '<', '>', '<=', '>=',
      '&', '[]',
    ), '"')),

    parameter_list: $ => seq(
      '(',
      optional(sep1($.parameter, ',')),
      ')',
    ),

    // `[mutable] name: T`, or `name: type U` taking a type argument
    // (R-11-TYPEPARAM-1). A default (`= expr`) parses and is rejected by
    // the checker (R-11-NODEFAULT-1).
    parameter: $ => choice(
      seq(
        optional('mutable'),
        field('name', $.lowercase_identifier),
        ':',
        field('type', $._type_expr),
        optional(seq('=', field('default', $._expression))),
      ),
      seq(
        field('name', $.lowercase_identifier),
        ':',
        'type',
        field('type', $._type_param_def),
      ),
    ),

    return_type: $ => seq(
      'return',
      sep1($._type_expr, ','),
    ),

    // `require`/`ensure` accept an expression or the literal `none`.
    require_clause: $ => seq('require', choice($._expression, 'none')),

    ensure_clause: $ => seq('ensure', choice($._expression, 'none')),

    // `panics none`, or a list of catchable panic types (`is separate`).
    panics_clause: $ => seq('panics', choice('none', sep1($._type_name, '|'))),

    // ================================================================
    // Type expressions (brava.ebnf §4)
    // ================================================================

    _type_expr: $ => choice(
      $.type_identifier,
      $.dotted_name,
      $.parameterized_type,
      $.reference_type,
      $.function_type,
      $.type_parameter,
      $.constrained_type_param,
    ),

    // `List(T)`, `Map(K, V)`, `BoundedList(Sample, 256)`,
    // `BoundedString(MAX_NAME)`, `Position(xs)`; an Iterable/Iterator may
    // state its effects (R-06-ITER-EFFECT-1).
    parameterized_type: $ => prec.right(seq(
      $._type_name,
      '(',
      sep1($._type_param_arg, ','),
      ')',
      optional('impure'),
      optional($.fn_type_panics),
    )),

    fn_type_panics: $ => seq('panics', choice('none', 'any', sep1($._type_name, '|'))),

    // A type, a static capacity (literal or named number), or the List
    // binding of `Position(xs)` (R-02-POS-1).
    _type_param_arg: $ => choice(
      $._type_expr,
      $._integer,
      $.uppercase_identifier,
      $.lowercase_identifier,
    ),

    // `T: Comparable`, `T: Numeric unit Metre` (R-07-PARAM-5, R-11-TYPEPARAM-5).
    // The `unit` clause binds to the parameter, not to a `unit` declaration
    // that follows.
    constrained_type_param: $ => prec.right(seq(
      $.type_parameter,
      ':',
      $._type_name,
      optional(seq('unit', field('unit', $.unit_expression))),
    )),

    reference_type: $ => seq('@', $._type_expr),

    // A function type states its effects (R-11-FNTYPE-1).
    function_type: $ => prec.right(seq(
      'function',
      '(',
      optional(sep1($._type_expr, ',')),
      ')',
      optional(seq('return', $._type_expr)),
      optional('impure'),
      optional($.fn_type_panics),
    )),

    type_parameters: $ => seq(
      '(',
      sep1($._type_param_def, ','),
      ')',
    ),

    _type_param_def: $ => choice(
      $.type_parameter,
      $.constrained_type_param,
    ),

    // ================================================================
    // Statements (brava.ebnf §5)
    // ================================================================

    _declaration_or_statement: $ => choice(
      $._statement,
      $.use_clause,
    ),

    _statement: $ => choice(
      $.variable_declaration,
      $.constant_declaration,
      $.mutable_declaration,
      $.assignment,
      $.compound_assignment,
      $.if_statement,
      $.case_statement,
      $.while_statement,
      $.for_statement,
      $.return_statement,
      $.yield_statement,
      $.yield_from_statement,
      $.panic_statement,
      $.assert_statement,
      $.exit_when,
      $.next_when,
      $.try_statement,
      $.with_statement,
      $.select_statement,
      $.respond_statement,
      $.function_definition,
      $.yield_function_definition,
      $.expression_statement,
    ),

    variable_declaration: $ => seq(
      field('name', $.lowercase_identifier),
      ':',
      field('type', $._type_expr),
      '=',
      field('value', $._expression),
    ),

    constant_declaration: $ => seq(
      field('name', $.uppercase_identifier),
      ':',
      field('type', $._type_expr),
      '=',
      field('value', $._expression),
    ),

    mutable_declaration: $ => seq(
      'mutable',
      field('name', $.lowercase_identifier),
      ':',
      field('type', $._type_expr),
      '=',
      field('value', $._expression),
    ),

    assignment: $ => seq(
      field('target', $.assignment_target),
      '=',
      field('value', $._expression),
    ),

    // A variable, an element (`xs[i] = v`), the discard sink, or a
    // destructure.
    assignment_target: $ => choice(
      $.lowercase_identifier,
      $.uppercase_identifier,
      $.member_expression,
      $.index_expression,
      $.discard,
      $.destructure_target,
    ),

    // Destructuring: no parentheses (§11.2.2). A target with `: type`
    // declares, a bare one assigns; the two mix (R-11-RET-4).
    // quotient, remainder = divide(17, 5)
    // q: Count, _ = divide(17, 5)
    destructure_target: $ => seq(
      $._destructure_item,
      repeat1(seq(',', $._destructure_item)),
    ),

    _destructure_item: $ => choice(
      $.lowercase_identifier,
      $.uppercase_identifier,
      $.discard,
      $.typed_target,
    ),

    typed_target: $ => seq(
      field('name', $.lowercase_identifier),
      ':',
      field('type', $._type_expr),
    ),

    // `target op= e` is exactly `target = target op (e)`
    // (R-01-OP_COMPOUND-6); `/=` is not one (R-01-NEQ-1).
    compound_assignment: $ => seq(
      field('target', choice(
        $.lowercase_identifier,
        $.member_expression,
        $.index_expression,
      )),
      field('operator', choice('+=', '-=', '*=', '**=', '&=')),
      field('value', $._expression),
    ),

    if_statement: $ => seq(
      'if', field('condition', $._expression),
      repeat($._declaration_or_statement),
      repeat($.elsif_clause),
      optional($.else_clause),
      'end', 'if',
    ),

    elsif_clause: $ => seq(
      'elsif', field('condition', $._expression),
      repeat($._declaration_or_statement),
    ),

    else_clause: $ => seq(
      'else',
      repeat($._declaration_or_statement),
    ),

    case_statement: $ => seq(
      'case', field('value', $._expression), 'is',
      repeat1($.when_clause),
      'end', 'case',
    ),

    when_clause: $ => seq(
      'when',
      field('pattern', $.when_values),
      repeat($._declaration_or_statement),
    ),

    // Values, runs (`a..b`, a range_expression) and type names (an
    // identifier or a qualified name), separated by `|`.
    when_values: $ => sep1($._expression, '|'),

    // Loop invariants (R-10-INVARIANT-2); `invariant` is contextual.
    loop_invariant: $ => seq('invariant', $._expression),

    while_statement: $ => seq(
      'while', field('condition', $._expression),
      repeat($.loop_invariant),
      repeat($._declaration_or_statement),
      'end', 'while',
    ),

    for_statement: $ => seq(
      'for',
      field('variable', choice($.lowercase_identifier, $.discard)),
      repeat(seq(',', field('variable', choice($.lowercase_identifier, $.discard)))),
      'in',
      field('iterable', $._expression),
      optional(seq('step', field('step', $._expression))),
      repeat($.loop_invariant),
      repeat($._declaration_or_statement),
      'end', 'for',
    ),

    return_statement: $ => seq(
      'return',
      sep1($._expression, ','),
    ),

    yield_statement: $ => seq('yield', sep1($._expression, ',')),

    yield_from_statement: $ => seq('yield', 'from', $._expression),

    panic_statement: $ => seq('panic', $._expression),

    assert_statement: $ => seq(
      'assert',
      field('condition', $._expression),
      optional(seq(',', field('message', $._expression))),
    ),

    exit_when: $ => seq('exit', 'when', $._expression),

    // `next` is contextual (R-01-CONTEXTUAL-1): with `word` keyword
    // extraction it lexes as the keyword only where the parse state
    // admits next_when, and as a lowercase_identifier elsewhere, so the
    // calls `next(mutable it)` / `next(p)` in expression position parse
    // as call expressions.
    next_when: $ => seq('next', 'when', $._expression),

    try_statement: $ => seq(
      'try',
      repeat($._declaration_or_statement),
      'when', 'panic',
      '(',
      field('error', $.lowercase_identifier),
      optional(seq(',', $.parameter)),
      ')',
      repeat($._declaration_or_statement),
      'end', 'try',
    ),

    // `with a: A = f()`, `with mutable b: B = g(), c: C = h()`,
    // `with q: Q, r: R = divide(…)` (R-15-WITH-31).
    with_statement: $ => seq(
      'with',
      sep1($.with_binding, ','),
      repeat($._declaration_or_statement),
      // failure arm of an owning Result / optional (R-15-WITH-33)
      optional(seq(
        'when',
        choice(
          seq('Err', '(', field('failure', $.lowercase_identifier), ')'),
          'NONE',
        ),
        repeat($._declaration_or_statement),
      )),
      optional(seq(
        'when', 'panic',
        '(',
        field('error', $.lowercase_identifier),
        ')',
        repeat($._declaration_or_statement),
      )),
      'end', 'with',
    ),

    with_binding: $ => seq(
      sep1($.with_target, ','),
      '=',
      field('value', $._expression),
    ),

    with_target: $ => seq(
      optional('mutable'),
      field('name', $.lowercase_identifier),
      ':',
      field('type', $._type_expr),
    ),

    select_statement: $ => seq(
      'select',
      repeat1($.select_branch),
      'end', 'select',
    ),

    select_branch: $ => choice(
      seq(
        'when',
        field('binding', $.lowercase_identifier),
        ':',
        field('type', $._type_expr),
        '=',
        field('source', $._expression),
        repeat($._declaration_or_statement),
      ),
      seq(
        'when', 'timeout', '(', $._expression, ')',
        repeat($._declaration_or_statement),
      ),
    ),

    expression_statement: $ => $._expression,

    // Callback request-response (§16.4.3)
    respond_statement: $ => seq('respond', '(', $._expression, ',', $._expression, ')'),

    // ================================================================
    // Expressions (brava.ebnf §6)
    // ================================================================

    _expression: $ => choice(
      $.binary_expression,
      $.unary_expression,
      $.conversion_expression,
      $.quantifier_expression,
      $.call_expression,
      $.constructor_expression,
      $.member_expression,
      $.index_expression,
      $.range_expression,
      $.attribute_expression,
      $.safe_navigation,
      $.existence_check,
      $.parenthesized_expression,
      $._literal,
      $._identifier,
      $.dotted_name,
      $.type_parameter,
    ),

    binary_expression: $ => choice(
      ...['and', 'or', 'xor', 'implies'].map(op =>
        prec.left(PREC.BOOL, seq(
          field('left', $._expression),
          field('operator', op),
          field('right', $._expression),
        )),
      ),
      ...['==', '<>', '<', '>', '<=', '>=', 'in'].map(op =>
        prec.left(PREC.COMPARE, seq(
          field('left', $._expression),
          field('operator', op),
          field('right', $._expression),
        )),
      ),
      prec.left(PREC.CONCAT, seq(
        field('left', $._expression), '&', field('right', $._expression),
      )),
      ...[
        ['+', PREC.ADD],
        ['-', PREC.ADD],
        ['*', PREC.MUL],
        ['/', PREC.MUL],
      ].map(([op, p]) =>
        prec.left(/** @type {number} */ (p), seq(
          field('left', $._expression),
          field('operator', /** @type {string} */ (op)),
          field('right', $._expression),
        )),
      ),
      prec.right(PREC.EXP, seq(
        field('left', $._expression), '**', field('right', $._expression),
      )),
    ),

    unary_expression: $ => choice(
      prec(PREC.NOT, seq('not', $._expression)),
      prec(PREC.UNARY, seq(choice('-', '+'), $._expression)),
    ),

    // `x to U` (R-02-UNIT-9): the right operand is a unit expression, so
    // it extends over every `*`, `/` and `**` that follows.
    conversion_expression: $ => prec.left(PREC.TO, seq(
      field('value', $._expression),
      'to',
      field('unit', $.unit_expression),
    )),

    // `all x in xs: p`, `some x in xs: p` (§9.4.2); `all` and `some` are
    // contextual. The body extends as far right as the expression goes
    // (R-09-QUANT-2).
    quantifier_expression: $ => prec.right(PREC.QUANT, seq(
      field('quantifier', choice('all', 'some')),
      field('variable', $.lowercase_identifier),
      'in',
      field('source', $._expression),
      ':',
      field('body', $._expression),
    )),

    // Plain call `f(x)`, method call `xs.map(f)`, attribute call
    // `T'try(x)` / `f'result(2)`.
    call_expression: $ => prec(PREC.CALL, seq(
      field('function', choice(
        $.lowercase_identifier,
        $.member_expression,
        $.attribute_expression,
      )),
      $._argument_list,
    )),

    // A type-name call: conversion, constructor, collection literal
    // (R-02-CONV-9, R-07-LIT-*); `T(x)` in a generic body.
    constructor_expression: $ => prec(PREC.CALL, seq(
      field('type', choice(
        $.type_identifier,
        $.dotted_name,
        $.type_parameter,
      )),
      $._argument_list,
    )),

    _argument_list: $ => seq(
      '(',
      optional(sep1($._argument, ',')),
      ')',
    ),

    _argument: $ => choice(
      $._expression,
      $.named_argument,
      $.keyed_argument,
      $.mutable_argument,
      $.template_argument,
    ),

    named_argument: $ => prec(1, seq(
      field('name', $.lowercase_identifier),
      '=',
      field('value', $._expression),
    )),

    // A collection-literal entry: `Map("k" = v)`, `Map(1 = v)`,
    // `Map(Cell(row = 0, col = 0) = 1)`.
    keyed_argument: $ => seq(
      field('key', $._expression),
      '=',
      field('value', $._expression),
    ),

    // An in/out loan of a `mutable` local (R-00-MUTABLE-15).
    mutable_argument: $ => seq('mutable', $._expression),

    // Copy-with-changes: `Point(from p, x = 3)` (R-04-TEMPLATE-1).
    template_argument: $ => seq('from', $._expression),

    member_expression: $ => prec.left(PREC.POSTFIX, seq(
      field('object', $._expression),
      '.',
      field('member', choice($.lowercase_identifier, $.uppercase_identifier)),
    )),

    index_expression: $ => prec.left(PREC.POSTFIX, seq(
      field('object', $._expression),
      '[',
      field('index', $._expression),
      ']',
    )),

    range_expression: $ => prec.left(PREC.RANGE, seq(
      field('start', $._expression),
      '..',
      field('end', $._expression),
    )),

    attribute_expression: $ => prec.left(PREC.POSTFIX, seq(
      field('target', $._expression),
      "'",
      field('attribute', $.lowercase_identifier),
    )),

    safe_navigation: $ => prec.left(PREC.POSTFIX, seq(
      field('object', $._expression),
      '?.',
      field('member', $.lowercase_identifier),
    )),

    existence_check: $ => prec.left(PREC.POSTFIX, seq(
      field('reference', $._expression),
      '?',
    )),

    parenthesized_expression: $ => seq(
      '(',
      $._expression,
      ')',
    ),

    // ================================================================
    // Literals (brava.ebnf §7)
    // ================================================================

    _literal: $ => choice(
      $._integer,
      $.real_literal,
      $.string_literal,
      $.format_string,
      $.multiline_string,
      $.multiline_format_string,
      $.boolean_literal,
      $.none_literal,
    ),

    _integer: $ => choice(
      $.integer_literal,
      $.hex_literal,
      $.binary_literal,
      $.octal_literal,
    ),

    // Underscore grouping is base-aware (brava.ebnf header); the lexer
    // enforces it, these patterns admit any grouping.
    integer_literal: _ => /[0-9][0-9_]*/,
    hex_literal: _ => /0[xX][0-9a-fA-F][0-9a-fA-F_]*/,
    binary_literal: _ => /0[bB][01][01_]*/,
    octal_literal: _ => /0[oO][0-7][0-7_]*/,
    // The decimal point is optional when an exponent is present (`1e38`).
    real_literal: _ => /[0-9][0-9_]*(\.[0-9][0-9_]*([eE][+-]?[0-9]+)?|[eE][+-]?[0-9]+)/,

    // No character literals (R-01-CHAR_STR-5). `""` is a literal quote;
    // there are no backslash escapes.
    string_literal: _ => token(seq('"', repeat(choice(/[^"\r\n]/, '""')), '"')),

    format_string: $ => seq(
      'f"',
      repeat(choice($.format_content, $.format_interpolation)),
      token.immediate('"'),
    ),

    // Literal text; `{{`, `}}` and `""` are a literal brace and quote.
    format_content: _ => token.immediate(prec(1, /([^{}"\r\n]|\{\{|\}\}|"")+/)),

    format_interpolation: $ => seq(
      token.immediate('{'),
      field('expression', $._expression),
      optional(seq(':', field('spec', $.format_spec))),
      '}',
    ),

    format_spec: _ => /[^}]+/,

    multiline_string: _ => token(prec(1, seq(
      '"""',
      repeat(choice(/[^"]/, /"[^"]/, /""[^"]/)),
      '"""',
    ))),

    multiline_format_string: $ => seq(
      'f"""',
      repeat(choice($.multiline_format_content, $.format_interpolation)),
      token.immediate('"""'),
    ),

    multiline_format_content: _ => token.immediate(prec(1,
      /([^{}"]|\{\{|\}\}|"[^"{}]|""[^"{}])+/,
    )),

    boolean_literal: _ => choice('TRUE', 'FALSE'),
    none_literal: _ => 'NONE',

    // ================================================================
    // Comments
    // ================================================================

    comment: _ => token(seq('#', /.*/)),

  },

});

/**
 * One or more `rule`, separated by `separator`.
 * @param {RuleOrLiteral} rule
 * @param {RuleOrLiteral} separator
 */
function sep1(rule, separator) {
  return seq(rule, repeat(seq(separator, rule)));
}

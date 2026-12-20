; queries/highlights.scm — Tree-sitter highlight queries for brava.
;
; Capture names follow Neovim/Helix conventions.
; VS Code tree-sitter extensions map these to TextMate scopes.

; ── Keywords ──────────────────────────────────────────────────

[
  "and"
  "assert"
  "callback"
  "case"
  "class"
  "constructor"
  "contract"
  "delta"
  "digits"
  "else"
  "elsif"
  "end"
  "ensure"
  "exit"
  "external"
  "for"
  "from"
  "function"
  "gateway"
  "group"
  "if"
  "implies"
  "in"
  "internal"
  "is"
  "layout"
  "mutable"
  "not"
  "or"
  "package"
  "panic"
  "private"
  "public"
  "require"
  "respond"
  "return"
  "select"
  "step"
  "try"
  "type"
  "use"
  "when"
  "while"
  "with"
  "xor"
  "yield"
] @keyword

; Contextual words (R-01-CONTEXTUAL-1): keywords only where the grammar
; admits them, ordinary names elsewhere.
[
  "all"
  "any"
  "as"
  "centred"
  "code"
  "except"
  "exported"
  "impure"
  "intrinsic"
  "invariant"
  "modulo"
  "next"
  "none"
  "overflow"
  "panics"
  "provides"
  "scale"
  "separate"
  "some"
  "timeout"
  "to"
  "unit"
] @keyword

[
  "Comparable"
  "Cyclic"
] @type.builtin

; ── Operators ─────────────────────────────────────────────────

[
  "+"  "-"  "*"  "/"  "**"
  "==" "<>" "<"  ">"  "<=" ">="
  "&"
  "="
  "+=" "-=" "*=" "**=" "&="
  "@"
  ".." "."
  "|"
] @operator

["(" ")" "[" "]"] @punctuation.bracket
["," ":"] @punctuation.delimiter

; ── Literals ──────────────────────────────────────────────────

(integer_literal) @number
(hex_literal) @number
(binary_literal) @number
(octal_literal) @number
(real_literal) @number.float
(string_literal) @string
(format_string) @string
(multiline_string) @string
(multiline_format_string) @string
(format_interpolation) @string.special
(boolean_literal) @constant.builtin
(none_literal) @constant.builtin
(pi) @constant.builtin

; ── Comments ──────────────────────────────────────────────────

(comment) @comment.line

; ── Types ─────────────────────────────────────────────────────

(type_identifier) @type
(type_parameter) @type.parameter
(type_declaration name: (type_identifier) @type.definition)
(group_declaration name: (type_identifier) @type.definition)
(class_declaration name: (type_identifier) @type.definition)
(contract_declaration name: (type_identifier) @type.definition)
(parameterized_type) @type
(reference_type "@" @type)

; ── Units of measure ──────────────────────────────────────────

(unit_declaration name: (type_identifier) @type.definition)
(scale_declaration name: (type_identifier) @type.definition)
(unit_expression) @type
(unit_definition) @type

; ── Functions ─────────────────────────────────────────────────

(function_definition name: (lowercase_identifier) @function.definition)
(yield_function_definition name: (lowercase_identifier) @function.definition)
(function_declaration name: (lowercase_identifier) @function)
(external_function name: (lowercase_identifier) @function)
(separate_function name: (lowercase_identifier) @function)
(constructor_declaration name: (type_identifier) @constructor)
(call_expression function: (lowercase_identifier) @function.call)
(call_expression function: (member_expression member: (lowercase_identifier) @function.method.call))
(operator_name) @function.operator

; ── Variables and constants ───────────────────────────────────

(variable_declaration name: (lowercase_identifier) @variable)
(constant_declaration name: (uppercase_identifier) @constant)
(named_number name: (uppercase_identifier) @constant)
(mutable_declaration name: (lowercase_identifier) @variable)
(constant_field name: (uppercase_identifier) @constant)
(parameter name: (lowercase_identifier) @variable.parameter)
(for_statement variable: (lowercase_identifier) @variable)
(quantifier_expression variable: (lowercase_identifier) @variable)
(discard) @variable.builtin

; Bare identifiers
(lowercase_identifier) @variable
(uppercase_identifier) @constant

; ── Fields and members ────────────────────────────────────────

(field_def name: (lowercase_identifier) @property)
(member_expression member: (lowercase_identifier) @property)
(named_argument name: (lowercase_identifier) @property)

; ── Packages and imports ──────────────────────────────────────

(package_declaration name: (type_identifier) @module)
(package_declaration name: (dotted_name) @module)
(gateway_declaration name: (type_identifier) @module)
(use_clause (type_identifier) @module)
(use_clause (dotted_name) @module)

; ── Enum variants ─────────────────────────────────────────────

(enum_member (type_identifier) @constant)
(union_variant (type_identifier) @constructor)

; ── Format string interpolation ───────────────────────────────

(format_interpolation "{" @punctuation.special)
(format_interpolation "}" @punctuation.special)
(format_spec) @string.special

; ── Attribute queries ─────────────────────────────────────────

(attribute_expression "'" @punctuation.special)
(attribute_expression attribute: (lowercase_identifier) @attribute)

; ── Existence check ───────────────────────────────────────────

(existence_check "?" @operator)
(safe_navigation "?." @operator)

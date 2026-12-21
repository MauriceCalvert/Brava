## 17.4a Bits

<!-- R-17-BITS-1, normal -->
Bit-level operations on integer types. Brava writes them as
these functions, not as operators: `band`, `bor`, `bxor`,
`bnot`, `shl`, `shr` are not operators (see §1.5.7). They lower to ordinary
instructions or to allowlisted intrinsics (R-16-INTR-PURE-1); none
needs a target-specific one, so `Bits` stays a package.

```brava
package Bits is
public

    # Bitwise AND / OR / XOR. Result has the same type as the
    # operands. Range-checked against the type's bounds on bounded
    # range subtypes. On non-negative operands the result is bounded
    # by them (R-17-BITS-4): the proof reads these `ensure`s.
    function bit_and(a: T: Discrete, b: T) return T
        require none
        ensure  a < 0 or (bit_and'result >= 0 and bit_and'result <= a)
        ensure  b < 0 or (bit_and'result >= 0 and bit_and'result <= b)
    function bit_or(a: T: Discrete, b: T) return T
        require none
        ensure  a < 0 or b < 0 or
                (bit_or'result >= a and bit_or'result >= b and bit_or'result <= a + b)
    function bit_xor(a: T: Discrete, b: T) return T
        require none
        ensure  a < 0 or b < 0 or (bit_xor'result >= 0 and bit_xor'result <= a + b)

    # Bitwise complement.
    function bit_not(a: T: Discrete) return T
        require none
        ensure  none

    # Shifts. `shift_left(a, n)` is the exact value a * 2 ** n, which
    # must lie in T (R-17-BITS-5): a set bit shifted out is
    # RangeOverflow, never dropped. `shift_right` is logical
    # (zero-fill) on a type whose lower bound is non-negative (Byte
    # included), arithmetic (sign-extend) on a type with a negative
    # lower bound; dispatched by left-operand type.
    # Both require shift_amount < T'bits.
    function shift_left(a: T: Discrete, shift_amount: Integral) return T
        require shift_amount >= 0 and shift_amount < T'bits
        require a * 2 ** shift_amount >= T'first and
                a * 2 ** shift_amount <= T'last
        ensure  shift_left'result == a * 2 ** shift_amount
    function shift_right(a: T: Discrete, shift_amount: Integral) return T
        require shift_amount >= 0 and shift_amount < T'bits
        ensure  a < 0 or (shift_right'result >= 0 and shift_right'result <= a)
        ensure  shift_right'result * 2 ** shift_amount <= a

    # Exact wide-word primitives (R-17-BITS-3): total, pure, never
    # panic; the `ensure` identity is the definition.
    type Word64          is 0..18_446_744_073_709_551_615   # 2 ** 64 - 1
    type CarryBit       is 0..1
    type Word64BitCount is 0..64

    # high * 2**64 + low = a * b
    function multiply_wide(a: Word64, b: Word64) return Word64, Word64
        require none
        ensure  multiply_wide'result(1) * 2 ** 64 + multiply_wide'result(2) == a * b
    # carry_out * 2**64 + sum = a + b + carry_in
    function add_with_carry(a: Word64, b: Word64, carry_in: CarryBit)
            return Word64, CarryBit
        require none
        ensure  add_with_carry'result(2) * 2 ** 64 + add_with_carry'result(1) ==
                a + b + carry_in
    # difference - borrow_out * 2**64 = a - b - borrow_in
    function subtract_with_borrow(a: Word64, b: Word64, borrow_in: CarryBit)
            return Word64, CarryBit
        require none
        ensure  subtract_with_borrow'result(1) - subtract_with_borrow'result(2) * 2 ** 64 ==
                a - b - borrow_in
    # number of leading zero bits of a 64-bit word; 64 for zero
    function leading_zeros(a: Word64) return Word64BitCount
        require none
        ensure  a * 2 ** leading_zeros'result <= Word64'last
        ensure  (a == 0) == (leading_zeros'result == 64)
        ensure  leading_zeros'result == 64 or
                (a >= 2 ** (63 - leading_zeros'result) and
                 a < 2 ** (64 - leading_zeros'result))

end Bits
```

`use Bits` imports the names flat: `bit_and(flags, MASK)`,
`shift_left(value, 3)`. Driver / kernel code that uses bit operations
heavily will normally wrap them in domain-specific helpers
(`set_pin_mode(...)`).

<!-- R-17-BITS-2, normal -->
There are no compound bitwise-assignment forms; write
`flags = Bits.bit_and(flags, mask)` and friends.

<!-- R-17-BITS-4, normal -->
**Result bounds.** On non-negative operands `bit_and(a, b)` lies in
`0..a` and in `0..b` (it has no bit an operand lacks), `bit_or(a, b)`
and `bit_xor(a, b)` in `0..a + b` (`bit_or` at least each operand), and
`shift_right(a, n)` in `0..a`. These are the functions' `ensure`
clauses, so a masked or shifted field of a wide word binds to its
narrow type without a check: `Byte(bit_and(word, Word32(0xFF)))`
(R-00-VERIFY-5). A negative operand gives no bound beyond the type.
Two more bounds relate a word to a shift amount:
`shift_right(a, n)` is `a / 2 ** n` rounded down, so
`shift_right(a, n) * 2 ** n <= a` for every `a`; and a word shifted
left by its `leading_zeros` loses no bit,
`a * 2 ** leading_zeros(a) <= Word64'last`. With them a shift by a
computed amount proves: by the word's own leading-zero count, or of a
word masked by `shift_right(T'last, n)` (R-17-BITS-5). In an instance
of a generic `Bits` function a disjunct `p < 0` of a parameter whose
type has no negative value is false, so the instance at `Word64`
ensures `bit_and(a, b) <= b` outright (R-11-TYPEPARAM-4).

<!-- R-17-BITS-5, robust, E_UNPROVEN -->
**`shift_left` is exact.** `shift_left(a, n)` on a type `T` is the
exact value `a * 2 ** n`; when that value lies outside `T` — a set bit
would be shifted out of `T`, or past the sign of a signed `T` — the
call panics `RangeOverflow`. This is the rule of ordinary integer
arithmetic (R-02-ARITH-4, R-02-INT_RANGE-3): the exact value, checked
where it becomes a `T`. The width of the storage plays no part. As a
logic panic the overflow is an obligation (R-00-VERIFY-4): the
function's `require` states it, so a caller proves `a * 2 ** n` in
`T` — from the intervals when `n` is known at compile time, e.g. by
masking first — or the call is rejected with `E_UNPROVEN`.

Wrap-around is written explicitly. To keep the low bits of a shift
(a multi-word shift, a field moved to the top of a word, a rotation),
mask off the bits that would leave the type first:

```brava
# the low 64 bits of x * 2 ** 12, x: Word64
low: Word64 = shift_left(bit_and(x, 0x000F_FFFF_FFFF_FFFF), 12)
# the same with a computed n in 0..63: the mask is T'last shifted right
low_n: Word64 = shift_left(bit_and(x, shift_right(Word64(0xFFFF_FFFF_FFFF_FFFF), n)), n)
```

For an unsigned `T` with `T'last == 2 ** T'bits - 1` the mask is
`2 ** (T'bits - n) - 1`. With a computed `n` the proof reads the
`ensure`s of R-17-BITS-4 through the nested calls: an argument that is
a call of an intrinsic with an `ensure` (every `Bits` operation is an
intrinsic), or a literal (or a conversion of one) for a parameter the
callee's contract reads, is the value bound to that parameter (R-11-PARAM), so the inner call's facts
are facts of the outer call's argument. Written with the
values bound to variables, the same facts read:

```brava
ones: Word64 = 0xFFFF_FFFF_FFFF_FFFF
mask: Word64 = shift_right(ones, n)          # mask * 2 ** n <= ones
low: Word64 = bit_and(x, mask)               # low <= mask
low_n: Word64 = shift_left(low, n)           # low * 2 ** n <= Word64'last
```

Modular shifts of the fixed-width machine
types are `Hardware.shift_left` / `shift_right` (§17.21, R-17-HW-3,
R-17-HW-5), which are gateway-only; ordinary code has no implicit
wrapping shift.

<!-- R-17-BITS-3, normal -->
**Exact wide-word primitives.** `multiply_wide`, `add_with_carry`,
`subtract_with_borrow` and `leading_zeros` are the canonical set of
Go's `math/bits`, Rust and Zig: double-width multiply, add with carry,
subtract with borrow and leading-zero count on unsigned 64-bit words
(`Word64`, an ordinary named range; carries and borrows are
`CarryBit`). Each is total — none can overflow or panic, and
`leading_zeros(0)` is 64 — and returns multiple values (§11.2.2). Its
`ensure` clause states the exact integer identity that defines it, so
the prover (R-00-VERIFY-5) and Lean can use it directly. They are pure
and legal in any package (no gateway): they are compiler built-ins of
the `Bits` package, specified by these identities, not `is intrinsic`
bindings — `multiply_wide` has no LLVM intrinsic at all. They are 64-bit
on every target (R-00-REPR-1): on a 32- or 16-bit target the compiler
lowers them to several instructions. All multi-word integer arithmetic
in the standard library, including the correctly rounded maths
functions (R-02-FLOAT-REPRO-2), is Brava code built on them.

*Implementation note (non-normative).* Lowering on 64-bit targets:
`multiply_wide` — zero-extend both operands to i128, `mul`, split into
high and low halves; `add_with_carry` / `subtract_with_borrow` —
`llvm.uadd.with.overflow` / `llvm.usub.with.overflow` twice, carries
combined; `leading_zeros` — `llvm.ctlz` with zero-is-poison false.
Each lowering is tested against its identity on random and edge
inputs on every target. `Hardware.count_leading_zeros` (§17.21) is the
gateway-only counterpart on `Hardware` types.

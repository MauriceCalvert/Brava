## 17.9 Memory

The reference vocabulary: the `@T` type constructor, the `?`
operator, and the `NONE` literal. Chapter 8 is the normative
ground; this section captures the function Memory makes
available alongside the operator. There is no `value_or` and no
`?.` (R-08-ONE-1).

`Memory` is not part of the implicit prelude: a unit that writes
`@T`, `?` or `NONE`, or calls `ref_equals`, writes `use Memory`
(R-08-DEF-1, R-12-PRELUDE-3, R-12-USE-5).

```brava
package Memory is
public

    # Test whether two non-NONE references refer to equal values.
    # Both references must have values (guarded by ?). The
    # underlying type T must satisfy Equatable. This is value
    # equality, not identity — Brava has no concept of reference
    # identity.
    function ref_equals(a: @T, b: @T) return Boolean
        require none
        ensure  none

end Memory
```

Notes:

- `@T` is a reference type constructor (§8): a value of type `@T`
  is either a reference to an `T` value or `NONE`.
- `NONE` is the empty reference literal. Inhabits any `@T`. Not a
  type. May appear only where the expected type is `@T`.
- `?` is the existence-check operator. The compiler statically
  rejects any access to an `@` value not guarded by a `?` check.
- A chain through optional references is a guard joined with `and`
  (R-08-CHECK-6); there is no safe-navigation operator.
- Equality operators (`==`, `<>`) are not permitted on `@T` for
  testing against `NONE`; use `?` instead.

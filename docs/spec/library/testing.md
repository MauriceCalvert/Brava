## 17.15 Testing

Assert functions for test support. Testing is a tool concern, not a
language feature — the test runner is a compiler tool, not part of the
language specification.

```brava
package Testing is
public

    # Assertions (panic on failure with diagnostic message)
    function assert(condition: Boolean, message: String)
        require none
        ensure  none
    function assert_equal(expected: T: Equatable,
                          actual: T,
                          message: String)
        require none
        ensure  none
    function assert_not_equal(a: T: Equatable,
                              b: T,
                              message: String)
        require none
        ensure  none
    function assert_true(condition: Boolean, message: String)
        require none
        ensure  none
    function assert_false(condition: Boolean, message: String)
        require none
        ensure  none

    # Approximate equality (for approximate types)
    function assert_near(expected: T: Approximate,
                         actual: T,
                         tolerance: T,
                         message: String)
        require none
        ensure  none

    # Panic assertions
    function assert_panics(action: function() impure panics any,
                           message: String)
        require none
        ensure  none

    # Informational
    function fail(message: String)
        require none
        ensure  none
    function skip(message: String)
        require none
        ensure  none

end Testing
```

<!-- R-17-TESTING-1, runtime -->
- All assert functions panic on failure. The test runner catches
  panics and reports them as test failures.
<!-- R-17-TESTING-2, runtime -->
- `assert_panics` succeeds if `action` panics, fails if it returns
  normally.
<!-- R-17-TESTING-3, normal -->
- `skip` signals that a test is intentionally skipped (not a failure).

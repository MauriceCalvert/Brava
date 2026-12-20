# FAQ 05 — Why is there no inheritance?

Brava has no `extends`, no `super`, no method overriding, and no virtual
dispatch. If you have spent years with Java, C#, C++, or Python, this
will feel like a missing limb. This FAQ explains what Brava provides
instead and why.


## What happens in other languages

### Java and C#

Inheritance is a core mechanism. A class can extend one superclass,
inheriting fields and methods. Method overriding with `@Override` enables
polymorphism through virtual dispatch. Interface implementation provides
a second axis of abstraction. This model is well understood, well tooled,
and has delivered decades of productive software. Its challenges — the
fragile base class problem, deep hierarchies that are hard to refactor,
the tension between inheritance and encapsulation — are also well
documented, and experienced Java and C# programmers have effective
strategies for managing them.

### C++

C++ offers single and multiple inheritance, virtual and non-virtual
methods, and abstract classes. The flexibility is considerable, and
skilled C++ programmers use it to build highly efficient polymorphic
systems. The complexity of multiple inheritance (diamond problem, virtual
base classes) has led many C++ style guides to recommend composition
over inheritance for most cases, but inheritance remains an essential
tool in the language.

### Python

Python supports multiple inheritance with method resolution order (MRO)
based on C3 linearisation. Mixins are a common and effective pattern.
Duck typing provides polymorphism without formal contracts. The
community generally favours composition for complex hierarchies, but
inheritance is widely used for framework extension points and code reuse.

### Go

Go has no inheritance. Types implement interfaces implicitly — there is
no `implements` keyword. Code reuse comes from embedding (a form of
composition with syntactic convenience). Go's designers made this choice
deliberately, and the language has demonstrated that large-scale software
can be built effectively without inheritance. The Go community has
largely embraced this approach.

### Rust

Rust has no inheritance. Traits provide polymorphism, and composition
provides reuse. Default trait methods offer a form of shared
implementation. Rust's experience reinforces Go's: the absence of
inheritance has not been a practical obstacle for the language's
adoption in systems programming.


## What Brava does

Brava uses two mechanisms that together cover the roles inheritance plays
in other languages:

### Composition for reuse

A class that needs the functionality of another class contains an
instance and delegates to it:

```brava
class ColouredVector
public
    constructor ColouredVector(position: Vector, paint: Colour)
        require none
    is
        vector = position
        colour = paint
    end ColouredVector

    function east(painted: ColouredVector) return Coordinate is
        return painted.vector.east
    end east

    function tint(painted: ColouredVector) return Colour is
        return painted.colour
    end tint
private
    vector: Vector
    colour: Colour
end ColouredVector
```

The delegation is explicit. The reader can see exactly which operations
are forwarded and which are added.

### Contracts for polymorphism

A contract defines a set of function signatures. Any class that provides
those functions, and names the contract on its `class ... is` line,
satisfies the contract. The compiler verifies this at compile time —
there is no runtime dispatch, no vtable, no overhead:

```brava
contract Drawable is
    function draw(d: Drawable, canvas: Canvas)
    function bounds(d: Drawable) return Rectangle
end Drawable

class Circle is Drawable
public
    constructor Circle(middle: Point, size: Length)
        require none
    is
        centre = middle
        radius = size
    end Circle

    function draw(circle: Circle, canvas: Canvas) is ...
    function bounds(circle: Circle) return Rectangle is ...
private
    centre: Point
    radius: Length
end Circle

class Label is Drawable
public
    ...
    function draw(label: Label, canvas: Canvas) is ...
    function bounds(label: Label) return Rectangle is ...
private
    ...
end Label
```

Contracts compose, which is how a `MotorVehicle` extends a `Vehicle`
(`contract MotorVehicle is Vehicle`), and polymorphic code takes `v: T:
Vehicle`: the placeholder `T` stands for the argument's concrete type,
and each call is a direct call to that type's own functions. A complete
Vehicle / MotorVehicle / Car program is in
[the vehicles example](../../examples/vehicles/vehicles.md).

Contracts may have default implementations, similar to Java's default
interface methods or Rust's default trait methods. A default may call
only other functions of the same contract:

```brava
contract Equatable is
    function "=="(a: Equatable, b: Equatable) return Boolean
    function "<>"(a: Equatable, b: Equatable) return Boolean is
        return not (a == b)
    end "<>"
end Equatable
```


## Why Brava chose this path

### 1. Composition makes dependencies visible

With inheritance, a subclass depends on the internal structure of its
superclass. Changing a field name, reordering initialisation, or adding
a method in the base class can silently affect subclasses. These
dependencies are implicit — the subclass does not declare which parts of
the superclass it relies on.

With composition, the dependency is an explicit field. The delegating
class calls specific functions on the contained object. The coupling is
visible in the source code and confined to the delegation methods.

### 2. Contracts provide polymorphism without coupling

In Java, a class that extends `Animal` is permanently coupled to
`Animal`'s implementation. In Brava, a class that satisfies `Drawable`
makes no commitment to any other class — it simply provides the required
functions. Two unrelated classes can satisfy the same contract without
sharing any code, any fields, or any history.

### 3. The compiler resolves contracts at compile time

Brava's contracts are monomorphised. The compiler knows the concrete type
at every call site and generates a direct function call — no vtable
lookup, no pointer indirection. This is the same strategy Rust uses for
trait dispatch (static dispatch by default), and it means contracts have
zero runtime cost.

### 4. The compiler generates the common contracts

The most frequent use of inheritance in application code is sharing
`equals`, `compareTo`, `toString`, and `hashCode` implementations. A
Brava group lists the standard contracts after `is`, and the compiler
generates them from the field list:

```brava
type Score is 0..1_000

group Student is Equatable, Comparable(surname, first_name), Formattable
    surname: String
    first_name: String
    score: Score
end Student
```

`==` compares every field and `<` is lexicographic over the listed
fields. A class instead provides an `equality_key` or `order_key`
function, and the compiler derives the operators from it. Hand-written
comparison operators on groups and classes are rejected, so there is no
base class, no boilerplate, and no risk of an equality that forgets a
newly added field.


## Common concerns

### "Composition requires more boilerplate"

This is true. Delegating five methods to an inner object is more verbose
than inheriting them. Brava accepts this cost because the delegation is
explicit — every forwarded operation is visible, testable, and
independently modifiable. In languages with inheritance, the implicit
forwarding is convenient but invisible, which can make behaviour harder
to trace in large codebases.

### "I need a collection of mixed types"

With inheritance, you might write `List<Shape>` where `Shape` is a base
class. In Brava, you use a union type:

```brava
type Shape is Circle | Square | Triangle
shapes: List(Shape) = List(first_circle, small_square, roof)

for shape in shapes
    case shape is
        when Circle
            draw_circle(shape)
        when Square
            draw_square(shape)
        when Triangle
            draw_triangle(shape)
    end case
end for
```

Adding a new variant to the union forces every `case` dispatch to be
updated — the compiler enforces exhaustive coverage. Inside each arm,
`shape` is narrowed to the member type. This is a different trade-off
from inheritance: the set of types is closed and compiler-checked,
rather than open and runtime-checked.

### "What about framework extension points?"

Frameworks in Java and C# often provide base classes for the user to
extend (e.g., `HttpServlet`, `Controller`). In Brava, the framework would
define a contract and the user would implement it. The user's class has
no dependency on the framework's internal structure — only on the
contract's function signatures.


## Summary

| Mechanism | Java/C# | C++ | Go | Rust | Brava |
|-----------|---------|-----|-----|------|-----|
| Code reuse | inheritance | inheritance | embedding | composition | composition |
| Polymorphism | interfaces + inheritance | virtual methods | interfaces | traits | contracts |
| Default implementations | default methods | virtual methods | none | default trait methods | default contract functions |
| Dispatch | virtual (runtime) | virtual (runtime) | interface (runtime) | static or dynamic | static (compile time) |
| Mixed-type collections | base class reference | base class pointer | interface slice | trait objects | union types |

Each approach reflects a different set of priorities. Java and C# made
inheritance central because it was the dominant paradigm when they were
designed, and it has served them well. Go and Rust demonstrated that
composition and interfaces/traits can replace inheritance without
sacrificing productivity. Brava follows Go and Rust in this regard, with
the addition of union types for closed-set polymorphism and
compiler-generated implementations of the most common contracts.

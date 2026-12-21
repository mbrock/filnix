# type / type theory

**Logic** · Russell, "Mathematical Logic as Based on the Theory of Types" (1908); Church, "A Formulation of the Simple Theory of Types" (1940)

A type says what kind of thing something is, and so what may be done with it. Russell introduced types to rule out the paradox of the class of all classes that do not contain themselves, and Church attached them to functions. When a type is read as a statement, anything that has the type is a proof of the statement ([[propositions-as-types|propositions as types]]).

- In the course's checker the types are [Checker.prop], and [Checker.check] computes the type of a proof.
- A function cannot be applied to itself there, because its type would have to contain itself. That is Russell's repair at work.
- The kinds of value in nanofil's IR are its [[class|classes]].

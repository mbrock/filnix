# kernel / trusted core / de Bruijn criterion

**Logic** · Milner's LCF (1972); de Bruijn's Automath (1967)

The kernel is the small part of a [[proof-assistant|proof assistant]] that has the final say. Everything else, including any person or AI that wrote the proof, can be wrong without harm, because the kernel checks what it is handed. De Bruijn's advice was to keep it small enough for people to check it themselves.

- The kernel of the course's checker is [Checker.check] with the two functions it calls. Its parser and its messages are outside.
- nanofil's compiler follows the same plan. Its passes are not trusted, and the [[validator]] checks every module they make ([[soundness|soundness of checking]]).

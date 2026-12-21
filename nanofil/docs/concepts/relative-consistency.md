# relative consistency / consistency

**Logic** · Gödel, "Über formal unentscheidbare Sätze" (1931)

A system is consistent when it cannot prove False. Gödel showed that a consistent system with enough arithmetic cannot prove its own consistency, so every such proof is relative: if this system is consistent, so is that one. Trust can be moved and concentrated, but a proof does not create it from nothing.

- [Checker.careful_never_proves_false] is the consistency of the course's small logic. It was proved in Rocq, so it holds as far as Rocq's own [[kernel]] can be trusted.
- nanofil's theorems are relative in a second way: they assume a [[runtime]] that keeps the promises of Runtime.v.

# formal proof / proof term / proof object

**Logic** · Frege, *Begriffsschrift* (1879); Gentzen, "Untersuchungen über das logische Schließen" (1935)

A formal proof is a proof written out so completely that following it needs no judgement about the subject. Each step is an instance of a stated rule, so a program can check it. Frege wanted such proofs to be sure that no intuition slipped into arithmetic.

- In the course's checker a formal proof is a value of type [Checker.proof], drawn as a tree of the rules of [Checker.proves].
- In nanofil's IR a [[proof]] is something else: a value that records that a memory check passed.

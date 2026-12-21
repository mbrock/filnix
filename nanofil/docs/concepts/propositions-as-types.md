# propositions as types / Curry–Howard / proofs as programs

**Logic** · Howard, "The Formulae-as-Types Notion of Construction" (1969, published 1980); [Wadler, "Propositions as Types"](https://homepages.inf.ed.ac.uk/wadler/papers/propositions-as-types/propositions-as-types.pdf) (2015)

A proof of "A implies B" can be read as a program that turns any proof of A into a proof of B. Under that reading a statement is a [[type]], a proof is a program of that type, and checking the proof is checking the type. Curry noticed the match in 1934, Howard wrote it out in 1969, and de Bruijn built a proof checker on the same idea independently.

- The course's checker has one constructor for each half: [Checker.Fun] introduces an implication and [Checker.Use] uses one.
- Rocq itself works this way, so the proofs about that checker are programs too.

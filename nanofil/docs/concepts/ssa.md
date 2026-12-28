# strict SSA / SSA

**nanofil**

In strict SSA, each temporary has one definition in its function. That definition [[dominance|dominates]] every reachable use. Both unchecked and checked IR obey this rule.

- Parameters, phi destinations and instruction results share one set of names. Even an unreachable block cannot define a name twice.
- A phi reads each operand at the end of its predecessor. A loop may execute the same definition many times.
- In Rocq, [valid_temp_names] in Validate.v proves uniqueness. Sites.v's [use_dominated] identifies the [[site]] that dominates a reachable instruction's use.

Why it matters: with strict SSA, a dominating single definition holds the value it computed from its operands' current values, which is what lets the validator reason about pointers by name.

See ir.pl's comment on `ir:definitions_dominate/3` and [guide.md, The IR is the contract](../guide.md#the-ir-is-the-contract).

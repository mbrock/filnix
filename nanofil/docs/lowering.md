# Who remembers why the load is safe?

Nanofil knows exactly why it can remove a bounds check. Then it
emits AMD64 instructions and we ask a second program to work out
the reason again. What would it take to carry the proof through
compilation?

## How one check covers two accesses

Our [`read_byte` example](../rocq/backend/Amd64RawAuthorityExamples.v#unchecked_byte)
stores eight bytes at `p`. In the next block it reads the byte at
`p + 3`. If we can write those eight bytes, we can read any one of
them here. Nothing in between can revoke that permission.

In the compiler’s intermediate representation (IR), the
[optimized load](../rocq/backend/Amd64RawAuthorityExamples.v#load_byte)
names `chk0`, the store’s check, and gives the offset three.
The [AMD64 code](../rocq/backend/Amd64ReuseAgreement.v#byte_instructions)
adds three to the address in `%r10` and reads a byte there.

```asm
leaq 3(%r10), %rax
movzbl (%rax), %r10d
```

The name `chk0` is gone. How do we know that `%r10` still holds the
address we checked? Could a jump have brought us here without going
through the check at all?

Our optional assembly checker answers both questions for this function.
We even [changed the displacement](../rocq/backend/Amd64AuditExamples.v#reuses_only_inside)
in Rocq. The checker accepts seven, the last byte the store covered.
It refuses eight and minus one. Look at what happens at seven.
The [original program](../rocq/backend/Amd64ReuseAgreement.v#compiled_reuse_agreement)
stores `0x0000000012345678` and reads back `0x12` on success.
Byte seven holds zero. We changed the answer and kept the access safe.

## What we learned by working backwards

The [audit theorem](../rocq/backend/Amd64AuditSafety.v#audited_memory_safety)
covers every modeled access from a typed entry in an accepted file,
even an access that faults. Each must have permission. The
[caller](../rocq/backend/Amd64AuditWorld.v#well_placed) supplies a proper
stack, a thread record, genuine capabilities and accurate object
headers. Permissions stay fixed. A [runtime poll](../rocq/backend/Amd64AuditCheck.v#poll_contract)
must preserve the frame and protected memory.

If the checker loses track of a pointer, it can refuse a safe
function. As we get better at removing checks, we risk doing the
hardest reasoning twice. Imagine proving an index stays in range for
a whole loop, then having to discover the same relationship from
comparisons and register moves.

One design decision turned out to be especially useful. We split
the checker in two. One part
[proposes facts](../rocq/backend/Amd64AuditRun.v#propose) for each
assembly line. The other checks that the facts hold on entry and
survive every way of getting to the next line. The
[induction proof](../rocq/backend/Amd64AuditTable.v#control_induction)
works for different kinds of facts. **We can try supplying the
compiler’s own facts and keep the proof about paths through the code.**

Our earlier [register allocation proof](../rocq/backend/RegsProof.v#valid_alloc_sound)
gives us a starting point. On a valid trace of the allocator’s
simplified machine, each live value agrees with its assigned register
or stack slot, under the theorem’s layout and input conditions. We
can already [read that machine](../rocq/backend/Amd64AllocatedState.v#allocator_view)
out of AMD64 registers and stack bytes.

There’s a catch. A pointer has an address and a capability. We once
got the address right and [returned the wrong lower bound](../rocq/backend/Amd64SharedExamples.v#repeated_flight_result).
Two pointers shared a stack slot. Reassigning one changed the other’s
capability. We fixed the allocator. The next proof needs to explain
why both parts survive together.

## The next experiment

We already have a [proof for this particular function](../rocq/backend/Amd64NativeCaller.v#compiled_byte_capability).
We want one proof for a family of functions. Lowering is the step
that turns final IR into machine instructions. Here is the safety
preservation theorem we want to try first.

> Take any validated two-block function in the family below. If
> ordinary lowering succeeds, every attempted memory access from
> its typed entry has permission under the same caller and runtime
> assumptions. The compiler need never run the extra audit.

1. **Define the family in IR.** Start with a checked eight-byte
   integer store, a jump and a byte load that reuses the check.
   Vary the stored value, the byte offset and the other live integer
   values. Allow register moves and spills. Leave out calls and loops.
2. **Prove what crosses the jump.** Start with arbitrary address bits
   and a legitimate capability. Use the actual allocation to locate
   the pointer and its saved lower bound. Prove that the store leaves
   the object header intact and that the load uses the checked address
   plus the IR offset. Derive these facts from entry, including every
   intermediate memory access.
3. **Try to break the argument.** Find inputs that keep the address
   in a register and others that spill it to the stack. Then change
   the emitted offset to eight, corrupt the saved lower bound before
   the check or add a path around it. Identify which proof obligation
   fails for each edit.

The experiment succeeds when Rocq proves the statement for the
whole family without assuming that the audit accepts or that the
registers already agree at the load.

We’ll start with the checker’s table of facts. If filling it in
requires proving every instruction of a [bounds check](../rocq/backend/Amd64Gimso.v#fallthrough_authorized)
all over again, we’ll try using the existing proof for that whole
sequence in one step. Then we can tackle a join where two paths
put the pointer in different places.

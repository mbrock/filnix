# Who remembers why the load is safe?

Nanofil can remove a bounds check and still explain why the AMD64
load has permission. For functions that move words through one
pointer, we can tell from the [final IR](../rocq/backend/Amd64WordPipeline.v#word_file_test)
when the ordinary compiler must produce safe assembly. Rocq
[proves this for the whole file](../rocq/backend/Amd64WordFile.v#word_file_safe).
You can change the branches, loops and register assignments without
writing another proof.

## What can I change without changing the proof?

Start with a [function that checks 24 bytes](../rocq/backend/Amd64WordExamples.v#fork).
One branch stores a word at offset eight. The other copies the first
word to offset sixteen. The two paths meet at a load from offset
eight. The value there decides whether to go round again.

Why can the load at the join skip its check? Both paths entered with
permission for the same buffer. Both kept the address available.
The IR validator drops this permission at the poll on the way
back to the top. In this example each trip establishes it again.

| Change | What happens? |
| --- | --- |
| Keep both inputs on the stack or choose different registers. | [Both assignments pass](../rocq/backend/Amd64WordExamples.v#all_spilled). |
| Put the pointer and the branch condition in one register. | [Register validation fails](../rocq/backend/Amd64WordExamples.v#aliased). |
| Keep the pointer in a register that the poll may overwrite. | [The allocator and the assembly checker both reject the assignment](../rocq/backend/Amd64WordExamples.v#poll_clobbers). |
| Move the last store from offset sixteen to seventeen. | [The checker rejects the edited listing](../rocq/backend/Amd64WordExamples.v#store_outside). One byte would lie outside the checked range. |
| Jump back past the check after polling. | [The proposed table fails](../rocq/backend/Amd64WordExamples.v#jumped_over_check). The backedge cannot supply the permission at the split. |

The [source rule](../rocq/backend/Amd64WordSubset.v#supported_function)
inspects each block. The function takes a pointer followed by
[up to two integers](../rocq/backend/Amd64EmitArguments.v#pointer_prologue).
It can return an integer or no value. Each integer argument and
the result can independently use 32 or 64 bits.
It can check a range starting at the pointer, read or write one,
two, four or eight bytes and branch on an integer. A narrow load
can extend its result with zeros or copy the sign bit. The proof
covers any graph the validator accepts, including polls and loops.
It excludes phi nodes. A [size bound](../rocq/backend/Amd64WordBudget.v#fits_budget)
keeps the stack offsets encodable.

## Why does the loop test only one bound?

Before a loop, check that we may read four bytes at `p`. Inside
the loop, store eight bytes at `p`. The first check tells us that
`p` starts inside the object. It tells us nothing about byte seven
or whether the object takes writes. Each trip tests the upper
bound and the flags for a freed or read-only object.

How can the compiler leave out the lower comparison even on a
trip through the runtime poll? The IR validator clears the list
of permissions a raw access can use directly. A **half check**
can still name a check made earlier on every path. We
[follow that name](../rocq/backend/Amd64EmitPast.v#half_history)
through the graph before the emitter erases it. The
[native proof](../rocq/backend/Amd64WordAddress.v#check_address)
uses the earlier range to justify just the missing comparison.
It assumes a returning poll respects the
[runtime contract](../rocq/backend/Amd64AuditCheck.v#poll_contract).

[Try both checks on the same loop](gallina-backend.md#can-the-compiler-supply-the-proof).
The standalone audit loses track of the range at the loop header.
The compiler supplies it in the table for the header. The checker
verifies the edge from the first check and the edge back from the
poll. That covers any number of trips.

A `Renew` in the optimized IR works differently. The emitter
[expands it](../rocq/backend/Amd64EmitExpand.v) into a full bounds
check. We account for the comparisons that actually run.

## Where did the test go?

Consider a [loop that reads a byte](https://github.com/mbrock/filnix/blob/main/nanofil/rocq/backend/tests/certified-byte.ir)
until it sees a nonzero value. In `hoist` mode the optimizer computes
a limit before the loop. Each trip can use that limit to check
the address. Will the machine read the upper bound only once?

No. In this example the AMD64 backend restores a full check
inside the loop. This removes the only use of the limit.
The compiler can leave out the computation before the loop.
The frame can still reserve space for its result.

We [prove that the limit always disappears](../rocq/backend/Amd64EmitLimitUses.v#omit_limit)
for **any validated function** that reaches this pass. Validation
restricts the result to one operand of one kind of check. Once
the compiler replaces those checks, can a use turn up elsewhere?
Fusion can move a read across blocks. We [trace every read](../rocq/backend/Amd64EmitFusion.v#fusion_reads)
back to an operand in the graph after replacement. None can
refer to the limit.

In `guard` mode the optimizer can compute a Boolean instead.
A branch or a return in another block could still read it.
The emitter [checks the whole graph for uses](../rocq/backend/Amd64FullCheckSemantics.v#auxiliary_erased).
If it finds one, we [certify the emitted test](../rocq/backend/Amd64WordProbe.v#probe_checked),
including both branches and the header read. A Boolean alone
never gives permission to read the payload.

## When must the compiler produce code?

Validation checks whether the IR has permission for each access.
The emitter has to encode that access too. For example, the IR can
[require sixteen-byte alignment](../rocq/backend/Amd64WordExamples.v#aligned_declined).
The native check supports alignments of one, two, four or eight bytes.

We now know [exactly when lowering succeeds](../rocq/backend/Amd64WordTotal.v#word_compilation_iff)
for a validated function in this instruction set within the frame
and [block count](../rocq/backend/RegsLiveTotal.v#within_rounds) limits.
We can [test these conditions](../rocq/backend/Amd64WordDecide.v#can_compile)
before allocating a single register.

- The checked length is positive and fits a signed 32-bit immediate.
  Its alignment must be one the emitter supports.
- A check pairs with the next access at offset zero or with a
  `Touch` that consumes the check without reading memory. A later
  access can use a signed 32-bit displacement.
- A raw access can name a check made earlier in the block. To use
  a check from another block, the emitter needs a single definition
  of that proof name. The validator rejects [repeated proof names](../rocq/backend/Amd64WordTotalExamples.v#repeated_across_blocks)
  even when the emitter could resolve each use locally.

What about registers? Two proofs divide the work. The
[allocator theorem](../rocq/backend/RegsValidatorComplete.v#allocate_regs_total)
shows that the allocator finds a map that passes its validator.
The [emitter theorem](../rocq/backend/Amd64WordEmitter.v#accepted_map_safe)
works for every map the validator accepts. The [connection](../rocq/backend/Amd64EmitSupply.v#lowered_allocation)
uses dominance in the source to show that every temporary the
machine needs on entry comes from a parameter. It accounts for
instructions that the emitter combines.

The [compiler theorem](../rocq/backend/Amd64WordTotal.v#ordinary_total)
produces a plan, frame, allocation, assembly, calling interface
and a table of facts at each instruction. We [prove the checker
accepts](../rocq/backend/Amd64WordCertificate.v#words_certified).
The ordinary compiler can skip building and checking that table.
The runtime bounds checks still run.

## Can one function capture a jump in another?

The AMD64 model finds the first matching label in the file. The
IR treats the number seven and the name `"7"` as distinct. The
[printer gives them the same spelling](../rocq/backend/Amd64WordFileExamples.v#same_entry).

For the [whole-file theorem](../rocq/backend/Amd64WordFile.v#file_explanations)
we require global definitions to use atoms without dots. Function
names also leave the prefix `pizlonated` to the data emitter.
[These conditions](../rocq/backend/Amd64EmitGlobals.v#clear_globals)
and validation keep earlier definitions from capturing labels.
We can enter either function in [a file that also contains data and
an alias](../rocq/backend/Amd64WordFileExamples.v#mixed_safe).

We can [start before check insertion](../rocq/backend/Amd64WordPipeline.v#unchecked_file_safe)
with well-formed unchecked IR. In any optimization mode, if check
insertion and rewriting produce final IR that passes the source
test, the driver produces all the pieces. For a function in a mixed
file outside this set, the [earlier result](../rocq/backend/Amd64WordModule.v#compiled_native)
still applies when compilation succeeds and the assembly labels
are distinct.

Starting at a typed entry with a [proper call frame](../rocq/backend/Amd64AuditWorld.v#well_placed)
and a [runtime that respects the frame and permissions](../rocq/backend/Amd64AuditCheck.v#poll_contract),
every attempted memory access has permission, even one that faults.
The proof covers the modeled instructions. The assembler, linker and
processor remain outside it.

A safe load can read the wrong byte. [Try changing the load](https://filnix.org/read-byte/) or
[change a register in a loop](https://filnix.org/relay-loop/).
The proofs for [word copies](#which-bytes-does-the-copy-write) and
[loops with two checks](#why-can-the-last-store-skip-its-check)
also tell us what data those particular programs write.

## One check covers two accesses

Our [input](../rocq/backend/Amd64ByteSource.v#byte_source) stores eight
bytes at `p`. The next block reads one byte at `p + d`. Nanofil
checks the store. If we can write the word, we can read any one of
its bytes here. Nothing in between can revoke that permission.

In the compiler’s intermediate representation (IR), the optimized load
names `chk0`, the store’s check. With the pointer in `%r10` and an
offset of three, the AMD64 load looks like this.

```asm
leaq 3(%r10), %rax
movzbl (%rax), %r10d
```

The name `chk0` is gone. How do we know that `%r10` still holds the
address we checked? Could a jump have brought us here without going
through the check?

The [assembly audit](../rocq/backend/Amd64AuditRun.v#table_safe)
answers both questions for this function. But it would also accept
seven in place of three. Both bytes lie in the word. We need to
decide what we want to prove and how often we want to prove it.

## Four questions about the same load

| Question | Check one compilation | Prove once for the compiler |
| --- | --- | --- |
| May it read that byte? | Check the [permissions at each instruction](../rocq/backend/Amd64AuditSafety.v#audited_memory_safety). | Prove that [the emitter supplies a passing table](../rocq/backend/Amd64WordCompiler.v#ordinary_checked) for the word instruction set. |
| Did it read the requested byte? | Check the [accesses, stored word and result on return](../rocq/backend/Amd64ByteAgreement.v#validated_byte_return). | Prove [how the compiler’s output runs](../rocq/backend/Amd64ByteLowering.v#byte_lowering) for every literal and offset in the family. |

The two columns share a proof. First we prove what follows if the
checker accepts some assembly and a table of facts. It makes no
difference who wrote the assembly or found the facts. Then we
construct tables for the [actual output](../rocq/backend/Amd64ByteCertificate.v#byte_checked)
and prove that [the checker accepts them](../rocq/backend/Amd64ReadbackByte.v#byte_result_checked).
The ordinary compiler can skip both audits for these inputs.
It still emits the runtime check on the store.

The distinction between rows matters after a branch. If we accept
a safe load of byte seven and its value controls a jump, we can no
longer use the IR’s choice of branch to justify the next load.
The safety audit checks both edges. A proof that follows just the
IR path would have to show that the machine made the same choice.

## Can the emitter supply the proof?

The register allocator knows where it put the pointer. The emitter
knows which instructions use it. We can use both facts to generate
a certificate, a table that says what must hold before each line
of assembly. The checker still verifies the table against the code.

Our [test function](../rocq/backend/Amd64EmitExamples.v#source)
has three blocks. The first stores 19 through a pointer. The middle
one reads the word and stores it back. The last reads it again and
returns. The optimizer keeps only the first bounds check.

Our [first proof](../rocq/backend/Amd64EmitExamples.v#relay_safe)
let the assembly audit supply the facts around the middle block.
The [block rule](../rocq/backend/Amd64EmitBlock.v#certify_goto_block)
handles a sequence of word loads and stores in registers and a direct jump or
fallthrough without moves. It needs one set of facts that survives
the whole block. That makes two everyday operations awkward.
A check adds a fact. A load can destroy one.

### What changes when the check succeeds?

We now [generate the table](../rocq/backend/Amd64EmitGuardExample.v#two_paths)
from the typed entry without assuming any permission to access
object data. Each instruction receives the facts its predecessor
left behind. Each branch to the failure handler carries the facts
available at that branch. The handler gets only what all those
branches have in common.

| Point in the function | What the checker knows |
| --- | --- |
| Before the first store | The address in `%rax` came from the caller. The capability in `%rcx` is nonzero. |
| At the store | The checker recognizes the completed guard and establishes permission to write eight bytes. |
| In the middle block | The load and store can reuse that permission through `%r10`. |
| After the last load | The result has overwritten `%r10`. We can no longer use it as the original address. |
| In the failure handler | The first branch could have found a null capability. The handler cannot assume the store had permission. |

Rocq [checks these changes](../rocq/backend/Amd64EmitGuardExample.v#distinct_facts).
We can [derive permission for a word](../rocq/backend/Amd64EmitGuard.v#guard_covers_word)
from the guard and its operands. The [sequence proof](../rocq/backend/Amd64EmitGuard.v#guard_then_words)
carries it through the store and subsequent accesses to that word.

This explains why register reuse can be safe at the last load
and wrong one instruction earlier. In our [loop test](../rocq/backend/Amd64EmitExamples.v#backedge_and_mutations),
loading into the pointer register destroys the address needed by
the next store. The checker refuses the loop. It also [rejects a
table](../rocq/backend/Amd64EmitGuardExample.v#rejected_changes)
that grants the failure handler the permission from the success path.

### What would let us skip the audit?

Our [contract in Rocq](../rocq/backend/Amd64EmitSafety.v#certifies_by)
starts with `valid md = Some true` and a description of the IR
we support. We must produce the compiler's ordinary output and
a certificate that passes a sound checker. The [safety theorem](../rocq/backend/Amd64EmitSafety.v#certified_safe_by)
then applies under the usual caller and runtime assumptions.

We first [met the target](../rocq/backend/Amd64EmitGuardExample.v#relay_certified)
for one function by computation. Then we let the number of
instructions vary. Each new loop still needed a proof of which
registers the allocator selected.

The [instruction rule](../rocq/backend/Amd64WordSubset.v#supported_inst)
lets the graph vary too. We use the [facts at block entry](../rocq/backend/Amd64WordSubset.v#validated_entries)
and [liveness](../rocq/backend/Amd64EmitAllocation.v#allocation_agrees)
to tell the checker what must be true before each line.

If a check ends a block, we can [learn its result on the edge](../rocq/backend/Amd64AuditArrival.v#arrive_with)
into the next label. In the [branching loop](../rocq/backend/Amd64WordFileExamples.v#permission_before_label)
that one change lets the checker accept the original code. It
still rejects the out-of-range store.

## Who inserts the checks?

Start with a function that writes eight bytes at `p`. It sets
`a = p + d`, writes a byte at `a`, writes another word at `p`
and finally writes two bytes at `a`. There are no checks in
[the input](../rocq/backend/Amd64Overlay.v#ordinary_source).
The compiler [inserts a check at every store](../rocq/backend/Amd64OverlayInsert.v#ordinary_insert).

What happens when we change the offset by one?

| Offset | Bytes the last store needs | What happens in combined mode |
| --- | --- | --- |
| Six | 6 and 7 | The first check covers both bytes. |
| Seven | 7 and 8 | The first check fixes the lower bound. The compiler tests the upper bound again. |

[Rocq checks the example](../rocq/backend/Amd64OverlayCompiler.v#last_halfword_crosses).
Notice why the optimizer cannot simply reject seven. The caller
might have passed a much larger buffer. Only the runtime knows
where that allocation ends.

The [general theorem](../rocq/backend/Amd64OverlayCompiler.v#ordinary_store_lowering)
lets the function write any number of integer literals after the
first word. The first change uses `a`. Later stores use either
pointer and can write one, two, four or eight bytes. In every
optimizing check mode the compiler redirects all the stores
to the first check exactly when they all fit in that word.

When they fit, we also [prove safety of the actual output](../rocq/backend/Amd64OverlayCompiler.v#ordinary_stores_safe).
The optimizer [uses the offset](../rocq/backend/Amd64OverlayReuse.v#reused_stores)
to redirect each access to the first check.

Even the now unused addition matters. The [allocator](../rocq/backend/Amd64OverlayAllocate.v#over_allocate)
puts its result in `%r11` while the remaining stores still need `p`
in `%r10`. The [assembly certificate](../rocq/backend/Amd64OverlayCertificate.v#overlays_certified)
accounts for that write. The two-check case at seven falls
outside this native theorem.

## Which bound can the compiler omit?

Suppose the first store writes bytes zero through seven. The next
store writes a **whole word** starting at byte four. We already
know the object starts at or before byte zero. We still need to
know whether it extends through byte eleven.

| Second address | What the first check tells us | What combined mode does |
| --- | --- | --- |
| `p` | Both words use the same bytes. | It reuses the first check. |
| `p + 4` | The start is high enough. | It tests the upper bound. |
| `p - 4` | The end is low enough. | It tests the lower bound. |

The [optimizer proof](../rocq/backend/Amd64TwinNarrow.v#twin_half)
works for every nonzero signed 32-bit displacement. In this range,
[validation rejects the opposite choice](../rocq/backend/Amd64TwinFinal.v#twin_valid_iff).
A half check still has to handle address arithmetic and the
object flags. The [machine proof](../rocq/backend/Amd64EmitHalf.v#half_segment)
follows the actual comparisons and branches.

Now alternate between the two addresses as often as you like.
Each later word store can use the proof for its own address.
The [allocator](../rocq/backend/Amd64TwinAllocate.v#twin_allocate)
can give the more frequently used pointer the first register.
If the program finishes with `p` early, the addition can overwrite
it. The certificate [reads those choices](../rocq/backend/Amd64TwinCertificate.v#certify_twin)
from the compiler.

The [compiler theorem](../rocq/backend/Amd64WriteCompiler.v#all_word_pairs_lowering)
starts with ordinary unchecked IR and covers **every check mode**.
The stores write arbitrary integer literals. The two words may
overlap, coincide or lie far apart. The displacement must fit in
a signed 32-bit integer.

The compiler emits a complete listing, and the checker
[accepts that listing](../rocq/backend/Amd64WriteCompiler.v#all_word_pairs_checked).
Every attempted payload access from the typed entry has permission
under the caller and runtime assumptions. This theorem concerns
safety. It does not say which value wins where the words overlap.

## What if the optimizer widens a check?

Return to the stores at `p` and `p + 4`. Together they occupy
twelve bytes. Suppose we keep alternating between those addresses.
Here is what three check modes do with the same input.

| Mode | What does the compiler check? |
| --- | --- |
| Reference | It checks eight bytes at every store. |
| Combined | It checks the first word, then the upper bound and flags for the second. Later stores reuse those checks. |
| Scheduling | It checks twelve bytes up front and renews permission for the second word. Later stores reuse those checks. |

The [scheduled check](../rocq/backend/Amd64WriteTests.v#scheduled_two_widths)
can reject the very first store if the object ends after byte seven.
The first store still writes only eight bytes. The compiler has
moved a test for a later access ahead of it. This is one reason to
distinguish safety from the timing of a failure.

The compiler [reads the check widths](../rocq/backend/Amd64WriteCertificate.v#explain_full)
from the selected instructions. The checker verifies each guard and
follows its branches to the actual handler. We can [check all the
destinations at once](../rocq/backend/Amd64EmitGraph.v#graph_checked).
Each label states which facts its block needs on entry. Every
incoming branch has to justify those facts, even on a backedge.

We [ran the compiler in every mode](../rocq/backend/Amd64WriteTests.v#across_all_modes)
and [changed individual instructions](../rocq/backend/Amd64WriteTests.v#width_mutations).
The checker refuses a shorter check when the certificate still
claims the original width. It also refuses a branch to a missing
handler.

## How many stores can share a check?

Consider a function that fills in a record. It checks a span at
`p`, writes an eight-byte word there, then writes integer fields
at constant offsets. The fields can overlap. What happens if
the last field starts seven bytes into an eight-byte span?

| Last store | What the IR validator decides |
| --- | --- |
| Write a byte at offset seven | The byte fits. |
| Write two bytes at offset seven | The second byte falls outside the span. |
| Write two bytes at offset six | Both bytes fit, even if an earlier store wrote them. |

[Rocq proves this rule exactly](../rocq/backend/Amd64PatchValid.v#patch_valid_iff).
The first word and every field must fit. The function can write any
list of one-, two-, four- and eight-byte integer literals. The
[input family](../rocq/backend/Amd64Patch.v#patches) limits the span
to the largest positive signed 32-bit immediate. A
[larger check can pass validation](../rocq/backend/Amd64PatchFuse.v#patch_immediate_limit)
and still fail to compile.

What does [the compiler theorem](../rocq/backend/Amd64PatchCertificate.v#patches_certified)
add? For every valid input in this family, the ordinary backend
succeeds and emits assembly for which we can build a complete
certificate. The [entry theorem](../rocq/backend/Amd64PatchCertificate.v#patches_safe)
covers every attempted access, including a store whose bytes a
later store overwrites. It assumes the usual caller layout and
runtime contract. The pointer can still have a bad address.

Three details make the result useful beyond this example.

1. The proof [derives the choice of `%r10`](../rocq/backend/Amd64PatchAllocate.v#pointer_allocate).
   [Allocation soundness](../rocq/backend/Amd64PatchLive.v#pointer_reads_agree)
   tells us what each read means once we have the assignment.
2. The [guard](../rocq/backend/Amd64EmitBounds.v#full_segment) establishes
   permission to read the header before it establishes permission
   to write the payload. A large literal can put a
   [move](../rocq/backend/Amd64EmitLiteral.v#literal_segment) between
   the last branch and the first store. The permission survives it.
3. The [producer](../rocq/backend/Amd64PatchCertificate.v#explain_patch)
   uses the selected instructions and homes. The
   [checker](../rocq/backend/Amd64EmitValidate.v#explanation_sound)
   needs no reason to trust the producer. It checks each edge
   against the actual listing, including the branches to the
   [failure handler](../rocq/backend/Amd64PatchPath.v#patch_failure_pc).

The [mutation tests](../rocq/backend/Amd64PatchTests.v#patch_mutations)
show the limit of this guarantee. Widening the last store past
the end fails the audit. Changing the value it writes can pass.
The certificate producer runs in Rocq. The production compiler
still uses its existing audit when requested.

## What can change under one certificate?

Suppose we want to copy eight bytes in a sixteen-byte buffer.
We read at offset zero and write at offset one. The two words
overlap. The function can store the same word at more offsets.

The [IR function](../rocq/backend/Amd64WordMoves.v#move_function)
checks the whole span for writing. Its `Touch` instruction consumes
the proof without accessing the data. Here is the copy after
the [emitted guard](../rocq/backend/Amd64EmitWordRun.v#guard_with_words).

```asm
leaq 0(%r10), %rax
movq (%rax), %r11
leaq 1(%r10), %rax
movq %r11, (%rax)
```

Why two registers? At the store we still need the pointer in
`%r10` and the value in `%r11`. We [prove where the live intervals
overlap](../rocq/backend/Amd64MovesAllocate.v#move_overlap) and
[which registers the allocator picks](../rocq/backend/Amd64MovesAllocate.v#moves_allocate).
The [allocation theorem](../rocq/backend/Amd64MovesLive.v#moves_reads_agree)
then relates each operand read to its unallocated counterpart.

The safety theorem starts with [validated IR](../rocq/backend/Amd64MovesValid.v#moves_valid_iff)
of this shape and an encodable check size. From those alone,
Rocq proves that [the compiler succeeds and produces a certificate](../rocq/backend/Amd64MovesCertificate.v#moves_certified).
Under the usual calling convention, [every attempted memory
access has permission](../rocq/backend/Amd64MovesCertificate.v#word_moves_safe).
A bad pointer can still take the failure path.

Now keep the certificate and edit the assembly.

| Edit | What happens |
| --- | --- |
| Read at offset one instead of zero | The address is safe, but it disagrees with the row. The checker refuses it. |
| Load into `%r10` | The next address calculation loses the pointer. The checker refuses it. |
| Write instead of reading at offset zero | The checker accepts. The guard permits both operations. |

These [edits](../rocq/backend/Amd64MovesTests.v#changed_operands)
illustrate a general [result about the rows](../rocq/backend/Amd64MovesReflect.v#audited_moves_iff).
For this family, the offsets must agree and every word must fit the span.
The rows leave the data in `%r11` unspecified. Rocq
[proves that a safe edit breaks the copy](../rocq/backend/Amd64MovesExample.v#safe_without_correspondence).

What if the IR was invalid to begin with? For every encodable
input in this family, the [checker tests the bounds of every word](../rocq/backend/Amd64MovesExact.v#move_trial_exact).
For example, the compiler can emit a store at offset nine, but
the checker rejects it. A displacement outside the signed 32-bit
range fails [during emission](../rocq/backend/Amd64MovesExact.v#moves_plan_exact).

### Why does a second load need a fresh name?

The word-move generator calls every load result `y`. Under [[ssa]],
`moves_valid` requires only stores after the initial copy. Both
`moves_valid_iff` and `copy_valid_iff` now characterize validation
exactly: every word fits and the tail contains only stores. A loop
can execute the same load on every trip. Its phi carries the counter.

The native audit sees offsets, not IR names. `audited_moves_iff` and
`move_trial_exact` therefore describe bounds independently of validation.
`moves_check_iff` equates acceptance with validity and an encodable size
when the tail contains only stores. The multi-load examples `slide_valid`
and `loop_boundaries` now show rejection. The direct emission and
execution proofs still cover the overlapping loads in `slide`.

To restore validation for those graphs, give each load a fresh name
and pass it to the following stores. The [general word subset](../rocq/backend/Amd64WordSubset.v)
limits integer parameters to two. It places no such limit on local names
or live values. The specialized move and loop proofs still assume one
`y` in their plans, live intervals, allocation and certificates. We
estimate that generalizing those proofs and the lowering argument would
touch 80 to 150 lemmas in 20 to 30 files.

## Which bytes does the copy write?

[Step through the directly emitted example](https://filnix.org/word-moves/).
It bypasses IR validation because its three loads all define `y`. Byte
eight starts with the value 8. The first store changes it to 7.
The next load starts at offset eight and sees 7. By the time the
function returns, that value appears at offsets zero and fourteen.

The [lowering theorem](../rocq/backend/Amd64MovesLowering.v#word_moves_lowering)
starts with validation and the shape of the checked IR. It gives
us the [full module output](../rocq/backend/Amd64BufferModule.v#certified_output),
an accepted certificate and a proof of native safety. The checker
does useful work in the execution proof too. Its
[row at the guard](../rocq/backend/Amd64BufferEntry.v#buffer_enter)
identifies the caller’s pointer after a spill and reload.

For each move we relate the register to the IR temporary and
[compare every object byte](../rocq/backend/Amd64BufferImage.v#payload_image).
After a store the comparison holds for the new memory. A later
load can overlap earlier stores without any special case.

| What the caller provides | What the machine does |
| --- | --- |
| The check grants access, and all the words are mapped. | The function [returns normally](../rocq/backend/Amd64MovesRun.v#moves_return). Every object byte agrees with the final IR memory. |
| The check grants access, but a word is missing a byte. | The machine [stops at the first missing word](../rocq/backend/Amd64MovesFault.v#moves_fault). Earlier stores remain visible. |
| The check denies access. | The [reporter](../rocq/backend/Amd64BufferReport.v#buffer_failure_run) receives the original pointer and the check descriptor. No instruction has attempted to access the buffer. |

These executions assume the usual calling convention, object
metadata and runtime contract, with a usable stack and thread
record. Success needs the same initial object bytes on both sides.
The failure path needs the linker to supply the two diagnostic
symbols. The [attempt theorem](../rocq/backend/Amd64EmitAttempts.v#ordered_attempts)
counts an operand before we know whether the instruction finishes.
The model executes typed assembly and stops at the runtime boundary.

## What must still be true on the second trip?

Copy eight bytes from `p` to `p + 1` twice. With nine writable
bytes and no other writer, we can watch the first byte spread.

```text
Before the loop   ABCDEFGH.
After one trip    AABCDEFGH
After two trips   AAABCDEFG
```

The [loop](../rocq/backend/Amd64CopyLoop.v#copy_loop) can store
the loaded word any number of times in each trip. The
offsets can overlap. It checks the buffer once per trip, then
decrements the counter and exits if the result is zero. On the way
back it may call the runtime. What can we count on when it gets
back to the check?

The [allocator](../rocq/backend/Amd64CopyAllocate.v#copy_allocation)
puts the address in `%rbx` and the counter in `%r12`. The runtime
must preserve both. The compiler saves the lower bound in the
frame. The scratch register `%r10` can hold the loaded word, then
the new count. Before the poll the emitter moves that count to
`%r12`.

| At this point | What the proof needs |
| --- | --- |
| The first trip falls through to the loop label. | The address and lower bound come from the caller. The loop has no permission to touch the buffer yet. |
| The guard succeeds. | Its span covers every word the IR validator accepted. |
| The guard fails. | The code can report the failure without touching the buffer. |
| The loop jumps back, with or without a runtime call. | The header can recover the same address and lower bound. It checks them again. |

Rocq [proves that the compiler supplies an accepted table](../rocq/backend/Amd64CopyCertificate.v#copy_loops_certified)
for every validated loop of this form with a check width that
fits a positive signed 32-bit integer. The proof starts with
checked IR. It derives the register assignment, the assembly
and the certificate. The [native safety theorem](../rocq/backend/Amd64CopyCertificate.v#copy_loops_safe)
applies to every reached operand, even on a trip that faults.

[Subtract two instead of one](../rocq/backend/Amd64CopyExample.v#safe_early_exit).
With a starting count of two the edited code exits after the
first copy. Rocq proves that the same table passes and that
the edited assembly fails to implement the loop.

## Did the loop copy twice?

[Compare the executions](https://filnix.org/copy-loop/).
The [compiler theorem](../rocq/backend/Amd64CopyLowering.v#copy_loops_lowering)
makes two predictions that the safety checker alone cannot make.

- **Which accesses occur?** Each trip attempts the same sequence
  of reads and writes at the same addresses. A rejected pointer
  reaches the reporter before the first load. If a word lacks
  storage, we know [which attempt stops the machine](../rocq/backend/Amd64CopyFault.v#run_copy_fault)
  and which stores have already taken effect.
- **Which bytes come back?** Suppose the initial bytes match the
  IR and the poll helper leaves object data alone. On return
  every object byte matches the final IR memory. A helper that
  [writes X between trips](../rocq/backend/Amd64CopyExample.v#shift_slow_changed)
  can change the letters to `XXABCDEFG` without changing the
  addresses the compiled function uses.

The [loop induction](../rocq/backend/Amd64CopyTrips.v#walk_trips)
uses the value of the counter. Each trip subtracts one before
testing for zero. An input of zero therefore means a full turn
through the 64-bit counter. The proof covers that case without
running all those steps.

For progress we need storage for the frame and thread record,
enough stack space, the symbols the linker supplies and a poll
helper that returns when called. The certificate tells us where
the compiler puts its own saves and reloads. That [lets us run
whole sequences](../rocq/backend/Amd64EmitPrivate.v#private_walk)
of stack and thread operations without assuming their individual
addresses. The helper's own operations lie outside this trace.

## Why can the last store skip its check?

Read a word at `p`. Write the value at `p + 1`. Then write
it back at `p`. Before optimization the compiler inserts a
full check before each operation. In the [emitted loop](https://filnix.org/relay-loop/)
the read has a full check, the first store checks one bound
and the flags, and the second store has no check at all.

The last store needs two facts. The read told us that eight
bytes at `p` lie inside the object. The first store told us
that the object is writable. The [assembly checker](../rocq/backend/Amd64AuditWriteAccess.v#spans_allow_sound)
can combine these facts because the capability is the same.
A write through an unrelated capability would be of no use.

We can ask how the compiler got there. The [input loop](../rocq/backend/Amd64Relay.v#relay_source)
has no checks. It can add any signed 32-bit displacement and
repeat stores at either address in any order. The proof covers
the combined, hull, getter and extended modes.

| Question | What the proof establishes |
| --- | --- |
| Did the optimizer change the result? | The [two interpreters agree](../rocq/backend/Amd64RelayEndToEnd.v#optimization_preserves_relay) on traps, returns and memory, even at a budget that cuts the loop short. |
| Does the compiler produce a safe listing? | [Validation and the loop shape](../rocq/backend/Amd64RelayCertificate.v#relay_loops_certified) suffice. The proof derives the register homes and the missing bound, constructs the table and proves that the checker accepts it. |
| Which operation stops first? | A [failed read check](../rocq/backend/Amd64RelayDenied.v#run_relay_read_denied) stops before the load. A failed write check can follow a successful load. A permitted but [unmapped word](../rocq/backend/Amd64RelayFault.v#relay_store_fault) can stop the machine before the next instruction. |
| Did the machine write the right bytes? | The [preservation theorem](../rocq/backend/Amd64RelayPreservation.v#ordinary_relay_preserves) compares the result with the fully checked IR, including every object byte and the order of the machine's attempts. |

The [caller](../rocq/backend/Amd64RelayPreservation.v#relay_caller)
supplies mapped data, a usable stack and thread record, accurate
metadata and the required symbols. The initial bytes agree with
the IR. The poll helper must return when needed and leave the
object data alone. The [safety proof](../rocq/backend/Amd64RelayCertificate.v#relay_loops_safe)
has weaker requirements. For example, an access still needs
permission when a byte is missing.

Change the first store to write the loop count. The machine
visits the same addresses in the same order. For the input
`ABCDEFGH.` with count one, the last store hides the error
except in the ninth byte. Rocq [proves the edit safe and
refutes preservation](../rocq/backend/Amd64RelayExample.v#safe_wrong_value).
This is why we compare the bytes as well as the attempted accesses.

## What the two-block compiler theorem covers

We start with a two-block IR function before instrumentation.
The compiler inserts checks, optimizes them in combined mode,
allocates registers and emits AMD64. The proof compares execution
of the validated final IR with the emitted function. It covers
every integer literal, including ones that require a separate
instruction to load the constant, and every byte offset from zero
through seven.

The [caller](../rocq/backend/Amd64AuditWorld.v#well_placed) supplies
a proper memory layout, accurate object headers and genuine
capabilities. The address itself can have any bits. The runtime
must respect its [contract](../rocq/backend/Amd64AuditCheck.v#poll_contract).
Under those assumptions we prove the
[order and addresses of attempted accesses](../rocq/backend/Amd64ByteAttempt.v#exact_attempts),
even when the next instruction faults.

With the stack and thread ready, the
[machine returns a value](../rocq/backend/Amd64ByteLowering.v#byte_returns_iff)
exactly when the IR returns that value and the word is mapped.
On return the machine has written the right eight bytes and left
the rest of the object data alone. A denied pointer reaches the
failure path before any data access. The reporter needs its two
symbols resolved. If the word has permission but a byte is missing,
the machine [stops at the store](../rocq/backend/Amd64ByteFault.v#faulting_store).

We can [locate the function in a larger module](../rocq/backend/Amd64ByteOpenLowering.v#byte_lowering_in_module).
We still execute that function in isolation. This result leaves the
C frontend, other control flow, linking and execution of encoded
bytes outside the proof.

## What survived the change of plan

The first audit worked backwards from instructions. It
[proposed facts](../rocq/backend/Amd64AuditRun.v#propose) for each line,
then checked them on entry and along every incoming edge. We kept
the [induction over control flow](../rocq/backend/Amd64AuditTable.v#control_induction).
We can change where the facts come from. We can even
[group instructions](../rocq/backend/Amd64SequenceExamples.v#one_row_for_two_lines)
if we check their effects and rule out
[jumps into the middle](../rocq/backend/Amd64SequenceExamples.v#back_edge_refused).

Our earlier [allocation proof](../rocq/backend/RegsProof.v#valid_alloc_sound)
relates live values to registers and stack slots in a simpler
machine. The new [location proof](../rocq/backend/Amd64LocationAgreement.v#compiled_locations)
uses that vocabulary to relate both words of a pointer to actual
registers and stack bytes. This matters because we once got the
address right and [returned the wrong lower bound](../rocq/backend/Amd64SharedExamples.v#repeated_flight_result).
Two pointers shared a stack slot. Reassigning one changed the other’s
capability.

We tested the same idea under pressure. We kept seven integers live
across the jump, forcing the allocator to spill the pointer. The
[IR executions agree](../rocq/backend/Amd64PressureIR.v#spilled_equivalent).
We proved [safety of the emitted function](../rocq/backend/Amd64PressureCertificate.v#spilled_source_safe)
and [where to find the pointer](../rocq/backend/Amd64PressureLocations.v#spilled_load_inputs)
for the whole family.

We also [compared the two layouts](../rocq/backend/Amd64PressureAgreement.v#spilling_preserves).
When both executions return, they agree on the result, the sequence
of object accesses and every byte of object data. With the frame
ready we can now
[follow the decision to the store or failure handler](../rocq/backend/Amd64PressureEntry.v#spilled_branch).
The [proof for the larger frame](../rocq/backend/Amd64PressureAgreement.v#spilled_lowering)
still leaves open when the machine returns.

## Where the IR helps

Consider a [function with two branches](../rocq/backend/Amd64CursorBranch.v#branch_source).
It stores four bytes at `p` and another four at `p + 12`. Then
it reads four bytes at `p + 4` or `p + 8`. Neither store covers
either load. But the two checked ranges belong to the same object.
The bytes in between belong to it too.

The ordinary audit refuses the load. With
[`--ir-hints`](gallina-backend.md#when-two-checks-cover-the-gap),
the checker asks which ranges the IR validator used. It checks the
[locations of the pointer words](../rocq/backend/Amd64CursorSuggest.v#rule_test)
and the two permissions on the incoming paths. Only then can it use
the [IR implication](../rocq/backend/Amd64CursorPermission.v#cursor_permission_local)
to justify the machine operand. We can [change the displacement or
bypass a guard](../rocq/backend/Amd64CursorHull.v#changed_address)
and see the checker refuse the result.

For this example we also prove [the actual addresses on both branches](../rocq/backend/Amd64CursorVisitExamples.v#branch_addresses).
Every time the machine reaches one of those loads, its address is
the corresponding offset from the incoming pointer. The
[report](../rocq/backend/Amd64CursorWitnessSafety.v#accepted_witnesses)
tells you which register holds that address and which input supplied
the capability. Permission alone cannot promise that a page is mapped.
We can [leave a hole](../rocq/backend/Amd64CursorHullFault.v#hole_between_stores)
between the two stores. Both succeed and the load faults.

A separate
[example with a join and a loop](../rocq/backend/Amd64CursorConvergence.v#both_loads)
carries that correspondence into a complete assembly listing.

## What survives a call?

A runtime call tests how much the proof really knows. Our
[loop](../rocq/backend/Amd64CursorLoopReturn.v#loop_returns)
can poll between trips. The helper must preserve the frame and
object headers, but it may change writable data. A
[returning example](../rocq/backend/Amd64CursorLoopExamples.v#three_slow)
reads a different byte on each trip. The permission survives.
The proof has to use the value in memory on that trip.

We can [count every visit to the load](../rocq/backend/Amd64CursorLoopTrace.v#loop_counted_return)
and relate the result to the last one. If the machine lacks permission
for the initial store, [it never reaches the loop](../rocq/backend/Amd64CursorLoopDenied.v#loop_denied_trace).

A call between two compiled functions needs another rule. Our
caller passes a pointer to a setter and then reads the word back.
Rocq proves that [no table for the ordinary checker](../rocq/backend/Amd64EmitLimits.v#no_ordinary_table)
can get this caller past the call instruction. Supplying better
facts cannot teach a checker how control returns.

The [direct call checker](gallina-backend.md#can-a-checked-function-call-itself)
tracks the suspended frame and the continuation. For every integer
literal in the setter, [a returning caller reads back its low 64 bits](../rocq/backend/Amd64FipLiteralResult.v#literal_round_trip).
We also [exhibit a run that returns](../rocq/backend/Amd64FipLiteralRun.v#compiled_literal_runs)
for each literal in one concrete memory layout.

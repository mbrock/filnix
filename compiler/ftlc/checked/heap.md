# A small collector for FTLC

Can FTLC reclaim memory without losing the distinction between an address
and permission to use it? Filip Pizlo suggested building a simple version
of libpizlo with a mark-and-sweep collector. We can try that design in
FTLC's own IR, with its allocator and linker, before tackling concurrency
or adopting another compiler's binary interface.

## An allocation can outlive its bytes

Suppose the program saves a pointer to A, frees A and allocates B at the
same address. An integer comparison can observe the reuse. A load through
the saved pointer must still trap, while a load through the new pointer
must work. Looking up the address in a table of live allocations would
give the old pointer permission to access B.

Instead, each allocation gets a separate descriptor. `free` revokes its
bounds immediately. The allocator can reuse the payload and shadow storage
while an old pointer still names the dead descriptor. Only the collector
can establish that nobody can use that descriptor again. It must trace
dead descriptors too, but it must never follow their former contents.

## The compiler tells the collector where to start

FTLC already maintains a shadow word for each pointer slot in memory. A
collector can follow those words without recognizing C types or guessing
which integers look like addresses. The harder question is what the
optimizer kept outside memory. A caller might hold only an interior
pointer in a register while a callee allocates.

The Pizlonator can publish capabilities before it lowers pointers to
machine words. Each call that could collect must let the collector read
the caller's roots, including the shadows of local aggregates. Globals
need roots even when no function holds their addresses. The first design
can retain some dead temporaries until the function returns. It cannot
miss a live one.

## What to try in order

1. Give `malloc` and `calloc` checked bounds and make `free` revoke all aliases.
2. Let the collector find pointers in every caller and in global variables,
   even when the current function has no way to reach them.
3. Stop at allocation points on a single thread. Mark with a scalar worklist
   and sweep unmarked allocations without moving live objects.
4. Force frequent collections and address reuse. Test that an unreachable
   cycle returns storage, a suspended caller keeps its interior pointer,
   and a stale alias still traps after reuse.
5. Extend the boundary to FTLC's libc. Check the ranges a string routine
   or system call can touch before passing it ordinary addresses.
6. Measure the cost of publishing roots and maintaining shadows. Try
   liveness analysis and lazy shadows where the measurements justify them.

## What Nanofil can tell us

Nanofil [defines reachability](../../../nanofil/rocq/backend/SelectRuntime.v)
from frame slots, published globals and shadow edges. Its
[retention theorem](../../../nanofil/rocq/backend/SelectRetained.v) narrows
the set of objects the proof needs to represent on the same machine state.
It does not prove that a native sweep or a subsequent allocation is safe.
The [allocation contract](../../../blocks/2026/12/b-2026-12-28-allocation-address-reuse.xml)
still excludes address reuse.

We can share examples and compare heap graphs without sharing object
headers. The [direct emitter](../../../experiments/ftlc-nanofil/README.md) already gives us
a way to run programs against Fil-C's real collector. The independent pass
lets us change the layout and test which assumptions actually matter.

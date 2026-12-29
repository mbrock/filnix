# Pointer types and capability checks in FTLC

With `--pizlo-stack`, FTLC checks accesses to stack objects, globals and
string literals. The pass adds checks and a private calling convention to
FTLC's own IR before native optimization. It uses neither Nanofil nor the
[direct Fil-C emitter](../ftlc-nanofil/README.md). It cannot exchange
checked pointers with Fil-C binaries and does not provide full memory safety.

The [heap design](heap.md) explains how to reclaim storage without giving
an old pointer access to a new allocation at the same address.

Run these commands from the repository root. The [example](stack.c) fills
two arrays of different sizes. With no arguments it exits successfully.
With one argument it tries to write three elements to the smaller array,
which has room for two. The third store triggers `ud2` and Linux sends `SIGILL`.

```sh
exp=experiments/ftlc-ptr
cc=$(nix build --impure -f "$exp" --no-link --print-out-paths)/bin/ftlc
"$cc" -O3 --pizlo-stack "$exp/stack.c" -o stack
./stack
(ulimit -c 0; ./stack overflow)
```

## How the checks work

The [pass](pizlo.cpp) pairs each pointer with a capability that identifies
its allocation. The allocation's descriptor holds its base address, size and
owner. Pointer arithmetic changes only the address. A second phi alongside
the pointer phi selects the capability from the same path. Converting an
integer to a pointer gives it no capability, even if the integer came from
a valid pointer. Checked compilation rejects static initializers that would
fold an integer round trip into a pointer relocation.

Before a load or store, the pass checks that the access fits in the object
and that its offset is at most `size - width`. An offset below the base
looks large under unsigned comparison. Checking `size >= width` separately
prevents the subtraction from wrapping and admitting an oversized access.
When the pass can trace the address back to an allocation through additions
and subtractions, it uses the known bounds directly. Otherwise it reads the
descriptor. The pass then lowers pointers to machine words.

To compare the input with the optimized result, use `--emit-ptr-ir` and
`--pizlo-stack --emit-ir` separately. The former stops after lowering at
`-O0` and after local promotion at higher levels. The latter runs the full
pipeline at the selected optimization level.

```sh
"$cc" -O1 --emit-ptr-ir "$exp/stack.c" | sed -n '/^func fill(/,/^}/p'
"$cc" -O3 --pizlo-stack --emit-ir "$exp/stack.c" | sed -n '/^func fill(/,/^}/p'
"$cc" -S -O1 --emit-ptr-ir "$exp/pointers.c" | sed -n '/^func walk(/,/^}/p'
```

## What the loop keeps

The loop increments an `int *` and decrements a `long`. At the loop header,
each phi selects the initial value or the value from the previous iteration.
FTLC's existing `promote_allocas` pass carries the type of each slot into the
phi. The pointer advances by four bytes. The counter stays an integer.

```text
%27:ptr = Phi [b0: %2], [b2: %15]
%29:i64 = Phi [b0: %8], [b2: %20]
%15:ptr = Add %27, 4
```

The bounds pass needs to know which value is the cursor. Stock FTLC gives
both values the same type on x86-64. The [patch](ptr.patch) gives the cursor
its own type without making instructions larger. Each instruction still fits
in one 64-byte cache line. Ordinary compilation never creates the extra casts.

## Where the Rocq design fits

| Operation | FTLC with `--emit-ptr-ir` | Nanofil in Fil-C mode |
| --- | --- | --- |
| Offset a pointer | `Add` or `Sub` takes `ptr, i64` and returns `ptr`. | `P, L` gives `P`. The result inherits the base pointer's capability. |
| Subtract two pointers | Two `PtrToInt` operations precede integer subtraction. | `Ptoi` extracts the address. `Itop` converts an integer back without granting a capability. |
| Join control flow | The existing pass builds `Phi` with type `ptr`. | Promotion gives pointer slots the class `P`. |
| Load a pointer | `Load.ptr` differs from `Load.i64` even when both read eight bytes. | A check produces an address proof `A`. The pointer load reads the address and capability together. |

Nanofil's [class rules](../../nanofil/rocq/theories/core/Syntax.v) separate
pointers from checked addresses and checked call targets. Its
[promotion pass](../../nanofil/rocq/backend/Promote.v) preserves the slot
class. Its [Pizlonator](../../nanofil/rocq/backend/Pizlonate.v) then turns
pointer arithmetic and memory accesses into operations on addresses and
capabilities. The FTLC verifier checks pointer types before and after
promotion. It has no equivalent of the checked address or call target yet.

## How a pointer crosses a call

The caller passes the original arguments, then the callee's stack depth,
then one capability per pointer argument in parameter order. A function that
returns a pointer returns the address as usual and writes its capability to
a slot supplied as the last argument. FTLC still uses its own register
allocator and stack argument handling. The pass disables register packing
for aggregates so a struct and its shadow stay together.

The [object example](objects.c) builds a list that ends in a self-referential
global. `walk` can return a pointer into the caller's array or into the global.
It cannot return a usable pointer into its own frame. A return, store or copy
clears the capability if the target belongs to a deeper frame than the
destination. This rule also rules out temporarily borrowing a local through
a global, even while the local is alive. The pass does not track the end of a
variable's scope within one frame.

## What a byte copy preserves

A pointer still occupies eight bytes in a C object. If the program accesses
pointers in memory, each descriptor has a shadow word for every eight bytes
of the object. A pointer store updates the matching word. An integer store
clears every word it touches, even if it writes the same bytes back.

The pass checks both ranges before FTLC expands a struct copy or `memcpy`.
Only complete slots aligned relative to both allocations carry capabilities.
`memmove` moves the shadow in the same direction as the data when ranges
overlap. `memset` clears the affected slots. A zero-length operation leaves
the shadow alone.

## What still needs a runtime

`main` keeps its native signature, so `argv` arrives without a capability.
The pass leaves FTLC's runtime uninstrumented and rejects other runtime calls,
including allocation and I/O. It also rejects native callbacks, `setjmp`, raw
system calls and thread-local addresses. It checks allocation bounds rather
than field bounds and traps on unaligned pointer slots. There is no heap,
garbage collector or protocol for concurrent pointer updates in this mode.

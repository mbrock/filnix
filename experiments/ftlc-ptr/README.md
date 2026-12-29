# Pointer types and stack bounds in FTLC

This experiment adds a pass to FTLC that checks accesses to local arrays.
FTLC's own optimizer and code generator turn those checks into native code.
The compiler uses neither Nanofil nor the [direct Fil-C emitter](../ftlc-nanofil/README.md).
It keeps the native ABI and does not provide full Fil-C memory safety.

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

The [pass](pizlo.cpp) tracks two extra integers for each pointer: the base
address and size of the allocation. Pointer arithmetic changes only the
address. Where two paths meet, the pass adds two phis alongside the pointer
phi so all three values come from the same path. An integer converted to a
pointer gets a size of zero, even if the integer came from a valid pointer.

Before a load or store, the pass checks that the access fits in the object
and that its offset is at most `size - width`. An offset below the base
looks large under unsigned comparison. Checking `size >= width` separately
prevents the subtraction from wrapping and admitting an oversized access.
The pass then lowers pointers to machine words and runs native optimization.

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

## Where types stop helping

`move_ptr` and `move_word` show why stores need a type. `move_bytes` shows
why a type alone cannot decide what to copy. Its `memcpy` takes two addresses
and a byte count. Native FTLC can expand it to an integer load and store.
A safety pass must handle the copy before that expansion so it can also copy
or clear the affected shadow entries.

The stack pass rejects pointer loads and stores left after promotion, calls
with pointer arguments or results, global addresses, bulk copies, `setjmp`
and raw system calls. It leaves FTLC's runtime uninstrumented. Incoming
pointers such as `argv` carry no bounds. The pass checks the extent of a
stack allocation, not the lifetime of a local variable or the bounds of a
field within a struct.

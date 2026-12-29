# Pointer types in FTLC

This experiment keeps pointers distinct from integers while FTLC lowers C and
C++ to its own IR and promotes local variables to SSA values. It stops there.
It does not check memory accesses or change the ABI. The compiler uses neither
Nanofil nor the [direct Fil-C emitter](../ftlc-nanofil/README.md).

Run these commands from the repository root. The last command prints the loop
in [pointers.c](pointers.c). Use `-O0` to see the local variables before
promotion. Any higher level requests promotion alone. FTLC skips promotion
for functions that call `setjmp`.

```sh
exp=experiments/ftlc-ptr
cc=$(nix build --impure -f "$exp" --no-link --print-out-paths)/bin/ftlc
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

Stock FTLC represents both values as `i64` on x86-64. Its `inbounds` flag
can describe an addition, but it cannot tell a later pass which phi carries
a pointer. The [patch](ptr.patch) adds a type to the existing enumeration.
An instruction still fits in one 64-byte cache line. Only `--emit-ptr-ir`
requests the new types. Ordinary compilation never creates the extra casts.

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

The next experiment should check that a loop stays inside a local array.
The loop needs to carry the array's capability alongside the current address.
Two integer phis can select the address and capability from the same incoming
edge. Advancing the cursor changes only the address. Casting an integer to a
pointer gives it no capability, so a load through that pointer must fail.

Starting with a local array lets us test those rules without changing the
calling convention, allocator or collector. Function IDs, inline assembly,
atomics and raw system calls still need separate rules.

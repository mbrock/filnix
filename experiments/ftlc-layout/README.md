# One FTLC object, two collectors

Can a small synchronous collector run the same machine code as FUGC? For
[this program](list.c), the choice can wait until link time. The compiler
emits one object file. Both runtimes use its bounds checks, pointer stores,
root frames and loop polls without rewriting any instructions.

Run the [check](check.py) from the repository root on x86-64 Linux with
Nix, Python 3 and a native C compiler:

```sh
python3 experiments/ftlc-layout/check.py
```

The [direct emitter](../ftlc-nanofil/direct.cpp) compiles `list.o` at
`-O0` for the staging Fil-C ABI. The native compiler links it with
[small.c](small.c) and the host libc. Staging Fil-C Clang links the same
file with libpizlo and Fil-C libc using `--as-needed`. A third build uses
[checked FTLC](../../compiler/ftlc/checked/README.md) at `-O3` with its own descriptors and
embedded libc. Only the first two runs hold generated code constant.

## The collector can change a capability without changing its address

The second word of a pointer names the start of the payload, called the
lower. The two words below it hold the upper bound and a shadow address
with flags. The small collector keeps two private list links before that
header. It walks the thread's frame chain and reads each function's root
count from the call site. It follows the shadow words of reachable objects.

`free` closes the bounds immediately. Before returning the storage to the
allocator, the collector replaces every reachable lower for that object
with the lower of a permanently empty object. The address word stays the
same. An optimizing compiler that spills a lower for collection must use
the updated value afterwards. Keeping the old value in a register across
the call would defeat this scheme if the allocator reused the storage.

The test keeps an interior pointer and a pointer in a heap field across
two forced collections in a callee. It checks the live values, frees the
object and repeats the collections. Separate runs try each stale pointer.
The small runtime must report a redirected lower, and FUGC must report a
read from a freed object. A crash alone does not pass either check.

## The small runtime only covers this program

The synchronous collector runs at allocation or on explicit request. The
generated code still tests for marking and handshake requests, but the
small runtime never sets them. It implements only the entry points this
test uses. It has no threads, signal handling, global root registration,
atomic pointer boxes, stack limit enforcement or general libc interface.
It cannot replace libpizlo for arbitrary objects or share a live heap with
FUGC. The optimizing pass still uses its original descriptor convention.

The check alternates the executables after a warmup. It reports median
wall time for 31 immediate exits and 11 runs that build, traverse and drop
1,024 lists of 1,024 nodes. Each run checks the sum of the node values.
Both times include startup and exit. ELF sizes exclude shared libraries.

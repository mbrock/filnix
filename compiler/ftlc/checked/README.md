# Pointer types and capability checks in FTLC

With `-fchecked-pointers`, FTLC checks accesses to stack and heap objects,
globals and string literals. The pass adds checks and a private calling convention to
FTLC's own IR before native optimization. It uses neither Nanofil nor the
[direct Fil-C emitter](../../../experiments/ftlc-nanofil/README.md). It cannot exchange
checked pointers with Fil-C binaries and does not provide full memory safety.

The [heap design](heap.md) explains how to reclaim storage without giving
an old pointer access to a new allocation at the same address.

Run these commands from the repository root. The [example](stack.c) fills
two arrays of different sizes. With no arguments it exits successfully.
With one argument it tries to write three elements to the smaller array,
which has room for two. The third store triggers `ud2` and Linux sends `SIGILL`.

```sh
nix shell .#ftlc-tools -c ftlc -fchecked-pointers compiler/ftlc/checked/stack.c -o stack
./stack
(ulimit -c 0; ./stack overflow)
```

Pass `-fchecked-pointers` at the final link. For a build with separate
compile and link steps, use `nix shell .#ftlc-tools -c make CC=ftlc-checked`.
The driver links FUGC by default. Add `-fuse-gc=small` for a single-threaded
program. The `ftlc` command without these options still builds plain programs.

The build also compiles LZ4 and its `simple_buffer.c` example together.
The example compresses a string, resizes the buffer and checks each byte
after decompression. The build compares its output under forced collection
with the same example compiled by upstream FTLC. It also runs the double
buffer, ring buffer and line-by-line examples on LZ4's own source file
and compares each decoded file with the original.

The build compiles `cat`, `echo`, `cmp`, `comm`, `tsort`, `head`, `seq`,
`split`, `tail` and `uuencode` from [sbase](https://core.suckless.org/sbase/)
without source changes. When `cat` cannot open a file, it forwards a list
of arguments to `vfprintf`, prints the system error and continues with
the next file. The check compares both the diagnostic and the bytes it
copies. `tsort` builds a graph on the heap. The test makes `getline` grow
its buffer while the collector must keep the graph alive.

Several programs choose a callback at run time. `tail -n 2` saves the last
two lines, while `tail -n +2` skips the first line. `uuencode` selects
its base64 encoder when the user passes `-m`. The tests exercise both
choices in each program.

The build also compiles `wc`, `tr`, `paste`, `expand` and `unexpand` from
the same sbase sources. `tr` selects a character test from a table of
function pointers. Both `tr` and `wc` use `bsearch` to look up Unicode
characters, so one callback can invoke another.

The filesystem tests use `mkdir`, `mkfifo`, `tee`, `link`, `unlink` and
`rmdir` to create and remove a directory tree. They check how `basename`
and `dirname` handle trailing slashes. They also compare the logical and
physical paths that `pwd` and `readlink` report for a symbolic link.

The [build](compiler.nix) adjusts three sbase programs in both builds.
It gives `sort` a comparator with the prototype that `qsort` calls. The
two 224-bit checksum programs each reserve 28 bytes but ask a helper to
write 32. The checked builds trap on the excess stores. `sha224sum` now
requests seven four-byte words. `sha512-224sum` takes the first 28 bytes
from a temporary that can hold all four eight-byte words.

## Run the checked utilities

The `ftlc-demo-sbase` package puts the checked programs in `bin` and the
same programs built by upstream FTLC in `libexec/native`. Both builds use
`-O3`. The checked programs collect when they exhaust the allocation budget.

```sh
tools=$(nix build .#ftlc-demo-sbase --no-link --print-out-paths)
"$tools/bin/seq" -w 8 0.5 10 | "$tools/bin/head" -n 3
printf 'héλlo\n' | "$tools/bin/tr" '[:lower:]' '[:upper:]'
python3 experiments/ftlc-ptr/bench.py "$tools"
```

The [benchmark](../../../experiments/ftlc-ptr/bench.py) alternates the two builds and reports median
wall times over eleven runs each. Each measurement includes process startup
and I/O. The script checks the output after stopping the clock. `head` and
`split` read 4 MiB of text, `seq` prints 100,000 numbers and `tsort` orders
a chain of 1,100 edges. `wc` counts lines, words and characters in 640 KiB
of UTF-8 text. `tr` converts the same text to uppercase.

## How to run SQLite in memory

The `ftlc-demo-sqlite` package builds SQLite with a small [query driver](query.c).
It takes a SQL script as one argument and starts a fresh in-memory database
on each invocation. It prints one row per line and separates columns with
`|`. The build compares transactions, sorting, recursive queries and sums
with the same driver linked to unmodified SQLite under plain FTLC.

```sh
db=$(nix build .#ftlc-demo-sqlite --no-link --print-out-paths)
"$db/bin/query" 'CREATE TABLE t(x); INSERT INTO t VALUES(6),(7); SELECT sum(x) FROM t;'
```

SQLite temporarily stores pointers to local variables inside its caller's
query state and on the heap, for example during `GROUP BY ... ORDER BY ...
LIMIT`. Checked FTLC keeps those variables on the heap while their function
is active and revokes them when it returns. The only remaining [patch](sqlite.patch)
selects SQLite's single-threaded fallback for atomic operations, and the build
checks the results against plain FTLC on both collectors.

The `query` builds disable threads, memory mapping, extension loading and the
write-ahead log. The driver cannot interrupt a running query. The checked
build selects SQLite's single-threaded fallback for atomic operations.
It keeps SQLite's volatile accesses to the interrupt flag and running
sums. The build checks that summing `1e16`, `1.0` and `-1e16` gives `1.0`.

The same package also builds [threaded-query](threaded-query.c) with
`SQLITE_THREADSAFE=1`. Four pthreads share one SQLite connection. Each
prepares its own statement and increments the same counter 10,000 times.
Pass `independent` to give each client its own in-memory database. The
build checks each counter and the total of `40000` in both modes.

```sh
"$db/libexec/native/threaded-query"
"$db/libexec/fugc/threaded-query"
```

## How to run Lua

The `ftlc-demo-lua` package builds unmodified Lua 5.4.9 in ISO C mode and
compares it against plain FTLC. The build runs Lua's official test suite
(`-e"_port=true" all.lua`) on both binaries and checks that both finish with
`final OK !!!`.

```sh
lua=$(nix build .#ftlc-demo-lua --no-link --print-out-paths)
"$lua/bin/lua" -e 'print("hello from checked Lua", _VERSION)'
```

Lua's parser stores pointers to nested stack structures (`BlockCnt` and
`FuncState`) in outer parser frames, and its error handler keeps `lua_longjmp`
on the stack. Checked FTLC gives escaping locals revocable heap borrows that
are invalidated when their function returns or unwinds, so Lua needs no source
patches.

## How compression programs lend buffers to a stream

The `ftlc-demo-zstd` package builds zstd's `streaming_compression` and
`streaming_decompression` examples. Both builds use portable C instead
of inline assembly for address selection and disable CPU feature detection,
intrinsics and prefetching. The build compares the compressed bytes with
plain FTLC and decodes them with checked FTLC and the system zstd.

The `ftlc-demo-zlib` package builds unmodified zlib's `minigzip` example. For
writes below 8 KiB, zlib copies the input; at 8 KiB it borrows the caller's
buffer through a heap stream. Revocable borrows let `minigzip` keep its local
I/O buffers without source edits. The build compares gzip output with plain
FTLC and decodes it with both checked `minigzip` and GNU gzip.

The `ftlc-demo-bzip2` package builds unmodified `bzip2` and `bzip2recover` with
checks. The build compares compressed and decompressed bytes with the upstream
samples and runs the same samples through plain FTLC's build of `bzip2`.

```sh
bz=$(nix build .#ftlc-demo-bzip2 --no-link --print-out-paths)
"$bz/bin/bzip2" -1c < compiler/ftlc/checked/runtime.c | "$bz/bin/bzip2" -dc | cmp - compiler/ftlc/checked/runtime.c
```

The command passes stack buffers to `libbz2`, which borrows them in a heap
stream for the duration of the call. Checked FTLC gives those escaping buffers
revocable heap storage and invalidates them on return, so `bzip2`, `libbz2`,
and `bzip2recover` need no source edits.

The checked command cannot install its signal handlers. An interrupt can
therefore leave an incomplete output file. Use a pipe or keep the input
with `-k` when trying the file commands.

## Which parts of stdfil.h work?

Checked FTLC supplies its own [stdfil.h](include/stdfil.h) for both collectors.
For example, `zmkptr(p, address)` pairs the new address with the capability
of `p`. It cannot grant access to another allocation, even if the address
points into that allocation. `zhasvalidcap` tests whether the capability is
live. `zinbounds` also checks whether the address names a byte in the object.

The [test program](stdfil.c) shows how to tag pointers, check buffers and
keep pointers alive across collection. A `zptrtable` assigns an integer
handle to a pointer. A `zexact_ptrtable` uses the address itself. After a
free, the former returns null and the latter returns the address without a
capability. Both tables store checked pointers and scan entries on insertion.

This is a source compatibility subset. Assertions trap without Fil-C's
formatted diagnostics. FTLC copies pointer shadows in `zmemmove` but makes
no separate guarantee against dead copy elimination. Weak tables and
finalizers need collector support. Fil-C's native assembly calls and
closures use a calling convention FTLC does not implement.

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
For a single byte, one unsigned comparison, `offset < size`, handles both
ends of the allocation and also rejects a zero-sized object.
When the pass can trace the address back to an allocation through additions
and subtractions, it uses the known bounds directly. Otherwise it reads the
descriptor. The pass then lowers pointers to machine words.

To compare the input with the optimized result, use `--emit-ptr-ir` and
`--pizlo-stack --emit-ir` separately. The former stops after lowering at
`-O0` and after local promotion at higher levels. The latter runs the full
pipeline at the selected optimization level.

```sh
exp=compiler/ftlc/checked
cc=$(nix build .#ftlc-ptr --no-link --print-out-paths)/bin/ftlc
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

At `-O2` and `-O3`, FTLC can read the allocation bounds once before a loop
that makes no calls. It follows a cursor if each iteration only adds or
subtracts an offset. A loop that reloads the pointer can switch allocations,
and a call can free the object through another pointer.

For a four-byte load from a seven-byte object, the valid starting offsets
are 0 through 3. FTLC computes that count before the loop and compares the
unsigned offset with it at each load. A missing capability, a short object
or a store to read-only memory gives a count of zero. Passing a null pointer
to a loop that runs zero times still works.

## Where the Rocq design fits

| Operation | FTLC with `--emit-ptr-ir` | Nanofil in Fil-C mode |
| --- | --- | --- |
| Offset a pointer | `Add` or `Sub` takes `ptr, i64` and returns `ptr`. | `P, L` gives `P`. The result inherits the base pointer's capability. |
| Subtract two pointers | Two `PtrToInt` operations precede integer subtraction. | `Ptoi` extracts the address. `Itop` converts an integer back without granting a capability. |
| Join control flow | The existing pass builds `Phi` with type `ptr`. | Promotion gives pointer slots the class `P`. |
| Load a pointer | `Load.ptr` differs from `Load.i64` even when both read eight bytes. | A check produces an address proof `A`. The pointer load reads the address and capability together. |

Nanofil's [class rules](../../../nanofil/rocq/theories/core/Syntax.v) separate
pointers from checked addresses and checked call targets. Its
[promotion pass](../../../nanofil/rocq/backend/Promote.v) preserves the slot
class. Its [Pizlonator](../../../nanofil/rocq/backend/Pizlonate.v) then turns
pointer arithmetic and memory accesses into operations on addresses and
capabilities. The FTLC verifier checks pointer types before and after
promotion. FTLC emits the checks as branches in ordinary IR. It has no
separate IR types for checked addresses or call targets.

## How a pointer crosses a call

The caller passes the original arguments, a link to its collection roots
if the callee can collect, the callee's stack depth and one capability
per pointer argument in parameter order. A function that
returns a pointer returns the address as usual and writes its capability to
a slot supplied as the last argument. FTLC still uses its own register
allocator and stack argument handling. The pass disables register packing
for aggregates so a struct and its shadow stay together.

At `-O2` and `-O3`, FTLC can inline a helper that fills a caller's local
before it inserts checks. For example, `tsort` passes two local pointers
by address to `find_vertex`. After inlining, FTLC keeps both pointers and
their capabilities in SSA values throughout the search. If the helper
still has stack storage of its own, FTLC waits until after instrumentation
to inline it. Otherwise a pointer into the helper could stay usable after
the helper returns.

The [object example](objects.c) builds a list that ends in a self-referential
global. `walk` can return a pointer into the caller's array or into the global.
It cannot return a usable pointer into its own frame. A return, store or copy
clears the capability if the target belongs to a deeper frame than the
destination. This rule also rules out temporarily borrowing a local through
a global, even while the local is alive. The pass does not track the end of a
variable's scope within one frame.

## How an indirect call finds its target

When a program takes a function's address, FTLC gives it a pointer to a
read-only token. The token holds FTLC's function number. Its capability
permits no data access, so a cast to `char *` cannot expose the number.

The caller checks that the pointer has a code capability and still points
to the start of its token. Only then can it read the number. For an
unchanged argument, the caller does this once at function entry. A loop
that loads a new pointer each time checks each new value.

FTLC builds a dispatcher for each function pointer signature. Each switch
arm calls a function with that signature. An invalid pointer gives the
caller the number zero, which traps only if it reaches the dispatcher.
For example, sorting one element never calls the comparator. The direct
calls in the switch also tell the pass which callbacks might allocate
and which callers need to keep pointers alive.

The [callback example](callbacks.c) copies a function table to the heap
and calls through the copy. It also sorts records that hold pointers into
both the stack and the heap. `qsort` and `qsort_r` swap the records with
checked copies through a stack buffer, so each pointer keeps its capability.
An element smaller than a pointer cannot hold a complete shadow slot.
The sort swaps those elements one byte at a time and skips the buffer.
`bsearch` returns a pointer with the bounds of the original array.

At `-O2` and `-O3`, the pass can inline `bsearch` when the caller names
the comparator directly. For example, `wc` searches one table of Unicode
ranges and another of single characters. Each search has a known function
number, so FTLC can reduce the switch to the matching comparator or a
trap. The comparator still checks each read from the table.

The checks can make a small comparator too large for FTLC to inline. The
pass gives FTLC an inline hint for functions that read through an argument
without making calls or writing memory. Once FTLC inlines the comparator,
it can see which table the search uses. For a read-only table, FTLC can
replace the loads of its base and size with constants. It still checks the
offset of each probe against the actual table size, even if the caller
passes a larger count to `bsearch`.

An explicit cast can store functions with different signatures in a single
table of `void (*)(void)` pointers. The cast leaves the token unchanged.
The caller must cast back to the target's signature before calling it,
except that pointers may name different types. A program can cast a callback
that takes a `T *` and call it with a `void *`. Each pointer brings its own
capability, so the callback still cannot leave the object. An integer cannot
stand in for a pointer.
For a variadic function, the dispatcher forwards the argument array and its
capability. Calling a variadic function through a fixed prototype traps,
even if the fixed parameters match.

FTLC rejects conflicting C declarations across source files even when the
prototypes use the same machine registers. Checked mode does not support
weak function pointers or calls that pass arguments without a prototype.

## What a byte copy preserves

A pointer still occupies eight bytes in a C object. A shadow word holds the
capability for each eight-byte slot. A heap object starts without a shadow.
The first store or copy of a nonzero capability allocates one for the whole
object. A buffer that stores only bytes never needs one. A missing shadow
reads as zero, so copying from such a buffer clears the destination slots.
An integer store clears every word it touches, even if it writes the same
bytes back.

The small collector charges the first shadow allocation to its collection
budget. FUGC can collect during that allocation. The compiler roots the
destination and the value before calling the allocator, then the runtime
reloads both capabilities and checks the destination again.

Stack objects and globals smaller than a pointer need no shadow. A string
literal needs none either. A read-only table needs a shadow only if its
initializer contains pointers. Those pointers keep their capabilities
when the program copies them into writable storage.

The pass checks both ranges before FTLC expands a struct copy or `memcpy`.
Only complete slots aligned relative to both allocations carry capabilities.
`memmove` moves the shadow in the same direction as the data when ranges
overlap. `memset` clears the affected slots. A zero-length operation leaves
the shadow alone.

## Choosing a collector at link time

With `--pizlo-object`, FTLC emits a relocatable ELF64 object file (`ET_REL`)
instead of a standalone static executable. The object exports one entry point,
`__pz_program_main`, and resolves collector and thread hooks at link time.
Every allocation carries Fil-C's inline 16-byte header (`upper` at `lower - 16`,
`aux | flags` at `lower - 8`), and every function that can reach a safepoint
pushes a standard `filc_frame` onto `thread->top_frame`.

The `ftlc-ptr-link` helper links that single object file against either
collector runtime without recompiling the program:

```sh
ftlc_ptr=$(nix build .#ftlc-ptr --no-link --print-out-paths)
"$ftlc_ptr/bin/ftlc" -O3 --pizlo-object compiler/ftlc/checked/fugc.c -o fugc.o
"$ftlc_ptr/bin/ftlc-ptr-link" small fugc.o fugc-small
"$ftlc_ptr/bin/ftlc-ptr-link" fugc fugc.o fugc-real
./fugc-small
FUGC_VERIFY=1 FUGC_SCRIBBLE=1 ./fugc-real
```

The `small` runtime ([small_rt.c](small_rt.c)) links the synchronous
mark-and-sweep collector against the host C library. The `fugc` runtime
([fugc_rt.c](fugc_rt.c)) links the same object against staging Fil-C's
`libpizlo.so`, `libyoloc.so`, and `libyolom.so`. Every package build
(`sbase`, `bzip2`, `zlib`, `zstd`, `sqlite`, and `lua`) validates all four
outputs: plain FTLC in `libexec/native`, standalone `--pizlo-stack` in `bin`,
and one `--pizlo-object` build linked into both `libexec/small` and
`libexec/fugc`.

## Running pthreads on FUGC

Compile a program that creates threads with `--pizlo-object` and link it
with `fugc`. The small collector only supports one thread. The
[thread test](threads.c) passes heap pointers between workers, collects
while holding a mutex and returns interior pointers through `pthread_join`.

```sh
"$ftlc_ptr/bin/ftlc" -O3 --pizlo-object compiler/ftlc/checked/threads.c -o threads.o
"$ftlc_ptr/bin/ftlc-ptr-link" fugc threads.o threads
FUGC_VERIFY=1 FUGC_SCRIBBLE=1 ./threads
```

Fil-C starts each worker on a native pthread and registers its stack with
FUGC. A global table keeps the argument, callback and result alive until
the caller joins the worker. Each worker has its own root frames and `errno`.

FUGC stores an atomic pointer in a 16-byte box that holds its address and
capability together. The low bit of a heap or global shadow entry tells
the runtime that the entry points to a box. An atomic load reads both words
from the box. A copy or `realloc` takes the capability without sharing the
mutable box. Native stack shadows, frame roots and the small collector
always use plain capabilities.

Workers run checked code in parallel, including pointer loads and stores,
allocation, `free` and contended mutexes. The rules that keep this safe
come from Fil-C.

An ordinary pointer store writes the address and the capability as two
separate words, as [Fil-C's does](https://fil-c.org/invisicaps). A racing
load can therefore pair one pointer's address with another pointer's
capability. That capability still names a real object with its real bounds,
so the access either stays inside that object or traps. An atomic pointer
keeps both words together in its box.

`free` sets the object's upper bound to its lower bound and marks it freed.
A worker that has already passed its bounds check can still finish the
access, because FUGC cannot reclaim the object until every worker reaches a
poll or a runtime call. The compiler never places either one between the
last check and the access. If a runtime call may let FUGC run, the runtime
reloads the capability and checks it again. When two workers free the same
object, `filc_free` uses compare-and-swap to pick one and stops the program
for the other.

A bounds check only helps if the access uses the value that was checked.
FTLC's x64 backend normally saves a spill slot by loading a value from
memory a second time. Another worker could change the value in between, so
threaded programs only reload private stack storage. The
[reload test](reread.c) traps if the backend reads the shared value twice.

Two rules are stricter than Fil-C's. A local whose address escapes is
[revoked](stack.c) when its function returns. Only that function may free
it, and the runtime finds its record in a table of 256 locked lists. A
threaded program also traps if it stores the address of an unescaped local
in shared storage, because only the owning worker can tell which stack
frame it belongs to.

Calls into FTLC's own C library run in parallel too. Each stream has a
lock, and a call such as `fgets`, `fread` or `getline` holds it from start
to finish. The wrappers for `strerror`, `getenv`, directories, locales and
time zones share a second lock, and `rand` and `srand` share a third. The
library reads some strings more than once, so another worker could remove a
terminator after the check. Each wrapper therefore passes the library a
private copy of every path, number and argument vector.

A worker leaves FUGC before a system call that can wait, such as `read`,
`openat`, `nanosleep` or a futex wait, and joins it again afterwards. FUGC
can finish a collection in the meantime. The compiler treats a library call
that can wait as a safepoint and roots its arguments. FUGC keeps a rooted
object in place even if another worker frees it, so the kernel never writes
into reused memory. The wrapper checks the bounds again before it changes
the object's shadow, and traps if the object was freed.

FTLC's own allocator keeps lists for each thread and does not know about
threads that Fil-C starts. In a threaded program, the library allocates
its private memory with the host's `malloc` instead.

The [race test](races.c) publishes pointers while FUGC collects, exits
while workers allocate, and races `free`, `realloc` and a returning
function against readers. The [wait test](waits.c) collects while workers
sleep, read a pipe, read `stdin` and wait for a condition. It also shares
streams between workers, frees a buffer during a `read` and changes a path
while `fopen` reads it.

Set `FTLC_SERIAL=1` to run one checked worker at a time. A worker gives up
its turn when it waits and after 16,384 loop polls. Use this mode to find
out whether a failure depends on parallel execution.

The [parallel benchmark](parallel.c) divides four jobs among one, two or
four workers. Recompile older threaded objects before linking them with
this runtime because the loop poll has changed.

```sh
"$ftlc_ptr/bin/ftlc" -O3 --pizlo-object compiler/ftlc/checked/parallel.c -o parallel.o
"$ftlc_ptr/bin/ftlc-ptr-link" fugc parallel.o parallel
for n in 1 2 4; do time ./parallel "$n"; done
```

The runtime supports up to 255 unjoined workers with default attributes,
ordinary and recursive mutexes, condition variables with timed waits,
thread-specific keys whose destructors run when a worker returns,
atomic loads and stores of integers and pointers, and integer fetch-add and
fetch-subtract. Use heap or global
storage for shared arguments. The compiler rejects threaded `fork`,
`pause`, `setjmp` and `longjmp` calls.

## How collection works

Checked allocations use Fil-C's inline 16-byte header directly below the
payload (`lower - 16` holds `upper`, and `lower - 8` holds the shadow pointer
and Fil-C flag bits without stealing any flag bits from `libpizlo`). Both
`malloc` and `calloc` return zeroed bytes. `free` checks the original
allocation address, sets `upper = lower`, and sets `PZ_FLAG_FREE`, delaying
payload reclamation until collection proves no pointer still refers to the
object.

When a collection rewrites a freed root slot or shadow slot to point at the
shared dead singleton, registers holding the old capability become stale. The
pass keeps every rooted capability in a writable `filc_frame` slot and reloads
it after every safepoint instead of reusing a stale register value. Loop
headers in functions that can collect also emit a pollcheck against
`thread->state` so concurrent FUGC handshakes do not stall in tight loops.

The pass starts at allocation, store-barrier, and collection calls and follows
the call graph backwards. A function that cannot reach the collector needs no
root frame, even when its caller allocates memory. In single-threaded builds, non-collecting loops still
hoist bounds checks before the loop header when the cursor advances only by
additions or subtractions.

In standalone `--pizlo-stack` mode, the built-in collector in
[runtime.c](runtime.c) pauses the only thread, traces globals and
`filc_frame` roots, and sweeps unmarked allocations without moving live
objects. Normal mode collects when an allocation exceeds the remaining budget.
`--pizlo-stress` collects before every valid allocation. The
[heap example](heap.c) exercises the small collector's reclamation counts and
immediate address reuse, while [fugc.c](fugc.c) verifies bounds traps,
use-after-free, stack escape, and safepoint capability reloading on both
collectors with `FUGC_VERIFY=1 FUGC_SCRIBBLE=1`.

```sh
"$cc" -O3 --pizlo-stress "$exp/heap.c" -o heap
./heap
(ulimit -c 0; ./heap a b c d e f g h i)
```

## How arguments and strings enter the program

The Linux entry point passes the native `argc` and `argv` to `main`.
Before the first user instruction, the runtime gives the vector and each
string separate writable bounds, including their terminators. It keeps
the original descriptors in a private array. The collector still scans
each string if the program replaces its slot in the vector.

FTLC instruments scalar string routines just like application code. A
search such as `strstr` returns an interior pointer with the original
bounds. `strdup` can trigger collection while its source is still live.
Use `strtok_r` with a local cursor for stack buffers. The global cursor
in `strtok` cannot retain permission to access the stack.

Before FTLC's native routines parse an integer, float or double, the runtime
copies the characters that can belong to the number. It traps if they run to
the end of the allocation. A call such as `strtod("1.25kg", &end)` gives the
parser the private copy and a private slot for the end of the number. The
pass then checks the store to `end` and gives the suffix `kg` the original
string's capability. The caller can read `end[-1]` and the
collector can trace the string through `end`. The caller and parser share
the same four-byte `errno` cell within each thread.

`strerror` gives the caller read-only access through the terminating zero.
FTLC keeps a separate string for each known error. It reuses one buffer
for unknown errors, so a later call can change the message in that buffer.

The [libc example](libc.c) grows an array of pointers with `realloc`.
The new object inherits only complete shadow slots. If allocation fails,
the old object stays live. A successful `read` clears the slots the kernel
actually wrote, even for a short read. The pass checks the entire requested
range before `read`, `write` or `memcmp` can touch the buffer.

```sh
"$cc" -O3 --pizlo-stress "$exp/libc.c" -o example
printf x | ./example
```

## How libc calls the operating system

The pass redirects calls such as `stat` to native wrappers in the
[runtime](runtime.c). Each wrapper receives the ordinary arguments, then
a descriptor for each pointer. A wrapper that returns a pointer also gets
a slot for its descriptor. In a program with one thread, only `fork`
and the wrappers that store a time zone can run the collector. In a threaded
program, FUGC can also run while a wrapper waits.

The wrapper checks each path through its terminating zero. `getcwd` and
`realpath` require caller-supplied buffers and return the caller's bounds.
`readlink` writes no terminator and clears only the shadow slots touched by
the returned bytes. `getenv` gives each value read-only bounds from the
first byte after `=` through the terminating zero. Checked code cannot
change the environment.

The [directory example](directories.c) opens a file relative to a directory
and checks that `pread` and `pwrite` leave the file offset alone. A `DIR *`
identifies an open stream but grants no access to its bytes. Each stream
has one read-only `readdir` record. `closedir` revokes both pointers before
libc can reuse the storage. The collector keeps the invalid descriptors
until the last aliases disappear.

When `xargs` runs a command, the `execvp` wrapper checks the argument
vector through its null sentinel and each string through its terminator.
`execve` and `execvpe` check the environment vector the same way. A
successful call replaces the process, so the new program runs with
whatever checks its own compiler supplied.

The [calendar example](calendar.c) parses and formats dates across a leap
day. The strings inside `struct tm` and `struct lconv` have their own
read-only bounds. Before `strftime` reads the time zone, the wrapper
checks the pointer stored in the caller's `struct tm`. The sbase build
compares `cal` with plain FTLC and checks the timestamps `touch` sets
on new and existing files.

The [process example](posix.c) forks a child that writes an environment
value to a pipe. The parent reads it through `fdopen` and checks the exit
status with `waitpid`. A process can ignore a signal or restore its default
action. It can install checked handlers for `SIGHUP`, `SIGINT`, `SIGQUIT`,
`SIGUSR1`, `SIGUSR2`, `SIGPIPE`, `SIGALRM`, `SIGTERM`, `SIGCHLD`, `SIGTSTP`,
`SIGXCPU` and `SIGXFSZ`. For other user handlers, `signal` returns `SIG_ERR`
and sets `errno` to `ENOTSUP` without changing the previous action.

A signal can interrupt a shadow store or a collection, so the native
handler only sets a pending flag. The checked versions of `raise`, `kill`,
`signal`, `sigaction`, `poll`, `sleep` and `pause` run pending callbacks as
ordinary checked calls. Each callback blocks its own signal and the signals
in its action mask. Repeated notifications can coalesce, and a loop that
never calls these functions can postpone a callback indefinitely.

Samurai uses `posix_spawn` to run build commands. The runtime copies the
argument and environment strings, file actions and paths before the child
starts. The child shares the parent's memory until it calls `exec`, so the
runtime rejects this operation once the program starts worker threads.
It also rejects non-null spawn attributes.

## How a program maps memory

`mmap` supports private anonymous mappings that a program can read and write.
OpenSSL uses one for its secure heap, which keeps private keys out of swap
and core dumps. The heap stores its free lists in the mapping, so the runtime
places a header before the pages and a pointer shadow after them. Both
collectors scan the shadow like that of a global.

A program can lock its pages with `mlock`, exclude them from core dumps with
`madvise` and turn some of them into guard pages with `mprotect`. An access
to a guard page raises `SIGSEGV`. The header and shadow lie outside the range
that the program can protect, so guards at both ends leave them readable.

`munmap` takes the whole mapping. It revokes the capability and discards the
contents. A later access through any copy of the pointer traps, and the
runtime never uses the addresses again. This costs address space for each
unmapped region but no memory beyond its header page. Another worker that has
already passed its bounds check hits an inaccessible page instead of new data.

Other requests fail with `ENOTSUP`. They include file mappings, `MAP_FIXED`,
executable pages and restoring access to a guard page.

## What a stream can change

FTLC represents a stream as a file descriptor plus one. The pass checks
that this number fits FTLC's stream table. A program cannot dereference
the handle, but it can name other open file descriptors. The pass does
not sandbox the filesystem. The environment must deny access to files
that let a program write directly to process memory.

`fread` checks how many whole elements fit before multiplying the count by
the element size. It reads bytes so it knows exactly which shadow words
to clear. The [stream example](streams.c) reads one byte back into a pair
of pointers. The read returns zero complete elements. The first pointer
loses its capability even though its bits stay the same. The second still
works.

For `fstat`, the runtime checks that the destination can hold the entire
structure. It asks the kernel to fill a private copy. On success it copies
the result and clears the shadow slots it overwrote. On failure the caller
keeps both the original bytes and their capabilities.

FTLC lowers simple format strings to a sequence of output calls. For
`fprintf`, `sprintf` and `snprintf`, the pass captures the output in a
private string. It checks that the bytes to copy and the terminating zero
fit before it writes to the destination.

When the format comes from a variable, a checked C routine reads the
format and FTLC's array of variadic arguments. Each `%s` reads a pointer
and its capability from the same slot. A precision such as `%.3s` limits
the search for a terminator to three bytes. The [variadic example](varargs.c)
forces collection between `va_start` and `vsnprintf`. The string survives
because the caller's argument array still holds its capability.

The formatter handles narrow strings, characters, pointers, integers and
doubles. It aborts on unsupported conversions such as `%n`, wide strings
and positional arguments. A missing argument traps when the read crosses
the end of the array. The array carries no tags to distinguish an integer
from a double.

`scanf`, `fscanf` and `sscanf` share a checked scanner for `%d`, `%u`,
`%ld`, `%lu`, `%s` and `%c`. The scanner accepts field widths and `*` to
skip an assignment. It checks each store, including the zero that follows
a string. A number can end on a byte that belongs to the next field.
The scanner puts that byte back before returning the stream to its caller.

## How `setjmp` and `longjmp` work

Checked FTLC keeps saved register state outside C memory in per-site jump
buffers rooted in the caller's frame (`frame->lowers[aux_end + site]`). Each
static `setjmp` call owns one GC-managed jump buffer in its frame instance.
Re-executing that `setjmp` site in a loop overwrites the same buffer in place
and keeps its serial number, so older `jmp_buf` handles from earlier iterations
resume the latest iteration instead of jumping back in time. A `jmp_buf` in C
memory holds the serial number, zero padding, and a read-only zero-byte sentinel
capability in its first shadow slot.

Before `setjmp` saves native registers, the runtime snapshots the caller's live
root capabilities (`frame->lowers[0 .. aux_begin)`). Heap and global lowers live
in the jump buffer's GC-scanned shadow array so both the small collector and
FUGC update or keep freed objects marked across the jump, while non-borrowed
stack lowers stay in the jump buffer's payload so concurrent FUGC never inspects
popped stack headers. On `longjmp`, the runtime checks alignment, allocation
bounds, the shadow sentinel, the serial number, and the zero padding, finds the
active frame carrying that serial on `thread->top_frame`, unwinds every inner
borrow scope and dynamic `alloca` allocation, restores `thread->top_frame` and
`frame->lowers[0 .. aux_begin)`, and traps if the buffer is stale, forged,
corrupted, uninitialized, or unwound.
Copying a live `jmp_buf` with `memcpy` preserves the sentinel and succeeds while
its frame stays on the stack; copying only integer words or jumping after return
traps.

Dynamic stack allocations from `alloca` and `__builtin_alloca_with_align` back
onto revocable collector-managed objects linked on a per-thread list. Each
allocation narrows its header to the exact requested byte size, rejects `free`
and `realloc`, accepts stack-pointer stores only from the same or an enclosing
frame, and revokes on function return or `longjmp` unwind. Over-aligned
variable-length arrays lower through `__pz_aligned` and free on block exit.

FTLC's lowering pins locals modified after `setjmp` with barriers, so checked
FTLC runs pre-instrumentation local promotion and single-use helper inlining on
functions that call `setjmp` while never inlining a `setjmp` callee into its
caller. Programs such as Lua embed a `jmp_buf` in a local struct and link that
struct from heap state while the call is active; escape analysis gives those
escaping locals revocable heap borrows that are invalidated when the frame
returns or unwinds. The [jump example](jumps.c) tests valid jumps, loop
overwrite semantics, pointer-capability snapshotting, live `memcpy` copies,
collection across jumps, volatile accesses, dynamic `alloca`, over-aligned VLAs,
and 34 invalid-buffer and revocation traps across `-O0` through `-O3` on both
collectors.

The allocator, collector, numeric parsers and native I/O routines are trusted. The pass
rejects other runtime calls, native callbacks, `sigsetjmp`, raw system calls
and thread-local addresses other than `errno`. It checks allocation bounds rather
than field bounds and traps on unaligned pointer slots. Volatile accesses
do not synchronize threads.

# Two Fil-C backends for FTLC

`ftlc-filc` compiles C at `-O0` for the staging Fil-C 0.687 ABI on x86-64
Linux. FTLC emits the checks and assembly itself. The reference build,
`ftlc-nanofil`, sends the same frontend's output to the compiler extracted
from Rocq. Neither build runs Prolog.

## Which compiler runs under Fil-C?

`nix build .#ftlc` builds upstream FTLC without any Fil-C patches.
`nix build .#legacyPackages.x86_64-linux.pkgsFilc.ftlc` runs the compiler
itself under Fil-C. Both produce ordinary native programs.

`nix build .#ftlc-filc` uses upstream FTLC to build a separate compiler
that produces Fil-C programs. The [patch](frontend.patch) changes the
headers FTLC embeds, including the size of `jmp_buf` and the type of
`pthread_t`. Keeping this compiler separate protects native builds from
these changes and leaves the cost of tracking pointer types out of `ftlc`.

## Run a C program with Fil-C libc

Run these commands from the repository root. The direct build does not need
Nanofil. FTLC emits x86-64 assembly and the staging tools assemble and link it.

```sh
exp=experiments/ftlc-nanofil
direct=$(nix build --no-link --print-out-paths .#ftlc-filc)/bin/ftlc-filc
"$direct" "$exp/demo.c" -o demo
./demo
(ulimit -c 0; ./demo bad)
```

The [heap demo](demo.c) calls `malloc`, `free` and `puts` in Fil-C libc.
It prints `Read the last element.` The extra argument makes it read one
element past the allocation and trap in `main`.

FTLC normally rewrites a call like `printf("%s %d\n", name, count)` into
calls to its own output routines. The patch keeps the arguments separate.
The direct emitter looks up the Fil-C function object, checks that it is
callable and invokes its generic entry. It passes the address of `name` and
its capability in separate buffers. The shadow word for `count` is zero.

## Share pointers with Fil-C Clang

```sh
filcc=$(nix build --no-link --print-out-paths .#filcc-staging)/bin/clang
"$direct" -c "$exp/functions.c" -o functions.o
"$filcc" -O2 "$exp/caller.c" functions.o -o mixed
FUGC_SCRIBBLE=1 FUGC_VERIFY=1 ./mixed
(ulimit -c 0; ./mixed past)
```

The first run exits successfully. The [caller](caller.c) invokes an FTLC
function through a function pointer. That [function](functions.c) calls
back into Clang code to allocate an integer, keeps the pointer across two
forced collections and returns it. The caller checks the updated value.

The second run asks FTLC to return a pointer one element past an array.
Fil-C stops the caller when it reads through the pointer. The `read`,
`write` and `freed` arguments instead exercise checks in FTLC code.

The direct build also [tests](test.sh) globals in both directions. The
[FTLC object](globals.c) defines `cursor` as a pointer into a private
array. A [Clang caller](globals-caller.c) moves it to the next element.
FTLC reads through that pointer to update `bias`, which Clang defines.
The test also keeps a heap allocation alive through a global after the
allocating function returns.

```sh
"$direct" -c "$exp/globals.c" -o globals.o
"$filcc" -O2 "$exp/globals-caller.c" globals.o -o globals
FUGC_SCRIBBLE=1 FUGC_VERIFY=1 ./globals
(ulimit -c 0; ./globals string)
```

The first run prints `bias: 113` and `second: 111`. The second tries to
write to a string literal. Fil-C reports a read-only object in `probe`.

## Call through a function pointer

FTLC normally assigns each function a small integer and generates a dispatcher
that maps those integers back to functions. A separately compiled Clang
object knows nothing about that table. The direct build keeps the function
symbol instead. When the program takes the function's address, its getter
returns a Fil-C function object. Before an indirect call, FTLC checks the
object's kind and compares the address with the one in the object header.

```sh
"$direct" -c "$exp/callbacks.c" -o callbacks.o
"$filcc" -O2 "$exp/callbacks-caller.c" callbacks.o -o callbacks
FUGC_SCRIBBLE=1 FUGC_VERIFY=1 ./callbacks
(ulimit -c 0; ./callbacks offset)
```

The [table](callbacks.c) contains a private FTLC function and a function
from the [Clang caller](callbacks-caller.c). Both take a `float`, a `double`
and an `int *`. The caller passes each back to FTLC and checks the result.
The program prints `result: 3.50` through a pointer to `printf`. The second
run moves a valid function address one byte forward. Fil-C stops the call
in `apply`. Try `null` or `data` to pass a null pointer or an integer's address.

The [install check](test.sh) also compares the output of FTLC's upstream C
programs with the output from Fil-C Clang. In `stdlib.c`, libc calls FTLC
functions through `qsort`, `bsearch` and `atexit`. In `threads.c`, libc
starts each worker at an FTLC function. The frontend treats `pthread_t` as
a pointer so that `pthread_join` receives the capability that `pthread_create`
stored alongside the thread handle.

## Check a nonlocal return and a vector access

`text.c` installs a signal handler, converts a wide string and calls
`longjmp`. Fil-C restores the saved pointer capabilities when `setjmp`
returns again. FTLC saves the corresponding addresses in a separate object
for each `setjmp` site. On the second return it restores those addresses
before the next call or garbage collection. The tests also jump between
two sites and check that Fil-C rejects a jump into a function that returned.

`simd.c` sums bytes in groups of 32. FTLC checks the entire access before
loading either half with SSE2. The test moves the pointer one byte into a
32-byte array. Both a load and a store must trap even though the first half
still fits. Only the intrinsics used by this program have direct translations.

## Pass a long double through a variadic callback

The [Clang caller](varargs-caller.c) passes `1 + 0x1p-63L` to an
[FTLC function](varargs.c). That function calls a variadic callback in
either compiler. The callback subtracts one and multiplies by three. If
either compiler rounds the argument to `double`, the result is zero instead
of `0x3p-63L`.

```sh
"$direct" -c "$exp/varargs.c" -o varargs.o
"$filcc" -O2 "$exp/varargs-caller.c" varargs.o -o varargs
FUGC_SCRIBBLE=1 FUGC_VERIFY=1 ./varargs
(ulimit -c 0; ./varargs exhausted)
(ulimit -c 0; ./varargs pointer)
```

The first run exits successfully. The second reads past the argument
buffer. The third reads an integer as a pointer. Fil-C stores no type tags
for these arguments, so the third run traps only when `bad_list` tries to
dereference the pointer without a capability.

FTLC uses Fil-C's generic entry for variadic functions and functions that
pass or return `long double`. Each x87 value occupies a 16-byte slot on a
16-byte boundary. FTLC gives each parameter its own writable copy and uses
x87 instructions for arithmetic. It calls Fil-C's math library for functions
such as `sinl` and `powl`.

Every generic call can overwrite the thread's argument buffer. A variadic
function saves the arguments on the heap before its first call, even if
`va_start` comes later. The first word of the 24-byte `va_list` holds a
pointer into that copy. `va_copy` gives the second list its own cursor.
The test passes one list to Clang and reads the other in FTLC.

## Where the two compilers diverge

FTLC normally lowers pointers and `long` to the same 64-bit integer type.
[The patch](frontend.patch) keeps the C function signatures and marks pointer
loads and stores. Both emitters use [these types](filc.h) before FTLC runs
its optimizer or discards the syntax tree.

The [direct emitter](direct.cpp) gives each temporary a value slot and a
separate slot that the garbage collector scans for capabilities. Pointer
arithmetic changes the address and keeps the capability. The emitter checks
each access, handles pointer shadow memory and write barriers, and inserts
polls so that the collector can interrupt loops. Each global has a getter
that registers the object on first use. For a pointer initializer such as
`values + 2`, the runtime adds the offset to the address and keeps the
capability for the entire array.

The [reference exporter](nanofil.cpp) writes Nanofil IR. A small [OCaml
driver](backend.ml) calls the extracted [C compilation entry point](../../nanofil/rocq/backend/Compile.v)
so that even a function with no pointers uses the Fil-C calling convention.
Rocq's compiler adds checks, validates the checked IR and emits assembly.

```sh
cc=$(nix build --no-link --print-out-paths -f "$exp")/bin/ftlc-nanofil
"$cc" --emit-ir "$exp/functions.c" -o input.ir
"$cc" --checked-ir "$exp/functions.c" -o checked.ir
"$cc" -S "$exp/functions.c" -o rocq.s
"$direct" -S "$exp/functions.c" -o direct.s
```

## Limits of the experiment

The direct emitter accepts up to 16 parameters in a fast entry. Generic
calls must fit in Fil-C's 256-byte inline buffer, including alignment gaps.
`va_arg` handles 32-bit and 64-bit integers, pointers, `double` and
`long double`. The emitter supports structure copies and the packed result
of `div`, but lacks a general calling convention for structures.
FTLC still uses its own C headers. Check the layout of library types before
adding a function to the libc or libm lists in `direct.cpp`.

The Rocq path handles the heap demo but rejects global addresses, floating
point, variadic functions and indirect calls. Neither path supports C++,
atomics, user-defined thread-local data or general pointer casts. Neither
falls back to native code.

The direct emitter has no independent validator. The Rocq proofs do not
cover it or FTLC's translation of C. Use both builds for experiments only.

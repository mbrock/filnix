# Using nanofil from a JIT

[Cameron's SJIT](https://gitlab.com/fjc/ruby/-/blob/edf8932d0ebedd9283bdbfab5d0a4cf0848683cb/doc/jit/sjit.md)
can compile Ruby methods in process with [libnanofil](../anf/lib/README.md).
Its [emitter](https://gitlab.com/fjc/ruby/-/blob/edf8932d0ebedd9283bdbfab5d0a4cf0848683cb/lib/rubyvm/sjit/direct/nanofil_emitter.rb#L46-128)
groups up to 24 methods in one module. It handles fixnum expressions,
branches and some read-only `String#getbyte` loops. Other methods can
still go through the C compiler.

On x86-64 Linux, point a matching Fil-C build of SJIT at the library:

```sh
lib=$(nix build --no-link --print-out-paths .#libnanofil)
export RUBY_SJIT_LIBNANOFIL="$lib/lib/libnanofil.so"
export RUBY_SJIT_BACKEND=nanofil
```

The [runtime](https://gitlab.com/fjc/ruby/-/blob/edf8932d0ebedd9283bdbfab5d0a4cf0848683cb/sjit/runtime.inc#L1257-1399)
looks up `nanofil_compile_ir` and calls it with command 7,
`NANOFIL_SHARED_COMBINED`. SJIT's [cache](https://gitlab.com/fjc/ruby/-/blob/edf8932d0ebedd9283bdbfab5d0a4cf0848683cb/lib/rubyvm/sjit/cache.rb#L185-221)
stores and loads the ELF bytes. Fil-C keeps each image mapped until exit.
SJIT defaults to a budget of 64 compiled units and 8 MiB of output.

## Testing a unit without building Ruby

Set `RUBY_SRC` to a checkout of `fjc/ruby` at the revision linked above.
Use a host CRuby with development headers. The [test](../tests/sjit/check.rb)
uses CRuby's instruction sequences and SJIT's own control-flow builder and
emitter. Omit the last argument to print the IR instead.

```sh
export FILCC="$(nix build --no-link --print-out-paths .#filcc-staging)/bin/clang"
ruby nanofil/tests/sjit/check.rb "$RUBY_SRC" "$lib"
```

The [Fil-C host](../tests/sjit/host.c) loads the unit and calls its exported
`Init_sjit_…` function. The initializer hands back the method descriptors
and pointers to four local functions. The host checks `x + 1`, `x.odd?`
and `x - y`, including exits on overflow. Ruby compares the fourth
function with a byte sum across the eight-byte unroll boundary and across
8,192-byte chunks. The host stands in for the VM, so the test does not
exercise Ruby's cache, guards or polling.

Subtraction exposed a gap in the backend. SJIT loads the second argument
before the first. Once the backend has checked the second argument's
address, the first needs only a [lower-bound check](half.md) and a test
for a freed object. The backend now emits both tests. A module that also
needs a [renewal](m7.md) can still return `NANOFIL_OUTSIDE`.

## The VM keeps the original operands until the operation succeeds

In [Fil-C Ruby](https://gitlab.com/fjc/ruby/-/blob/edf8932d0ebedd9283bdbfab5d0a4cf0848683cb/doc/filc.md#L40-62),
a heap `VALUE` carries a [capability](concepts/capability.md) that an
integer round trip would lose. Check that both operands are immediate
fixnums and that the built-in operator still applies. Only then pass
their tagged bits as 64-bit integers.

SJIT writes its own IR. For clients emitting IR from C,
[test_fixnum.c](../anf/lib/test_fixnum.c) uses
[nanofil_fixnum_block](../anf/lib/nanofil_fixnum.h) for addition,
subtraction, multiplication, floor division and modulo. As in Ruby,
`-7 / 3` gives `-3` and `-7 % 3` gives `2`. On overflow or a zero
divisor the example returns 0 without writing, so the VM can retry with
both inputs intact. Dividing the smallest fixnum by `-1` needs a larger
integer, but its remainder still fits and the fast path returns zero.

## The same compiler accepts text and binary IR

Call `nanofil_compile_ir` for text or `nanofil_compile_nfb` for [NFB](nfb.md)
bytes. Choose `NANOFIL_SHARED_COMBINED` to run `CMCombined`, then pass the
successful output to `nanofil_load`, look up the function with `dlsym` and
free the image buffer. On failure, free the diagnostic and keep interpreting.
Load only trusted images. The loader does not verify arbitrary machine code.

To inspect the difference, compare `NANOFIL_COMPILE_ALLOCATED` with
`NANOFIL_COMPILE_COMBINED` on [twice.ir](../anf/lib/twice.ir). The second
load reuses the first load's bounds check in combined mode. Both input
formats go through the IR validator.

The [SFI library](../anf/lower/README.md) serves a different use case.
An OCaml client can build a module over 32-bit arena words and call
`Nanofil_sfi.compile` to get ELF bytes and a verifier report. The
[isolation proof](sfi.md) assumes the SFI loader and runtime. This ABI
cannot carry arbitrary Ruby object pointers.

## Measuring the cost of one new function

```sh
python3 nanofil/bench/jit.py "$RUBY_SJIT_LIBNANOFIL" --mode both
```

The [benchmark](../bench/jit.c) generates text for `3*x + k` and for
`x < k ? x + k : x - k`. It changes `k` on every call so the loader cannot
reuse an earlier image. It times formatting, compilation to ELF and loading
with symbol lookup separately, then checks five results outside the timer.

The [ELF writer](../anf/backend/Drive.v) now reuses a page of zeros for
padding instead of building a list of individual bytes. On these two
functions, warm median compile time fell by 19–21%. Neither function
dereferences a pointer, so neither benefits from reusing a bounds check.

I alternated the old and new libraries on CPU 6 of a Ryzen 9 7950X3D.
Each library ran in 40 fresh processes per row. Each process made one
call to initialize the arena and ten warm calls. The table gives median
and p95 times from text to ELF in milliseconds. Loading and looking up
the symbol took another 67–68 µs at the warm median.

| Function | Checks | Old warm | New first call | New warm |
| --- | --- | ---: | ---: | ---: |
| Multiply and add | Allocated | 2.18 / 2.28 | 3.41 / 3.57 | 1.73 / 1.78 |
| Multiply and add | Combined | 2.24 / 2.34 | 3.51 / 5.59 | 1.79 / 1.87 |
| Branch | Allocated | 2.32 / 2.43 | 3.80 / 5.73 | 1.87 / 1.97 |
| Branch | Combined | 2.38 / 2.48 | 5.17 / 5.87 | 1.93 / 1.99 |

## Batching helps small methods more than byte loops

SJIT emits an initializer and method descriptors alongside the code.
Compiling four increments together cut the cost per method from 7.8 to
4.8 ms. Going from four to 24 saved only another 0.4 ms per increment.
The byte loop cost about 20 ms per method at every batch size.
The table gives warm median compile times in milliseconds for the whole unit.

| Method | 1 method | 4 methods | 8 methods | 24 methods |
| --- | ---: | ---: | ---: | ---: |
| `x + 1` | 7.8 | 19.1 | 35.9 | 105.2 |
| `x - y` | 8.7 | 21.6 | 42.4 | 126.0 |
| `String#getbyte` sum | 20.6 | 79.0 | 159.6 | 494.7 |

I passed repeated copies of one method to SJIT's `try_generate_unit`
and timed command 7 on the resulting text on the same CPU. I measured
11 calls after one warmup. The four different methods in the integration
test took 34.4 ms together. These timings exclude Ruby's IR generation,
loading and execution. They do not measure how much time the compiled
methods save in the VM.

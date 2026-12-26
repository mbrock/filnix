# Using nanofil from a JIT

For a first experiment with [Cameron's SJIT](https://gitlab.com/fjc/ruby/-/blob/f8589ff8b24cc11f74430255cbe699c1b6ed5f5f/doc/jit/sjit.md),
compile a leaf function that adds two Ruby integers. Keep the type guards
and the fallback in SJIT. The example here runs in a Fil-C process outside
Ruby. It tests the handoff a Ruby adapter would need.

SJIT's [direct emitter](https://gitlab.com/fjc/ruby/-/blob/f8589ff8b24cc11f74430255cbe699c1b6ed5f5f/lib/rubyvm/sjit/direct/emitter.rb#L19-32)
groups up to 24 methods in a Fil-C unit. Its [cache](https://gitlab.com/fjc/ruby/-/blob/f8589ff8b24cc11f74430255cbe699c1b6ed5f5f/lib/rubyvm/sjit/cache.rb#L1088-1108)
writes `unit.c` and invokes a compiler. [libnanofil](../anf/lib/README.md)
can produce a shared object in process if the emitter supplies nanofil IR
instead of C. Keep the batch small enough to compile promptly, but bound
the number of distinct images: Fil-C keeps each one mapped until exit.

## The VM keeps the original operands until the operation succeeds

In [Fil-C Ruby](https://gitlab.com/fjc/ruby/-/blob/f8589ff8b24cc11f74430255cbe699c1b6ed5f5f/doc/filc.md#L40-62),
a heap `VALUE` carries a [[capability]] that an integer round trip would
lose. Check that both operands are immediate fixnums and that the built-in
operator still applies. Only then pass their tagged bits as 64-bit integers.

[test_fixnum.c](../anf/lib/test_fixnum.c) builds three functions with
[nanofil_fixnum_block](../anf/lib/nanofil_fixnum.h). Each adds, subtracts
or multiplies and branches to one of two blocks. On success the example
writes the tagged result and returns 1. On overflow it returns 0 without
writing. For instance, multiplying 2³¹ by 2³¹ fits a signed machine word
but exceeds the fixnum range. SJIT can [resume at the same instruction or
call its slow path](https://gitlab.com/fjc/ruby/-/blob/f8589ff8b24cc11f74430255cbe699c1b6ed5f5f/lib/rubyvm/sjit/direct/emitter.rb#L662-683)
with both inputs intact. Leave object writes, GC barriers and polls in Ruby.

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
nix build -o /tmp/filcc .#filcc-staging
nix build -o /tmp/nanofil-lib .#checks.x86_64-linux.nanofil-anf-lib
python3 nanofil/bench/jit.py /tmp/nanofil-lib/libnanofil.so --mode both
```

The [benchmark](../bench/jit.c) generates text for `3*x + k` and for
`x < k ? x + k : x - k`. It changes `k` on every call so the loader cannot
reuse an earlier image. It times formatting, compilation to ELF and loading
with symbol lookup separately, then checks five results outside the timer.

On a Ryzen 9 7950X3D with the benchmark pinned to CPU 14 and its sibling
idle, a warm compile took about 2.2 ms. The table gives median and p95
milliseconds from text to ELF. Each row covers 40 fresh processes with
one first call, which initializes the arena, and ten warm calls each.
The timer excludes process startup.

| Function | Checks | First call (ms) | Warm call (ms) |
| --- | --- | ---: | ---: |
| Multiply and add | Allocated | 4.24 / 6.08 | 2.11 / 2.31 |
| Multiply and add | Combined | 4.46 / 6.26 | 2.14 / 2.33 |
| Branch | Allocated | 4.36 / 6.35 | 2.20 / 2.30 |
| Branch | Combined | 4.49 / 6.51 | 2.27 / 2.36 |

Warm median formatting took under 1 µs and loading with lookup took
66–67 µs. With other jobs busy on the same host, warm compile medians
rose to 3.41–4.06 ms. Neither function dereferences a pointer, so this
experiment measures compiler cost alone. To assess the payoff in Ruby,
compare a batch of real methods against SJIT's C path and count how often
the generated code exits to the VM.

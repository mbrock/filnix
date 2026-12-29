# half_check / half check

**nanofil**

`half_check(Bound, Lo, Hi, Rights, Align)` of `[Q1, P]` is exactly a check of `[Lo, Hi)` at P that natively tests only one bound, `upper` or `lower`; the other end is known from Q1's earlier check of the same object, P being at a known [[pointer-distance|distance]] from Q1's pointer.

- Validator: `ir:half_known/6`, its offsets [[near-offset|near]]; Q1 is a [[renew-source|renew source]]. interp.pl: `interp:half_bound/6` is the native test and `interp:half_res/4` the result; where the native test disagrees with the whole check the run is `unchecked(half)`.
- Rocq: [half_known], [half_bound], [half_res] transcribe them; Renew.v proves [half_bound_agrees] and [half_access], and along runs [run_reuse_checked].

Both halves test the free flag. An upper comparison alone could let a read through if the pointer named a shared empty object above the address. The full check rejects every freed object because its bounds are empty ([freed_bounds]). The lower half compares signed addresses, so its proof also needs objects to start at or above zero ([[address-space|address space]]).

See [half.md](../half.md) and [rocq.md, Renew and the half check](../rocq.md#renew-and-the-half-check).

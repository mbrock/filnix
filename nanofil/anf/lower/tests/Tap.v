(** This module taps each gate program's λANF after CertiRocq's `-O 3`
    pipeline (verified MetaRocq λ□ optimizations and `-O 2` λANF passes),
    writing `PROGRAM.ir` in the build directory set by `run.sh`. The
    stdlib constants registered by `Prims.v` stay primitives for the
    lowering pass to realize. *)

From CertiRocq.Plugin Require Import CertiRocq.
From AnfTests Require Import Prims Programs.

CertiRocq Show IR -O 3 demo1_out.
CertiRocq Show IR -O 3 demo2_out.
CertiRocq Show IR -O 3 list_sum_out.
CertiRocq Show IR -O 3 vs_easy_out.
CertiRocq Show IR -O 3 vs_hard_out.
CertiRocq Show IR -O 3 binom_out.
CertiRocq Show IR -O 3 color_out.
CertiRocq Show IR -O 3 clos_out.
CertiRocq Show IR -O 3 rec_clos_out.
CertiRocq Show IR -O 3 rec_clos2_out.
CertiRocq Show IR -O 3 sha_fast_out.
CertiRocq Show IR -O 3 order_out.
CertiRocq Show IR -O 3 asm_out.
CertiRocq Show IR -O 3 selftest_out.

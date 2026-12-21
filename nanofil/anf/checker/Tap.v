(** This file asks CertiRocq for the λANF of [run], the function that the
    course's page Is it proved? calls. CertiRocq writes it to
    `Checker.Front.run.ir`, and `anf-lower --wasm` turns that into the
    WebAssembly module the page loads (`nanofil/nix/anf-checker-wasm.nix`). *)

From CertiRocq.Plugin Require Import CertiRocq.
From Checker Require Import Prims Front.

CertiRocq Show IR -O 3 run.

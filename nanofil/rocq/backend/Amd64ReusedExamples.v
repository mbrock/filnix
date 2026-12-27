(** These examples start with checked IR and execute the native
    instructions that fusion selects. The [[validator]] must accept
    each function. We inspect both the offsets of the accesses
    that reuse a proof and the memory words that the code changes. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps IRNotation.
From Nanofil Require Validate.
From Backend Require Import Plan Layout Emit Amd64Word Amd64Memory
  Amd64Machine Amd64Flow Amd64PointerExamples.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The examples follow a single path. We concatenate the instructions
    of successive blocks in source order and omit their terminators.
    A failure jump, a call or a fault gives no observation. *)
Definition observe_reuse f :=
  match Validate.valid [IFunc f], Fuse.fused_blocks (fn_params f) (fn_blocks f) with
  | Some true, Some bs =>
      let offsets := flat_map
        (fun i => match i with FReused a => [Fuse.access_offset a] | _ => [] end)
        (flat_map Fuse.fb_insts bs) in
      let code := flat_map (fun b =>
        insts_lines pointer_frame (Fuse.fb_label b) 0 (map PInst (Fuse.fb_insts b))) bs in
      let s := pointer_state 8192 8192 12288 16385 0 in
      match run_flow no_helpers (fun _ _ => true) code s with
      | Some (None,t,[]) =>
          let word := read_at S64 (bytes t) in
          Some (offsets, word 8200, word 4072, word 4048)
      | _ => None
      end
  | _, _ => None
  end.

(** The first load uses eight bytes of a sixteen-byte scheduled
    check. The store uses the final byte, leaving the low bits of
    the second word intact. *)
Definition ahead_store :=
  ir_fn{ "export" "ahead_store"(P %"p") -> (RClass L) {
    @"entry":
      %"q" : A = (CheckAhead 0 16 Write 8 8) %"p";
      %"v" : L = (RawLoad LdL 0) %"q";
      store Wb [%"q" + 15] <- #255
      => ret %"v"
  } }.

Example reuse_last_byte :
  observe_reuse ahead_store = Some ([15],28680 + 255 * 2 ^ 56,0,0).
Proof. vm_compute. reflexivity. Qed.

(** The first check covers bytes zero through three and the
    second covers bytes twelve through fifteen. A load four bytes
    before the second pointer uses the hull of those checks. *)
Definition hull_load :=
  ir_fn{ "export" "hull_load"(P %"p") -> (RClass W) {
    @"entry":
      %"q" : A = (Check 0 4 Write 1) %"p";
      store Wb [%"q" + 0] <- #17;
      %"v" = %"p" +p #12;
      %"r" : A = (Check 0 4 Write 1) %"v";
      store Wb [%"r" + 0] <- #18;
      %"d" : W = (RawLoad (LdNarrow Uw) (-4)) %"r"
      => ret %"d"
  } }.

Example reuse_negative_offset :
  observe_reuse hull_load = Some ([-4],28680 + 18 * 2 ^ 32,28680,0).
Proof. vm_compute. reflexivity. Qed.

(** The second block must use the single definition from the
    first block. The pointer load uses the second shadow entry,
    whose box supplies a different lower bound from the first. *)
Definition successor_load :=
  ir_fn{ "export" "successor_load"(P %"p") -> (RClass P) {
    @"entry":
      %"q" : A = (Check 0 16 Read 8) %"p";
      %"v" : L = (RawLoad LdL 0) %"q"
      => goto "next";
    @"next":
      %"d" : P = (RawLoadPointer 8 load_effects) %"q"
      => ret %"d"
  } }.

Example reuse_in_successor :
  observe_reuse successor_load = Some ([8],28680,28680,28672).
Proof. vm_compute. reflexivity. Qed.

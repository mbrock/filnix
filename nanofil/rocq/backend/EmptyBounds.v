(** Functions and runtime handles have readable headers but no data bytes.
    The emitted [[check]] either rejects the address below the [[lower]]
    bound or finds that even one byte would cross the upper bound. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Guarded SelectFootprint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The bounds test needs only the first word. The second word holds
    the type bits that a call or a data return inspects. *)
Definition readable v b := 16 <= b < 2^48 /\ accessible S64 (b-16) v = true /\
  read_at S64 (bytes v) (b-16) = b /\ accessible S64 (b-8) v = true.

Lemma function v b : function_header v b -> readable v b.
Proof. intros (Range & _ & Map & End & Flags & _). now repeat split; try lia. Qed.

(** The first nine instructions suffice for both loads and stores.
    The processor never reaches the write permission or alignment test.
    This decision does not grant permission to read the header. *)
Theorem reject v cx size rights al :
  readable v (get_reg S64 RCX v) -> supported_check size al ->
  decides (firstn 9 (guard_lines cx None size rights al)) v
    (check_fail_label cx (mkKind size (rights_write rights) al)) false.
Proof.
  set (b := get_reg S64 RCX v). intros (Range & Map & End & _) [Width _].
  set (target := check_fail_label cx (mkKind size (rights_write rights) al)).
  change (decides ([ins "test" "q" [reg "rcx"; reg "rcx"]; ins0 "jz" [sym target];
    ins "cmp" "q" [reg "rcx"; reg "rax"]; ins0 "jb" [sym target]] ++
    [ins "mov" "q" [mem (-16) "rcx"; reg "rdx"]; ins "sub" "q" [imm size; reg "rdx"];
     ins0 "jb" [sym target]; ins "cmp" "q" [reg "rdx"; reg "rax"]; ins0 "ja" [sym target]]) v target false).
  refine (eq_ind _ (decides _ v target) _ false (andb_false_r (negb (b =? 0) && (b <=? get_reg S64 RAX v)))).
  apply decides_app; [apply base_decides|]. intros Pass t [Bytes [Mapped Regs]].
  apply andb_true_iff in Pass as [_ Lower]. apply Z.leb_le in Lower.
  pose proof (end_decides t target size) as D. cbn zeta in D.
  assert (C : get_reg S64 RCX t = b) by (unfold b,get_reg; now rewrite Regs by discriminate).
  assert (A : get_reg S64 RAX t = get_reg S64 RAX v) by (unfold get_reg; now rewrite Regs by discriminate).
  rewrite C,A,Bytes,End in D.
  rewrite (proj2 (Z.leb_gt (get_reg S64 RAX v + size) b) ltac:(lia)) in D.
  apply D; [lia|unfold accessible; now rewrite Mapped|exact Width].
Qed.

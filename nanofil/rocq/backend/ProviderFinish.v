(** The return path of the variadic [[fast-generic-convention|adapter]] uses no incoming stack
    arguments. Its final instruction leaves this file, so the caller
    consumes the result through the image's return contract. *)
From Backend Require BufferEntry.
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64AuditDecode Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Located Gimso SelectRep
  SelectTerms SelectFile SelectFragment SelectReturn SelectRelease SelectRouting SelectAdapterExit.
From Backend Require ProviderLoan PacketRoot PacketTransfer SelectSnapshotLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem finish {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc v r res drop :
  let s := call_machine c in let d := PacketTransfer.physical c in
  let lines := SelectSnapshotLines.finish (call_label c) res drop in
  PacketRoot.Generic.ready w md c -> returns_outside a c ->
  In r [RVoid; RClass W; RClass L; RClass P] -> Abi.adapter_return r = Some res ->
  PacketRoot.backed c v -> get_reg S64 RBX v = tls s -> get_reg S64 RAX v = 0 ->
  0 <= drop <= 496 -> limit s - stack_slack <= stack v -> stack v + drop = stack s - 24 ->
  extra_words true s v (stack v + drop) -> read_at S64 (bytes v) (stack s - 8) = get_reg S64 RBX s ->
  read_at S64 (bytes v) (stack s) = caller_pc s -> placed_at code pc lines ->
  (forall j, (pc <= j < pc + List.length lines)%nat -> cut j = false) ->
  (forall g h, finished result ge lo c l (Procedure (Returned (caller_pc s)))
    (restored c r (released drop g v) s true h)) ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c false l pc v.
Proof.
  intros s d lines Ready Out Kind Res Back BX Clear Amount Floor SP Extra Save Addr Here Open Done.
  pose proof (PacketRoot.Generic.initial_cc _ _ _ Ready) as Space.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & Adapter & _).
  assert (B : backed d v) by (intros x X; apply Back; now apply (PacketTransfer.physical_loan c x Adapter)).
  pose proof (proj2 (ProviderLoan.physical _ _ _ Ready) v) as Pages.
  assert (Path : fragment (fun _ => result c) a d ge lo (fun _ _ _ => False) lines pc l v).
  { refine (exit_adapter_by a d ge lo l (result:=fun _ => result c) r res
      (call_label c ++ ".done") pc v s drop true _ ltac:(cbn in Kind |- *; tauto) Res Space B BX Clear Amount Floor _ _ Extra _ _).
    - change (stack v + drop + 16 + 8 <= stack s). lia.
    - intros x X. cbn [save_size] in X. apply Pages; fold s; auto; lia.
    - cbn [save_size]. now replace (stack v+drop+16) with (stack s-8) by lia.
    - intros i z g h After Top OK Restored. cbn [save_size] in After,Top.
      replace (stack v+drop+16+8) with (stack s) in After,Top by lia.
      rewrite Addr in Top. split.
      + exists (Basic Return). split; [reflexivity|]. intros x n need Touch.
        rewrite file_attempted_basic in Touch.
        change (Some (wrap S64 (stack z + 0),8,Read) = Some (x,n,need)) in Touch.
        rewrite Z.add_0_r, wrap_small in Touch by apply get_reg_range.
        injection Touch as <- <- <-. left. left. change (call_machine d) with s.
        split; [lia|]. split; [lia|discriminate].
      + intro flags. rewrite pop_address by exact OK. change (line_at a (caller_pc s) = None) in Out.
        rewrite Top,Out,Restored. exact (Done g h). }
  refine (ProviderLoan.transfer a mode OutsideStep result ge lo c cut rep cut (fun _ H => H) false l pc v _).
  replace false with (match lines with [] => cut pc | _ => false end) at 1.
  2: { assert (N : lines <> []) by (unfold lines,SelectSnapshotLines.finish; intro E; apply app_eq_nil in E as [_ E]; discriminate).
       now destruct lines. }
  refine (placed_by (ProviderLoan.restricted a mode) FileCall.owned (fun _ => result c) ge lo cut
    _ d _ (pc + List.length lines)%nat l _ lines pc l v (rt_refl _ _ _) Here eq_refl ltac:(intros; apply Open; lia)
    (routed_exit a d ge lo l (ProviderLoan.restricted a mode) r res (call_label c ++ ".done") drop true _ pc v
      ltac:(cbn in Kind |- *; tauto) Res Path)).
  intros dst next t i _ Bad. contradiction.
Qed.
Print Assumptions finish.

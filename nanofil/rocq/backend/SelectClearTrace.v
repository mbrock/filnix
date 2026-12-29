(** If a program overwrites a pointer but leaves the old bounds in
    place, a later read could use the wrong bounds. We show that the
    processor updates both the bounds and the address before the
    program continues. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File
  Located LocatedAllocation SelectRep SelectFile SelectFragment SelectMoves SelectSpill SelectALU SelectAccessSetup
  Amd64AllocatedHome SelectFootprint SelectRetained SelectRootedReload SelectPairWrite Gimso.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition clear_lines rc b index val p := flat_map (rpointer_store_effect rc b index val (Tmp p))
  [RootedReload;LowerWrite;AddressWrite].

Theorem clear_trace {rt code} (a : addresses rt code) c lo l w md K ro arrays rc b index val p src s u d aux x base lw addr :
  let lf := lc_frame l in let pos := arrays base + (x-base) in
  within c s -> get_reg S64 RBP u = stack s - 8 ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some d -> slot_ok rc s u d ->
  slot (rc_cx rc) KAux = Some aux -> slot_ok rc s u aux ->
  nm_find p (rc_reg rc) = Some src -> get_reg S64 (home_register src) u = x ->
  contents s u d = base -> contents s u aux = arrays base ->
  retained_on w md c l u K ro arrays -> lower_on K (lc_mem l) ro u base (Obj base) ->
  access_res (lc_mem l) x (Obj base) 8 Write 8 = Some ok -> arrays base <> 0 ->
  In p (next_uses (lf_at lf)) ->
  lookup p (view (lo_place lo (lf_fn lf)) (lf_store lf)) = Some (WPtr (mkPtr x (Obj base))) ->
  source_at rc s u val lw addr ->
  trace a c lo l (clear_lines rc b index val p) u (fun t => exists v, unchanged u v RAX /\
    t = set_bytes (write_at S64 (write_at S64 (bytes v) pos lw) x addr) v).
Proof.
  intros lf pos Bounds BP Lower Ok Slot Good Reg Value Base Array H Root Pass NZ Use Input Source.
  assert (Small : wrap S64 x = x) by (rewrite <- Value; unfold get_reg; apply wrap_wrap).
  pose proof (address_move a c lo l rc u p src None 0 Reg eq_refl) as Move.
  rewrite Value in Move. unfold raw_address in Move. rewrite Z.add_0_r in Move.
  change (moves a c lo l u (rload rc (Tmp p) L "a") (set_reg S64 RAX (wrap S64 x) u)) in Move.
  rewrite Small in Move.
  pose proof (reload_pair a c lo l rc b index val p s u d aux x lw addr Bounds BP Lower Ok Slot Good Move Small Source) as Load.
  rewrite Base,Array in Load. unfold clear_lines. cbn [flat_map].
  eapply trace_app; [exact Load|]. intros v (Bytes & Map & Regs & Addr & Arr & Index & LowerWord & Num).
  rewrite <- Addr in Pass,Index.
  destruct (pair_write a c lo l w md u K ro arrays base (Obj base) v p x H Root Pass NZ Bytes Map Arr Index Use Input)
    as [Low High].
  eapply trace_prefix; [exact Low|]. rewrite app_nil_r. eapply trace_move; [exact High|].
  exists v. split.
  - split; [exact Bytes|]. split; [exact Map|]. intros r Seen Other. unfold get_reg. rewrite Regs; try reflexivity;
      destruct Seen as [->|[->|[h ->]]]; try discriminate; destruct h; discriminate.
  - cbn [set_bytes bytes]. now rewrite Addr,LowerWord,Num.
Qed.

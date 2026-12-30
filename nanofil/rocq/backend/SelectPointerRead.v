(** When a program reads a pointer to a freed object, it still gets
    the address it stored. The collector can change the pointer's
    [[lower]] bound so that the next attempt to use the object fails.
    We follow the two reads that put these words in registers. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64File Amd64NativeHeap Amd64Checks
  Amd64Guarded Amd64Aux Amd64Shadow Amd64ShadowRead Amd64Labels Amd64AllocatedHome Amd64PointerCheck
  Located LocatedAllocation SelectTerms SelectRep SelectFile SelectRoutes SelectFootprint SelectScalar SelectRetained
  SelectShadow SelectShadowBranch SelectALU Gimso.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma pointer_result ge fr m q base delta x cap d es :
  (es = load_effects \/ es = local_load_effects) ->
  lookup q (fr_env fr) = Some (WPtr (mkPtr base cap)) -> raw_address base delta = x ->
  access_res m x cap 8 Read 8 = Some ok ->
  inst_step ge fr m (Let d P (RawLoadPointer delta es) [Tmp q]) =
    Some (IContinue (put d (WPtr (mkPtr (load_bytes m x 8) (aux_at m x))) (fr_env fr)) (fr_locals fr) m).
Proof.
  intros Effects Input Exact Pass. cbn [inst_step op_arg_classes map2_option value_x]. rewrite Input.
  cbn [word_at_class op_res op_res_int ptr_addr ptr_cap]. destruct Effects as [->| ->]; now rewrite Exact,Pass.
Qed.

(** The address is the last word the processor reads. It overwrites
    RAX with that word and copies the lower from RSI into RCX. *)
Lemma address_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc s u cx b index x lw :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let lf := lc_frame l in
  get_reg S64 RAX s = x -> shadow_keeps s u -> get_reg S64 RSI u = lw ->
  access_through (view (lo_place lo (lf_fn lf)) (lf_store lf)) (lc_mem l) (next_uses (lf_at lf)) x 8 Read ->
  accessible S64 x s = true -> placed_at code pc (pointer_load_effect cx b index AddressRead) ->
  cut (S pc) = false ->
  (forall t, unchanged s t RAX -> get_reg S64 RAX t = read_at S64 (bytes s) x ->
    get_reg S64 RCX t = lw -> run (cut (S (S pc))) l (S (S pc)) t) -> run false l pc u.
Proof.
  intros run lf A (B & M & G) I Through Access Here Open Done.
  assert (At : effective_address (mkAddress RAX 0) u = x).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range.
    unfold get_reg. rewrite G by discriminate. exact A. }
  assert (Map : accessible S64 x u = true) by (unfold accessible; now rewrite M).
  unfold pointer_load_effect in Here. destruct (placed_cons _ _ _ _ Here) as [Load Rest].
  destruct (placed_cons _ _ _ _ Rest) as [Copy _]. eapply routed_line; [exact Load|apply ordinary_here; discriminate| |].
  - exists (Basic (Ordinary (ILoad S64 (mkAddress RAX 0) RAX))). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
    rewrite At. right. right. split; [reflexivity|]. split; [reflexivity|now left].
  - intro h. set (v := set_reg S64 RAX (read_at S64 (bytes u) x) u).
    assert (Step : file_step a h pc (ins "mov" "q" [mem 0 "rax";reg "rax"]) u = Some (Go (S pc),v)).
    { unfold file_step,ins. cbn [local_call extra_decode helper_form is_ret].
      assert (Decode : audit_decode (Ins "mov" (Some "q") [mem 0 "rax";reg "rax"]) =
        Some (Ordinary (ILoad S64 (mkAddress RAX 0) RAX))) by reflexivity.
      rewrite (audit_decode_sound rt h _ _ u Decode). cbn [audit_step Amd64Step.step]. now rewrite At,Map. }
    unfold ins in Step. rewrite Step. exists l. split; [apply rt_refl|]. rewrite Open.
    eapply routed_line; [exact Copy|apply ordinary_here; discriminate| |].
    + exists (Basic (Ordinary (IMov S64 (SReg RSI) RCX))). split; [reflexivity|].
      intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intro h'. exists l. split; [apply rt_refl|].
      apply (Done (set_reg S64 RCX (get_reg S64 RSI v) v)).
      * split; [exact B|]. split; [exact M|]. intros r Obs Ne. unfold v,get_reg.
        destruct Obs as [->|[->|[g ->]]]; try destruct g; now rewrite !regs_set_reg_other,G by discriminate.
      * unfold v. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
        rewrite B. apply wrap_small,read_at_range.
      * rewrite get_set_reg_same by reflexivity. rewrite wrap_small by apply get_reg_range. exact I.
Qed.

(** A successful [[check]] covers both reads. We use the original
    pointer to justify the payload read and the object's header to
    justify the array read. A [[flight]] may have changed the address
    between the two IR instructions. *)
Theorem pointer_read_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc s u cx b index
    w md K ro arrays base cap p raw x :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let lf := lc_frame l in let m := lc_mem l in
  let lines := flat_map (pointer_load_effect cx b index) [AuxRead;LowerResolve;AddressRead] in
  unique_labels code = true -> placed_at code pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cut j = false) ->
  retained_on w md c l u K ro arrays -> lower_on K m ro u (addr base) cap ->
  cap = object_cap base (ro base) ->
  bytes s = bytes u -> mapped s = mapped u -> get_reg S64 RAX s = x -> get_reg S64 RCX s = addr base ->
  In p (next_uses (lf_at lf)) -> lookup p (view (lo_place lo (lf_fn lf)) (lf_store lf)) = Some (WPtr (mkPtr raw cap)) ->
  access_res m x cap 8 Read 8 = Some ok ->
  (forall t lw, unchanged s t RAX -> get_reg S64 RAX t = load_bytes m x 8 -> get_reg S64 RCX t = lw ->
    lower_on K m ro u lw (aux_at m x) ->
    (aux_at m x = CNone \/ arrays base <> 0 /\ resolved u (read_at S64 (bytes u) (arrays base + (x-addr base))) = lw) ->
    run (cut (pc + List.length lines)%nat) l (pc + List.length lines)%nat t) -> run false l pc s.
Proof.
  intros run lf m lines Unique Here Open State Root Identity Bytes Map A C Use Value Pass Done.
  pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  destruct (retained_range _ _ _ _ _ _ _ _ 8 _ _ Heap Root ltac:(lia) Pass)
    as (id & obj & SameId & Live & Found & Low & High & Cap).
  assert (id = base) by exact (cap_identity _ _ _ _ (eq_trans (eq_sym Cap) Identity)). subst id.
  pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap base obj Live Found)) as Range.
  pose proof (proj2 (array_on _ _ _ _ _ Heap base obj Live Found)) as Eq.
  destruct (retained_shadow _ _ _ _ _ _ _ _ 8 _ Heap Root Identity ltac:(lia) Pass) as (lw & Shadow & Lower & Direct).
  destruct (payload_read _ _ _ _ _ _ _ _ 8 _ _ S64 _ _ _ _ Heap Root Use Value ltac:(cbn; lia) Pass)
    as (Through & Access & Data).
  change (List.length lines) with 17%nat in Open,Done.
  destruct (placed_split code pc (pointer_load_effect cx b index AuxRead ++ pointer_load_effect cx b index LowerResolve)
    (pointer_load_effect cx b index AddressRead) Here) as [Prefix Tail].
  refine (shadow_segment_by a c lo l ge cut rep mode cx b index pc s (addr base) x lw Unique Prefix _ A C Range _ _ _ _ _).
  - change (forall j, (pc < j < pc + 15)%nat -> cut j = false). intros. apply Open. lia.
  - eapply shadow_kept; eassumption.
  - rewrite Bytes,Eq. intros NZ tag Odd t B M. eapply (box_owned c _ _ _ _ u base obj x
      (objects_at _ _ _ _ _ _ _ _ State) Live Found (conj Low (conj High (access_aligned _ _ _ _ _ _ Pass))) NZ Odd);
      congruence.
  - intros t B M. eapply (original_header _ _ _ _ _ _ _ _ base cap t _ _ obj State Root Found Cap);
      [congruence|congruence|lia|lia].
  - rewrite Bytes,Eq. intros t NZ B M. eapply (shadow_owned _ _ _ _ _ _ _ _ _ _ _ 8 _ _ t State Root Identity);
      [lia|exact Pass|exact NZ|congruence|congruence].
  - intros v Keep I. change (List.length (pointer_load_effect cx b index AuxRead ++
      pointer_load_effect cx b index LowerResolve)) with 15%nat in Tail |- *.
    rewrite Open by lia. eapply (address_segment_by a mode ge lo cut rep c l _ s v cx b index x lw A Keep I Through);
      [unfold accessible; now rewrite Map|exact Tail|apply Open; lia|].
    intros t Same Addr Bound. replace (S (S (pc+15)%nat)) with (pc+17)%nat by lia.
    apply (Done t lw Same); [now rewrite Addr,Bytes,Data|exact Bound|exact Lower|].
    destruct Direct as [Null|[NZ Word]]; [|right; auto].
    left. pose proof (shadows_on _ _ _ _ _ Heap base obj Live Found x
      (conj Low (conj High (access_aligned _ _ _ _ _ _ Pass)))) as Empty.
    unfold shadow_on in Empty. rewrite Null in Empty. exact (proj1 Empty).
Qed.

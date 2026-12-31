(** A function can take the address of its variadic arguments or read
    a pointer from the list. In either case, the processor saves the
    address first. The caller can use the pointer only after the second
    move saves its [[lower]]. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AllocatedHome Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectFragment Emit Amd64Compiled
  Amd64StaticUsesLines Amd64EmitListing SelectLayout SelectDriver Amd64AuditCompiler Amd64AuditEffect
  Amd64Survives SelectMoves SelectLoadForm SelectRoutes SelectWindows SelectLoad SelectLet SelectCompare
  SelectInv LocatedNeed SelectTyped SelectTerms SelectAllocForm SelectLiveness SelectPointerFrame
  SelectSpill SelectFlightInputs SelectALU SelectPointerDemand SelectPointerWrite SelectCarry SelectRouting.
From Backend Require SelectRuntime LocatedCuts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section File.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a).
Let lo := layout_of md.

Lemma pair_cells pm st current d dest addr cap :
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  pm_lower pm d = HSlot dest -> pm_home pm d <> HSlot dest ->
  exists mid out, changes current mid (pm_home pm d) /\ mid (pm_home pm d) = CWord (WInt addr) /\
    changes mid out (HSlot dest) /\ out (HSlot dest) = CCap cap /\
    writes pm [d] (view pm st) (put d (WPtr (mkPtr addr cap)) (view pm st)) current out.
Proof.
  intros Member Unique LD Sep.
  destruct (replace_cell current (pm_home pm d) (CWord (WInt addr))) as (mid & Address & Word).
  destruct (replace_cell mid (HSlot dest) (CCap cap)) as (out & Root & Cell).
  exists mid,out. do 4 (split; [assumption|]). split.
  - intros n k M Write. rewrite lookup_put_name in *. destruct (name_eqb n d) eqn:E.
    + apply name_eqb_true in E. subst n. rewrite (Unique k M). unfold read_temp. now rewrite LD,Cell,Root,Word by assumption.
    + apply name_eqb_false in E. destruct Write as [[->|[]]|Changed]; congruence.
  - intros h Free. specialize (Free d P Member (or_introl (or_introl eq_refl))).
    unfold occupies in Free. rewrite LD in Free. rewrite Root,Address by tauto. reflexivity.
Qed.

(** Saving the [[lower]] must leave the address intact. If both words
    go on the stack, the allocator gives them different slots. *)
Lemma pair_layout x d :
  let pm := lo_place lo (fn x) in let rc := context x in
  validated md -> In x (items md) -> result_ok x d = true ->
  exists dest, In (d,P) (pm_temps pm) /\ (forall k, In (d,k) (pm_temps pm) -> k = P) /\
    pm_lower pm d = HSlot dest /\ temp_is_w rc d = false /\ slot (rc_cx rc) (KLower (KTmp d)) = Some dest /\
    pm_home pm d <> HSlot dest /\ forall s t, (forall e, pm_home pm d = HSlot e -> slot_ok rc s t e) ->
      output_home pm rc s t d.
Proof.
  intros pm rc Valid X Dest. destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  assert (Pm : pm = allocated_placement (fn x) (lowered x) rc).
  { unfold pm,lo,layout_of,rc. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  unfold result_ok in Dest. fold rc in Dest. cbn zeta in Dest.
  destruct (slot _ _) as [dest|] eqn:Slot; [|discriminate]. rewrite !andb_true_iff,negb_true_iff in Dest.
  destruct Dest as [[[Wide Member] Kept] Addr]. apply temp_member in Member.
  exists dest. split; [rewrite Pm; exact Member|]. split.
  - rewrite Pm. intros k M. exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid At) M Member).
  - split.
    + rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home. unfold SelectLoadForm.kept in Kept. now rewrite Kept,Slot.
    + split; [exact Wide|]. split; [reflexivity|]. split.
      * rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home,key_pm_loc. unfold SelectLoadForm.kept in Kept.
        unfold address_ok in Addr. rewrite Kept. destruct (nm_find d _); [discriminate|].
        destruct (slot (rc_cx rc) (KTmp d)) as [e|]; [|discriminate]. apply negb_true_iff,Z.eqb_neq in Addr. change (HSlot e <> HSlot dest). congruence.
      * intros s t Slots. exact (proj1 (address_home _ x pm s t d dest Ctx Pm Kept Addr Slots)).
Qed.

Context (post : function_call -> lconfig -> nat -> machine -> Prop).
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) post.

(** The private [[frame]] fixes the destination slots. The public caller
    lends the stack bytes that contain them. *)
Lemma write_pair x c inner s st src current locals cs b lead trail rest j m next fuel op d pc u t cap :
  let f := fn x in let rc := context x in let pm := lo_place lo f in
  let i := Let d P op src in let ins := lead ++ i :: trail ++ rest in
  let l := cursor f st locals cs b ins j m fuel in let physical := cursor f current locals cs b ins j next fuel in
  let v := WPtr (mkPtr (get_reg S64 RAX t) cap) in
  validated md -> In x (items md) -> result_ok x d = true ->
  within c s -> active_frame w md os a inner s physical u -> unchanged u t RAX ->
  prepared_insts lead = [] -> prepared_insts trail = [] -> m_regions next = m_regions m ->
  (forall out, writes pm [d] (view pm st) (put d v (view pm st)) current out ->
    lstep ge lo (cursor f st locals cs b (i :: trail ++ rest) j m fuel)
      (cursor f out locals cs b (trail ++ rest) j next fuel)) ->
  placed_at (output_lines os) pc (rflight_store rc d) -> cuts os md (S pc) = false ->
  (forall out z dest, let last := cursor f out locals cs b rest j next fuel in
    pm_lower pm d = HSlot dest -> local_path ge lo [d] l last -> active md s last z ->
    mapped z = mapped u -> local_bytes s u z -> lower_update rc s u z current out dest (get_reg S64 RCX t) cap ->
    untouched_words pm s u z ->
    run c (cuts os md (S (S pc))) last (S (S pc)) z) -> run c false l pc t.
Proof.
  intros f rc pm i ins l physical v Valid X Dest Bound Frame Same Lead Trail Regions Step Here Open Exit.
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  assert (Pm : pm = allocated_placement f (lowered x) rc).
  { unfold pm,lo,layout_of,f,rc. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  destruct (pair_layout x d Valid X Dest) as (dest & Member' & Unique & LD & Wide & Slot & Sep & Home).
  destruct (here _ _ _ _ _ _ _ _ Frame) as (p & r & P0 & C0 & Body).
  unfold physical,f in P0,C0,Body. cbn [cursor lc_frame lf_fn lf_store] in P0,C0,Body. rewrite Plan in P0. injection P0 as <-.
  rewrite Ctx in C0. injection C0 as <-.
  pose proof (preserve_body _ _ _ _ _ _ Same Body) as Current.
  destruct Same as (Bytes & Map & _).
  assert (Slots : forall e, occupies pm d P (HSlot e) -> slot_ok rc s t e).
  { intros e Occ. apply (slot_still _ _ _ _ _ Map). eapply (slots _ _ _ _ _ _ _ _ Frame _ _ d P e Plan Ctx);
      unfold physical,f; cbn [cursor lc_frame lf_fn]; unfold f,rc in Pm; rewrite <- Pm; assumption. }
  pose proof (Home s t (fun e E => Slots e (or_introl (eq_sym E)))) as Out.
  destruct (pair_cells pm st current d dest (get_reg S64 RAX t) cap Member' Unique LD Sep)
    as (mid & out & Address & Word & Root & Cell & Write).
  set (last := cursor f out locals cs b rest j next fuel).
  assert (Reach : local_path ge lo [d] l last).
  { eapply rt_trans; [exact (local_locations ge lo [d] f st locals cs b lead _ j m fuel Lead)|].
    eapply rt_trans; [|exact (local_locations ge lo [d] f out locals cs b trail rest j next fuel Trail)].
    apply rt_step. split; [exact (Step out Write)|split; [reflexivity|split; [exact Regions|intros n _ D _ _; exact D]]]. }
  refine (save_pair_by a mode ge lo (cuts os md) _ c l pc t pm rc s current mid out d dest cap
    Member' LD Out Wide Slot Bound (Slots dest (or_intror (conj eq_refl (eq_sym LD))))
    Current Address Word Root Cell Here Open _).
  intros z Final M Local (Written & Cap & Away & Keep) Words. exists last. split; [exact (local_run _ _ _ _ _ Reach)|].
  apply (Exit _ _ dest LD Reach); [exists (lowered x),rc; auto|congruence| | |].
  - intros y Outside. rewrite <- Bytes. apply Local. unfold top_link in *. now rewrite Bytes.
  - split; [exact Written|]. split; [exact Cap|]. split.
    + intros e Ne Al Free. specialize (Away e Ne Al Free). unfold contents in *. now rewrite Bytes in Away.
    + intros e k Ne Al Read. specialize (Keep e k Ne Al Read). unfold contents in *. now rewrite Bytes in Keep.
  - intros e Al Free. rewrite (Words e Al Free). unfold contents. now rewrite Bytes.
Qed.
End File.

(** A remote adapter checks the packet size before it reads the arguments. A short packet reaches the
    reporter instead of entering the function body. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Steps Validate.
From Backend Require Import SelectTerms Amd64Word Amd64Machine Amd64Step Amd64File Gimso SelectRuntime
  SelectRep SelectFile SelectCrossEdge SelectIndirectLink FunctionImage ImageViews Located OpenLocated
  SelectDriver SelectRouting ImageExtended.
From Backend Require JointPolicy LocalNested LiveReturn MarkRoute PacketNamed PushPlan PointerPath ColdRequest PointerMode PointerEdge Rows.
From Backend Require DirectManifest NextChoice BufferedOrigin SelectRun LinkedIR ImagePolicy JointInvariant
  JointFamilies Joint LibraryOffer PointerCut PacketOffer PointerShort GenericMiss Refusal BufferCells
  BufferEntry Receipt SelectCrossProtect SelectStack Amd64Compiled Regs.
Import ListNotations.
Local Open Scope Z_scope.
Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable mark : id -> bool.
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Hypothesis Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide mark start first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Variable how : BufferedOrigin.binding.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Section Indexed.
Context {loader : option ColdRequest.snapshot}.
Let E := Rows.effect loader extra L.
Variable evidence : @suspended count -> BufferedOrigin.binding -> id -> id -> footprint -> function_call -> BufferedOrigin.binding -> machine -> Prop.
Let pol := policy_of (PointerMode.mode (extra:=extra) (loader:=loader) raw V providers ptr locate units relocate start first evidence Linked Services i D how).
Let prior := PointerMode.send (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate start first evidence i D how.
Hypothesis Good : forall k, built (files k).
Hypothesis Targets : LocalNested.targets files L.
Hypothesis Flat : forall h j, body_edge files L h j -> needs files L j ->
  forall f, In (IFunc f) (program (files h)) -> local_objects f = [].
Hypothesis Reserve : forall j, needs files L j -> 2^47 <= fst (local_space (shared_world V)) /\ stable (shared_world V).
Variable result : FileCall.exit_contract.
Variable cut : nat -> bool.
Variable rep : function_call -> lconfig -> nat -> machine -> Prop.
Variable owned : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop.
Let run B := SelectRun.tree (addr B) E pol owned result (env A) (layout_of (program A)) c cut rep.
Lemma transfer_with B k os x off l p u j q d a site cfg F :
  PointerEdge.reports (extra:=extra) (loader:=loader) raw locate relocate V providers evidence ->
  PointerEdge.sent (extra:=extra) (loader:=loader) raw V providers i how c site (call_arguments a) (lc_mem l) ->
  A = B -> address_of (addr B) (S p) = k ->
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  (owned = FileCall.owned \/ owned = BufferEntry.owned) ->
  stack u <= stack (call_machine c) ->
  Amd64Compiled.force_pieces (Regs.module_code_allocated (program A)) = Some os -> In x (items (program A)) ->
  ptr i os x = true -> p = (SelectDriver.start os x + off)%nat -> nth_error (emitted x) off = Some generic_line ->
  (is_free_name (site_name site) = false -> globals files V (lc_mem l) /\
    ((forall f, In (IFunc f) (program A) -> local_objects f = []) -> LiveReturn.waiting l = []) /\
    LiveReturn.suspended (extra:=extra) raw V providers i D c l site (call_arguments a)) -> call_memory a = lc_mem l ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a site cfg F ->
  ((List.length (site_args site) < List.length (fn_params (call_function a)))%nat ->
    PointerPath.path files locate relocate j c q (call_machine a)) ->
  (forall t o z, SelectCrossProtect.slots_at (BufferedOrigin.lender c) t ->
    Receipt.receipt E w (env A) (env (files j)) F d a k t site o z ->
    Joint.receipt (extra:=extra) raw V providers i D l site (call_arguments a) o z ->
    ImagePolicy.prefix files locate relocate i c (S p) t ->
    exists next, open_lreachable E (env A) (layout_of (program A)) l next /\ run B (cut (S p)) next (S p) t) ->
  run B false l p u.
Proof.
  intros Reports Sent <- <-.
  intros Entry Kind Top Built Member On Eq At Cut Mem Ask Stop Resume.
  pose proof Ask as (Line & Exclude & Away & Push & Unique & xs & f & sym & sig & thread & _ & _ & _ & _ & _ & Pin & _ & _ & _ & Bound & _ & _ & _ & Find & _ & Test & _ & _ & Raw & _ & _ & [Prov _] & Enter & _).
  assert (Physical : JointInvariant.physical ptr raw locate relocate V providers i D j q how c p generic_line u).
  { split; [right|split; [intros n; discriminate|auto]]. exists os,x,off. cbn zeta.
    exact (conj Built (conj Member (conj On (conj Eq (conj At (conj Line (conj Push (conj Unique (or_intror (conj eq_refl Exclude)))))))))). }
  set (base := get_reg S64 RSI u) in *.
  assert (Allow : permitted owned (addr A) (layout_of (program A)) c l u generic_line).
  { pose proof Entry as (_ & _ & _ & Honest & _).
    pose proof (proj1 (linked_functions _ _ Honest _ _ Pin)) as Object.
    assert (Addr : effective_address (mkAddress RSI 8) u = base+8).
    { unfold effective_address. cbn [address_base address_displacement]. apply wrap_small.
      pose proof (get_reg_range S64 RSI u). unfold base in *. lia. }
    exists (Extra (Indirect (mkAddress RSI 8))). split; [reflexivity|]. intros addr len rights [Read|[_ Write]].
    - injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists (site_name site),(base-16). split; [exact Object|]. cbn [access_address]. rewrite Addr. intuition lia.
    - change (Some (wrap S64 (stack u-8),8,Syntax.Write) = Some (addr,len,rights)) in Write.
      destruct Push as (_ & Enough & _). pose proof (get_reg_range S64 RSP u) as Range. fold (stack u) in Range.
      rewrite wrap_small in Write by lia. injection Write as <- <- <-.
      destruct Prov as (_ & _ & Base & _ & Less & _). pose proof Enter as (_ & Floor & _ & _ & Lim & _).
      rewrite Base in Lim. rewrite Lim in Floor. rewrite Raw in Less,Floor. cbn [call_machine] in Less,Floor.
      rewrite SelectStack.pushed_stack in Less,Floor by assumption.
      destruct Kind as [->| ->]; left; left; intuition lia. }
  assert (Leaves : SelectRun.leaves pol generic_line u = true).
  { change (ImagePolicy.leaves files locate relocate i generic_line u = true). unfold ImagePolicy.leaves. now rewrite Away. }
  destruct (Nat.lt_ge_cases (List.length (site_args site)) (List.length (fn_params (call_function a)))) as [Short|Enough].
  - eapply SelectRun.transfer with (accept:=fun _ => False); [exact Line|exact Allow|exact Leaves| |intros t Bad; contradiction].
    refine (prior _ _ _ _ _ j q Away Push Physical _).
    intros log rest v Cross Here Why Called Prefix.
    exists (fun _ => False),i,D,c,how. split; [|split; [destruct loader; [left; repeat split|exact I]|intros y Impossible; contradiction]].
    apply refused_call; [exact Why|]. exists d,a,site,cfg,F. split; [exact Ask|].
    split; [apply Refusal.only_short; auto|]. split; [apply PointerPath.forget; exact (Stop Short)|reflexivity].
  - assert (Fn : call_function a = f) by now rewrite Raw. rewrite <- Fn in Test,Find.
    destruct (BufferCells.bind _ _ _ _ Test Enough Enter) as (ys & words & _ & _ & Conv & _ & _ & _ & Canon).
    assert (Frame : exists fr, packet_frame (call_function a) (ys,call_arguments a) = Some fr).
    { destruct (Good j) as (Valid & _ & _ & Env).
      pose proof (find_fn_in _ _ _ Find) as Here. rewrite (proj1 (environment_base _ _ _ Env)) in Here.
      unfold validated,Validate.valid in Valid. destruct (existsb _ _); [discriminate|]. injection Valid as Valid.
      unfold valid_items in Valid. apply andb_true_iff in Valid as [_ Items]. apply forallb_forall with (x:=IFunc (call_function a)) in Items; [|exact Here].
      change (valid_func (program (files j)) (call_function a) = true) in Items. unfold valid_func in Items.
      pose proof (Forall2_length Canon) as Length. rewrite length_map,firstn_length in Length.
      unfold packet_frame. destruct (Nat.ltb_spec (List.length ys) (List.length (fn_params (call_function a)))); [lia|].
      destruct (fn_blocks _); [discriminate|eexists; reflexivity]. }
    destruct Frame as [fr Bind].
    pose proof (PacketOffer.offer_with (loader:=loader) raw locate units relocate V providers start first Good Targets Flat Reserve evidence
      i D c how j q l site _ p u F d a cfg ys words fr Reports Sent (fun _ => Cut) Ask eq_refl Mem Conv Bind) as Offer.
    eapply SelectRun.transfer; [exact Line|exact Allow|exact Leaves| |].
    + exact (prior _ _ _ _ _ j q Away Push Physical Offer).
    + intros t (Slots & o & z & Done & Paid) Prefix. exact (Resume t o z Slots Done Paid Prefix).
Qed.
End Indexed.
Let E := LinkedIR.E_link_roots extra L.
Definition transfer_by := @transfer_with None.

(** The existing selector proves the fixed adapter path from its
    image checks. It uses the same transfer with the original evidence. *)
Let pol := policy_of (JointInvariant.mode (extra:=extra) ptr raw locate units relocate V providers start first Linked Services i D how).
Variable result : FileCall.exit_contract.
Variable cut : nat -> bool.
Variable rep : function_call -> lconfig -> nat -> machine -> Prop.
Variable owned : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop.
Let run B := SelectRun.tree (addr B) E pol owned result (env A) (layout_of (program A)) c cut rep.
Lemma transfer B k os x off l p u j q d a site cfg F :
  A = B -> address_of (addr B) (S p) = k ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  (owned = FileCall.owned \/ owned = BufferEntry.owned) ->
  stack u <= stack (call_machine c) ->
  Amd64Compiled.force_pieces (Regs.module_code_allocated (program A)) = Some os -> In x (items (program A)) ->
  ptr i os x = true -> p = (SelectDriver.start os x + off)%nat -> nth_error (emitted x) off = Some generic_line ->
  PointerCut.cut (extra:=extra) raw V providers i D how c l site (call_arguments a) -> call_memory a = lc_mem l ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a site cfg F ->
  (forall t o z, SelectCrossProtect.slots_at (BufferedOrigin.lender c) t ->
    Receipt.receipt E w (env A) (env (files j)) F d a k t site o z ->
    Joint.receipt (extra:=extra) raw V providers i D l site (call_arguments a) o z ->
    ImagePolicy.prefix files locate relocate i c (S p) t ->
    exists next, open_lreachable E (env A) (layout_of (program A)) l next /\ run B (cut (S p)) next (S p) t) ->
  run B false l p u.
Proof.
  intros Eq Addr Entry Kind Top Built Member On Pos At Cut Mem Ask.
  pose proof Gates as (Good & _ & _ & Targets & _ & Scan & _ & ([Pass _] & _ & Routed & _) & _).
  exact (transfer_by (PushPlan.actual (extra:=extra) raw V providers) Good Targets
    (MarkRoute.predecessor raw locate units relocate V providers library provide mark (JointFamilies.dyn arms) (JointFamilies.local arms)
      Routed Pass Scan Good)
    (PacketNamed.reserve_before (extra:=extra) raw locate units relocate V providers library provide mark start first Gates)
    result cut rep owned B k os x off l p u j q d a site cfg F I I Eq Addr Entry Kind Top Built Member On Pos At
    (PointerCut.live raw V providers i locate units relocate library provide mark start first D c how l site _ Gates Entry Cut)
    Mem Ask (PointerShort.path raw locate units relocate V providers library provide mark start first Gates Linked Services
      _ _ _ _ _ _ _ _ _ _ _ _ _ Ask Entry)).
Qed.
End Image.

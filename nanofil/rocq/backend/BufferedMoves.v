(** The machine can stop between the two moves that install a pointer.
    We restore the caller’s [[root]] words as each move finishes. *)
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Amd64Step Plan Layout Regs Amd64Memory Amd64Word Amd64Machine Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64File Located LocatedAllocation Gimso
  SelectLayout SelectFile SelectRep SelectFragment SelectEntry SelectCall SelectDriver
  SelectStack SelectReturn SelectMoves SelectReservation SelectRelease SelectMap SelectMapFlow SelectMapMove SelectMapLocal.
From Backend Require SelectMapOrigin SelectMapKeep SelectAuxPrivate SelectAuxRow.
From Backend Require Import SelectImportLane.
From Backend Require SelectSuspended SelectRuntime SelectHomes SelectInstall SelectWire SelectRetained SelectPoll LocatedNeed LocatedReplay SelectResult.
From Backend Require Import SelectLiveness SelectFlow SelectAdapterFrame.
From Backend Require SelectForwardWindow SelectForwardTrace SelectLocalState SelectLocalKeep SelectLocalHomes LocatedMemory.
From Backend Require Import SelectRouting Amd64Procedure Amd64LoopGuard.
From Backend Require SelectRun OpenLocated.
From Backend Require SelectBank SelectReleaseLocals SelectRest.
From Nanofil Require Identity.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectInv.
From Backend Require RootSaved RootRecovery ColdOrigin PacketRoot ProviderRoot.
Section File.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).
Let lo := layout_of md.
Lemma result_roots_access skip c root l u v s pl rc t :
  SelectLocalState.live w md c l u ->
  (local_objects (lf_fn (lc_frame l)) <> [] -> get_reg S64 RBP t = get_reg S64 RBP u /\
    SelectLocalKeep.local_words rc (allocated_placement (lf_fn (lc_frame l)) pl rc) s u v) ->
  BufferedAccess.setup w md c root -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident_with skip w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame w md outputs a root s l v -> frame rc s t -> bytes t = bytes u -> local_bytes s u v -> mapped v = mapped u ->
  SelectRuntime.origin_links w rt -> program_ok md ge -> In (IFunc (lf_fn (lc_frame l))) md ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectRetained.current_demands skip w md c l u K ro ->
    keeps_row w K (lc_mem l) rc s u v) ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectRetained.current_demands skip w md c l u K ro ->
    SelectRetained.demands w md K (lc_mem l) ro v (lc_frame l) (get_reg S64 RBP v) []) ->
  SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v.
Proof.
  intros Live Kept Ready (_ & _ & _ & Point) Empty Roots Plan Ctx State Before Same Local Map Origins [V _] Member Row Update.
  assert (Base : local_objects (lf_fn (lc_frame l)) <> [] -> get_reg S64 RBP u = (stack s - 8)%Z)
    by (intro Has; rewrite <- (proj1 (Kept Has)); exact (proj1 Before)).
  pose proof (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State)) as After.
  assert (Area : exit_area rc s u).
  { destruct (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as [A B C D E F Access G H].
    constructor; try assumption. intros p Range. unfold accessible. rewrite <- Map. now apply Access. }
  split.
  2: { intro Has. specialize (Base Has). pose proof (proj2 (Kept Has)) as Words.
       refine (SelectLocalState.carry w md c l u l v s Live eq_refl eq_refl eq_refl (fun b => Point b None) (fun b => Point b None) eq_refl (fun _ _ H => H) Base After _ Has).
       intros p r f P R x n Test. unfold f in *. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-.
       exact (SelectLocalKeep.kept_binding _ _ _ _ _ _ _ _ _ _ Test Area Words). }
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & Thread & Limit & Top & _).
  assert (Wide : within c s) by (destruct (bounds_at _ _ _ _ _ _ _ _ State);unfold within;lia).
  pose proof (BufferedAccess.preserve _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as Preserve.
  eapply RootRecovery.change_roots; [exact Preserve|exact Roots|reflexivity|exact Map|exact (outer_change _ _ _ _ Wide Map Local)|reflexivity|reflexivity| |].
  { intros K ro Meta Homes. destruct (local_objects (lf_fn (lc_frame l))) eqn:Objs; [now apply SelectLocalHomes.absent|].
    specialize (Base ltac:(discriminate)). specialize (Kept ltac:(discriminate)) as [_ Keep].
    eapply SelectLocalHomes.keep_homes; [exact Base|exact After|exact Homes|reflexivity|reflexivity| |intros; reflexivity|].
    - intros plan ctx P R _. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-. now split.
    - intros. eapply SelectRetained.home_change; eauto. }
  intros K ro Meta Old Waiting Init Words. split.
  { assert (Links : callers_linked w (call_machine root) s u).
    { eapply keep_nodes_metadata; [|exact (links _ _ _ _ _ _ _ _ State)|].
      - intros x H. destruct (Meta x H). now split.
      - intros p o x Path X. pose proof (proj1 (links _ _ _ _ _ _ _ _ State p o Path)). symmetry. apply Local; lia. }
    refine (SelectInv.local_map_by w md outputs a c root s l u v t pl rc K (Z.lt_le_incl _ _ Below) Thread Links Preserve Origins V Member
      Plan Ctx State Before Same Local Map Init Meta _ (fun d _ => Row _ _ Meta Old d) Words).
    destruct (local_objects (lf_fn (lc_frame l))) eqn:Objs.
    - intros F o Loaded Young. pose proof Loaded as (_ & _ & List & _).
      eapply SelectAuxRow.update_row; [exact Meta|exact List|exact Young|].
      intros i I. destruct (SelectAuxPrivate.array_name _ _ _ _ _ s _ _ _ V Member Plan Ctx
        ltac:(intros _ x n H; now rewrite Objs in H) F Loaded I) as (x & n & obj & addr & H & _).
      now rewrite Objs in H.
    - exact (SelectAuxPrivate.private_arrays _ _ _ _ _ _ _ _ _ _ _ V Member Plan Ctx Meta Map
        (SelectAuxPrivate.headers_at _ _ _ _ _ _ _ _ Live (Base ltac:(discriminate)) (fun b => Point b None) Plan Ctx) Area (proj2 (Kept ltac:(discriminate)))). }
  destruct (in_body w md c l v K ro (fun b => Point b None)) as [Now Parents]. split.
  - apply SelectRetained.at_cut; [exact Empty|]. apply Now. now apply Update.
  - apply Parents. destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
    assert (Prior : chain md (call_machine root) (lc_callers l) s u ls) by (eapply higher_chain; [exact Chain|intros; symmetry; apply Local; lia]).
    assert (Eq : top_link (call_machine root) (call_machine root) = top_link (call_machine c) (call_machine c)) by (unfold top_link in *;now rewrite Thread).
    unfold SelectRetained.suspended_demands. rewrite <- Eq. replace (top_link (call_machine c) v) with (top_link (call_machine root) v) by (unfold top_link;now rewrite Thread).
    change (SelectRetained.suspended_demands w md root l v K ro).
    eapply SelectRetained.waiting_intro; [exact Chain|exact (here _ _ _ _ _ _ _ _ State)|].
    eapply SelectRetained.waiting_change; [exact Prior| |reflexivity|apply SelectRetained.same_rows|exact Meta|intros; apply Local; lia].
    apply (proj1 (proj2 (in_body w md c l u K ro (fun b => Point b None)))) in Waiting.
    destruct Waiting as (nodes & All & Prefix). destruct (lc_callers l) as [|x xs]; [inversion Count; constructor|].
    specialize (Prefix ltac:(discriminate) pl rc Plan Ctx).
    assert (Restored : chain md (call_machine root) (x::xs) s t ls) by (eapply higher_chain; [exact Prior|intros; now rewrite Same]).
    pose proof (suspended_prefix _ _ _ _ _ _ _ Restored Before) as Seen.
    rewrite Eq in Seen. unfold top_link in *. rewrite Same,(proj2 (proj2 (chain_bounds _ _ _ _ _ _ Prior))),Thread in Seen.
    assert (Move : forall ls tail head, linked_prefix t tail head ls -> linked_prefix u tail head ls).
    { induction ls0; intros tail head H; [exact H|]. simpl in *. rewrite Same in H. intuition. }
    apply Move in Seen.
    rewrite (SelectRetained.prefix_unique _ _ _ _ _ Seen Prefix (eq_trans (eq_sym (Forall2_length Count)) (Forall2_length (SelectRetained.waiting_all_temps _ _ _ _ _ _ _ _ All)))). exact All.
Qed.

Definition result_roots_by skip c root l u v s pl rc t live kept setup :=
  result_roots_access skip c root l u v s pl rc t live kept (BufferedAccess.prepared _ _ _ _ setup).

Lemma pointer_access c root l u v d s off pl rc t mid :
  let pm := lo_place lo (lf_fn (lc_frame l)) in
  SelectLocalState.live w md c l u -> In (d,P) (pm_temps pm) ->
  BufferedAccess.setup w md c root -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident_with [d] w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame w md outputs a root s l v -> pm_lower pm d = HSlot off ->
  frame rc s t -> slot_ok rc s t off -> bytes t = bytes u -> get_reg S64 RBP t = get_reg S64 RBP u ->
  local_bytes s u v -> bytes v = write_at S64 (bytes mid) (at_slot s off) (get_reg S64 RCX u) -> mapped v = mapped u ->
  SelectRuntime.origin_links w rt -> program_ok md ge -> In (IFunc (lf_fn (lc_frame l))) md ->
  (forall e, (e mod 8 = 0)%Z -> pm_home pm d <> HSlot e -> contents s mid e = contents s t e) ->
  (forall e, (e mod 8 = 0)%Z -> (forall n, slot (rc_cx rc) (KTmp n) <> Some e) -> contents s mid e = contents s t e) ->
  (forall n x k e, read_temp pm (lf_store (lc_frame l)) n P = Some (WPtr (mkPtr x k)) ->
    pm_lower pm n = HSlot e -> (e mod 8 = 0)%Z -> contents s mid e = contents s t e) ->
  SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v.
Proof.
  intros pm Live Temp Ready Frame Empty Roots Plan Ctx State Dest Before Slot Same BP Local Bytes Map Origins Program Fn AwayHome Payload Other.
  refine (result_roots_access [d] _ _ _ _ _ _ _ _ _ Live _ Ready Frame Empty Roots Plan Ctx State Before Same Local Map Origins Program Fn _ _).
  { intro Has. split; [exact BP|].
    intros i Good Free _. assert (Eq : pm = allocated_placement (lf_fn (lc_frame l)) pl rc).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    rewrite <- Eq in Free. specialize (Free d P Temp).
    assert (Ne : i <> off) by (intros ->; apply Free; right; auto).
    pose proof (spill_other s mid off (get_reg S64 RCX u) i Ne (slot_align _ _ _ _ Good) (slot_align _ _ _ _ Slot)) as Kept.
    rewrite (AwayHome i (slot_align _ _ _ _ Good) ltac:(intro E; apply Free; left; auto)) in Kept.
    unfold contents in Kept |- *. cbn [set_bytes bytes] in Kept. now rewrite Bytes,Kept,Same. }
  { intros K ro Meta [_ [ptr [_ Root]]] e Al Away Old. unfold contents. rewrite Bytes.
    eapply SelectMapKeep.classified_more with (K:=K) (m:=lc_mem l); [exact Meta| |auto|].
    - intros x obj Keep At. split; [exact Keep|now exists obj].
    - destruct (Z.eq_dec e off) as [->|Ne].
      + rewrite read_write_at_same. unfold get_reg in *. rewrite wrap_wrap. exact (classify_home _ _ _ _ _ _ _ Root).
      + pose proof (spill_other s mid off (get_reg S64 RCX u) e Ne Al (slot_align _ _ _ _ Slot)) as Kept.
        rewrite (Payload e Al (fun n => Away (KTmp n) (or_intror (ex_intro _ n eq_refl)))) in Kept. unfold contents in Kept. cbn [set_bytes bytes] in Kept. now rewrite Kept,Same. }
  intros K ro Meta [Old [[addr cap] [Value Root]]] n [x k] Class Need _ Read e Low.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & A & B & Body). rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  change (pm_lower pm n = HSlot e) in Low.
  rewrite (proj1 (body_frame _ _ _ _ _ Body)). unfold SelectRuntime.word_at. rewrite Bytes.
  destruct (Z.eq_dec e off) as [->|Ne].
  - pose proof (LocatedLive.lower_read pm _ n x k Read) as N.
    pose proof (LocatedLive.lower_read pm _ d addr cap Value) as D. rewrite Low in N. rewrite Dest in D.
    rewrite D in N. injection N as <-. unfold at_slot. rewrite read_write_at_same.
    unfold get_reg in *. rewrite wrap_wrap. eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
  - specialize (Old n (mkPtr x k) Class Need ltac:(intros [->|[]]; congruence) Read e Low).
    assert (Member : In (n,P) (pm_temps pm)) by (unfold pm,lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
    destruct (body_homes _ _ _ _ _ Body n P (HSlot e) Member (or_intror (conj eq_refl (eq_sym Low)))) as (_ & _ & Align & _).
    rewrite <- BP,(proj1 Before) in Old. rewrite read_write_at_apart.
    + specialize (Other n x k e Read Low Align). unfold contents,at_slot in Other. rewrite Other,Same.
      eapply SelectRetained.home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta].
    + pose proof (slot_align _ _ _ _ Slot). unfold at_slot. cbn. pose proof (Z.div_mod e 8 ltac:(lia)). pose proof (Z.div_mod off 8 ltac:(lia)). lia.
Qed.
Definition adapter_pointer_roots c root l u v d s off pl rc t mid live temp setup :=
  pointer_access c root l u v d s off pl rc t mid live temp (BufferedAccess.prepared _ _ _ _ setup).


Lemma numeric_access c root l u s pl rc t v :
  SelectLocalState.live w md c l u -> SelectLocalKeep.local_words rc (allocated_placement (lf_fn (lc_frame l)) pl rc) s u v ->
  BufferedAccess.setup w md c root -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame w md outputs a root s l v -> frame rc s t -> local_bytes s u v ->
  bytes t = bytes u -> mapped v = mapped u -> get_reg S64 RBP t = get_reg S64 RBP u ->
  SelectRuntime.origin_links w rt -> program_ok md ge -> In (IFunc (lf_fn (lc_frame l))) md ->
  keeps_bounds rc s (lf_store (lc_frame l)) u v ->
  SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v.
Proof.
  intros Live Kept Ready Frame Empty Roots Plan Ctx Write Before Local Bytes Map BP Origins Program Fn Stable.
  refine (result_roots_access [] _ _ _ _ _ _ _ _ _ Live (fun _ => conj BP Kept) Ready Frame Empty Roots Plan Ctx Write Before Bytes Local Map Origins Program Fn _ _).
  - intros K ro Meta _ i Al Away Old.
    rewrite (Stable i Al (or_introl (fun n => Away (KTmp n) (or_intror (ex_intro _ n eq_refl))))).
    eapply SelectMapKeep.classified_more; [exact Meta| |intros k0 i0 h0; exact h0|exact Old].
    intros x obj Keep At. split; [exact Keep|now exists obj].
  - intros K ro Meta [Old _] name [x k] Class Need Not Read off Low.
    apply (proj1 (proj1 (in_body w md c l u K ro (fun b => proj2 (proj2 (proj2 Frame)) b None)))) in Old.
    destruct (here _ _ _ _ _ _ _ _ Write) as (p & q & A & B & Body). rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
    assert (Member : In (name,P) (pm_temps (lo_place lo (lf_fn (lc_frame l))))) by
      (unfold lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
    destruct (body_homes _ _ _ _ _ Body name P (HSlot off) Member (or_intror (conj eq_refl (eq_sym Low)))) as (_ & _ & Al & _).
    specialize (Old name (mkPtr x k) Class Need Not Read off Low).
    rewrite <- BP,(proj1 Before) in Old.
    rewrite (proj1 (body_frame _ _ _ _ _ Body)). unfold SelectRuntime.word_at.
    assert (Cell : lf_store (lc_frame l) (HSlot off) = CCap k).
    { rewrite <- Low. exact (LocatedLive.lower_read _ _ name x k Read). }
    pose proof (Stable off Al (or_intror (ex_intro _ k Cell))) as Same.
    unfold contents,at_slot in Same. rewrite Same.
    eapply SelectRetained.home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta].
Qed.

Definition numeric_roots c root l u s pl rc t v live kept setup :=
  numeric_access c root l u s pl rc t v live kept (BufferedAccess.prepared _ _ _ _ setup).

Lemma scalar_access c root l u s pl rc t e v z :
  SelectLocalState.live w md c l u ->
  BufferedAccess.setup w md c root -> frame_ready l -> SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  SelectRetained.resident w md c l u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc ->
  active_frame w md outputs a root s l v -> frame rc s t -> slot_ok rc s t e ->
  (forall cap, lf_store (lc_frame l) (HSlot e) <> CCap cap) ->
  bytes t = bytes u -> mapped v = mapped u -> get_reg S64 RBP t = get_reg S64 RBP u ->
  bytes v = write_at S64 (bytes t) (at_slot s e) z ->
  SelectRuntime.origin_links w rt -> program_ok md ge -> In (IFunc (lf_fn (lc_frame l))) md ->
  (exists n k, slot (rc_cx rc) (KTmp n) = Some e /\ In (n,k) (pm_temps (lo_place lo (lf_fn (lc_frame l)))) /\
     pm_home (lo_place lo (lf_fn (lc_frame l))) n = HSlot e) ->
  SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v.
Proof.
  intros Live Ready Frame Empty Roots Plan Ctx Write Before Good Cell Bytes Map BP Stored Origins Program Fn (n & kind & Slot & Temp & Home).
  refine (numeric_access _ _ _ _ _ _ _ _ _ Live _ Ready Frame Empty Roots Plan Ctx Write Before _ Bytes Map BP Origins Program Fn _).
  - intros i Safe Free _. unfold lo,layout_of in Temp,Home. cbn [allocated_layout lo_place] in Temp,Home.
    unfold function_placement in Temp,Home. rewrite Plan,Ctx in Temp,Home.
    assert (Ne : i <> e) by (intros ->; apply (Free n kind Temp); left; auto).
    pose proof (spill_other s t e z i Ne (slot_align _ _ _ _ Safe) (slot_align _ _ _ _ Good)) as Kept.
    unfold contents in Kept |- *. cbn [set_bytes bytes] in Kept. now rewrite Stored,Kept,Bytes.
  - intros p Away. rewrite Stored, <- Bytes. apply (private_slot _ _ _ _ z Good Before).
    unfold top_link. now rewrite Bytes.
  - intros i Al Away. assert (Ne : i <> e).
    { intros ->. destruct Away as [Free|[k Eq]]; [exact (Free n Slot)|exact (Cell k Eq)]. }
    pose proof (spill_other s t e z i Ne Al (slot_align _ _ _ _ Good)) as Kept.
    unfold contents in Kept |- *. cbn [set_bytes bytes] in Kept. now rewrite Stored,Kept,Bytes.
Qed.
Definition adapter_scalar_roots c root l u s pl rc t e v z live setup :=
  scalar_access c root l u s pl rc t e v z live (BufferedAccess.prepared _ _ _ _ setup).
End File.

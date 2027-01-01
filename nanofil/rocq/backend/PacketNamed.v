(** A named variadic call must leave room for the provider's local
    objects. If the provider can reach an allocation, the link checker
    rules out local objects in every function in the caller's file. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine Steps.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts Located.
From Backend Require DirectManifest NextChoice Push BufferedOrigin BufferedEvent UniqueCheck NativeEntry
  SelectReturn Joint LibraryOffer JointInvariant JointFamilies JointPolicy PacketDriver BufferEntry SelectLibrary
  DirectGrants LocalRoot LiveReturn SelectBank SelectLocalSpace.
From Backend Require PacketStep PacketStatic MarkRoute SelectIndirectLink SelectCrossProtect SelectFramedSafety PacketRoot LinkedIR.
From Backend Require CallerCut SendCut LocalExclude PushPlan ColdRequest.
From Backend Require ChosenCall JointPacketReceipt LinkedExact LinkedPacket.
Import ListNotations.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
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
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Hypothesis Gates : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide mark start first.
Hypothesis Return : JointFamilies.PReturn (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.

Section BeforeCursor.
Context {loader : option ColdRequest.snapshot}.
Hypothesis Early : SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide mark start first.

Lemma reserve_from (Laws : forall i, view_laws files V i) j :
  needs files L j -> 2^47 <= fst (local_space (shared_world V)) /\ stable (shared_world V).
Proof.
  induction 1 as [i f M Has|i j E N IH]; [|exact IH].
  destruct (Laws i) as [High Stable]. exact (conj (High (ex_intro _ f (conj M Has))) (Stable (ex_intro _ f (conj M Has)))).
Qed.
Lemma reserve_with j : needs files L j -> 2^47 <= fst (local_space (shared_world V)) /\ stable (shared_world V).
Proof. destruct Early as (_ & _ & _ & _ & Laws & _). exact (reserve_from Laws j). Qed.

(** We pass the free space to the provider at the checked continuation.
    When the provider returns, its receipt lets us restore the caller. *)
Variable evidence : @SendCut.evidence count.
Variable E : OpenIR.effect.
Hypothesis Erase : LinkedIR.includes E (LinkedIR.E_link_roots extra L).
Hypothesis Ordinary : SendCut.ordinary_by raw V providers E evidence.
Hypothesis Report : JointFamilies.packet_return_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first E.
Theorem offer_chosen (chosen : bool) : forall i D c how j q r l site b xs p u F thread d,
  let A := files i in let w := active_world V i D in
  let B := files j in let m := lc_mem l in let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  JointFamilies.PacketRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  ChosenCall.sent extra chosen raw V providers i how c site xs m ->
  BufferedOrigin.generic_ask w (program A) (addr A) (table A) c how site b xs m p u F thread d ->
  getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
  unique_line files locate i (S p) ->
  ChosenCall.offer_with (extra:=extra) (loader:=loader) chosen raw locate units relocate V providers start first evidence i D j q how c p SelectIndirectLink.generic_line u
    (fun t => SelectCrossProtect.slots_at (BufferedOrigin.lender c) t /\ exists o z,
      PacketRoot.packet_delivery E (fun K => SelectFramedSafety.returned_slots (rebind w d) F child t K z)
        F (rebind w d) (env B) child k t o z /\ Joint.receipt_by raw V providers E i D l site xs o z).
Proof.
  intros i D c how j q r l site b xs p u F thread d A w B m k child PushChild Cut Sent Ask Get Def Route Unique
    log rest v Cross Line Why Entry Prefix.
  pose proof Early as (Built & _ & Envs & Targets & _ & Scan & _ & Pass & Routed & Load & _).
  pose proof Ask as (_ & Miss & Member & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [(_ & _ & Base & _ & Less & _) _] & Enter & _).
  destruct (PacketStatic.recover raw locate units relocate V providers library provide mark Pass Scan Built Load
    i j r site b q Miss Member Get Route) as (sig & _ & _ & _ & External & _).
  destruct (SendCut.live_with (extra:=extra) raw V providers i locate units relocate start first D c _ l site xs
    (SendCut.named_image_with raw V providers _ _ _ _ _ _ _ _ Early) Entry Cut External)
    as (Globals & Clear & Saved).
  assert (Account : child_account files V L first extra j child BufferedOrigin.ordinary).
  { apply child_facts. split; [|destruct Saved; assumption].
    pose proof Entry as (_ & Parent & _ & _ & _ & _ & Frame & _).
    apply LocalRoot.entry.
    - pose proof (proj1 (proj2 (proj2 Route))) as Find. pose proof (find_fn_in _ _ _ Find) as InB.
      change (In (IFunc (callee b)) (ge_module (env (files j)))) in InB.
      unfold files,owner in InB. rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built j)))))) in InB. exact InB.
    - destruct Enter as (_ & Low & Align & _ & Lim & TLS & _). rewrite Base in Lim,TLS.
      exact (DirectGrants.down _ _ _ Frame Lim TLS Low Less Align).
    - exact Globals.
    - intro Need. assert (Edge : body_edge files L i j).
      { destruct Member as (g & blk & M & InB & Call). exists g,blk,(site_name site),(callee b).
        split; [exact M|]. split; [exact InB|]. split; [exists (site_result site),(site_args site); now left|exact (proj1 Route)]. }
      pose proof (later files L i j Edge Need) as Here.
      destruct Saved as [Bank _ Sources _]. destruct (Sources Here) as (_ & _ & Ids & (_ & Aux & Args) & _).
      split; [|exact (conj (conj (Ids j) (conj Aux Args)) Ids)].
      pose proof (Clear (MarkRoute.predecessor raw locate units relocate V providers library provide mark (JointFamilies.dyn arms) (JointFamilies.local arms) Routed (proj1 Pass) Scan Built i j Edge Need)) as Empty.
      change (SelectBank.spare (shared_world V) c (LiveReturn.waiting l) m) in Bank. rewrite Empty in Bank.
      destruct (reserve_with j Need) as [High Stable].
      pose proof (proj1 (proj2 Parent Here)) as Before.
      change (SelectLocalSpace.room (local_space (shared_world V)) (call_memory c) (bound files first)) in Before.
      change (SelectLocalSpace.room (local_space (shared_world V)) m (bound files first)).
      specialize (Bank High Stable _ _ (Z.le_refl _) (LocalRoot.positive files first)).
      destruct (local_space (shared_world V)) as [lo hi]. cbn [fst snd] in Bank.
      destruct (Bank Before) as (Pos & Mod & End & Fit & Free).
      split; [exact Pos|]. split; [exact Mod|]. split; [exact End|]. split; [exact Fit|].
      intros x Range a obj At Life. destruct (Free x Range a obj At Life) as [[]|Ok]. exact Ok. }
  destruct (PushChild log p u j q v rest site b xs m F thread d r Cross Why Entry Ask Get Def Route Unique Account) as (_ & _ & Next & Child).
  do 5 eexists. split; [exact Next|]. apply ChosenCall.keep.
  { intro Keep. right. split; [reflexivity|].
    destruct Ask as (Row & _ & (f & block & InF & InB & I) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [_ Cells] & _).
    destruct (JointPacketReceipt.remote (arms:=arms) raw locate units relocate V providers library provide mark Built Pass
      i site b f block _ (proj1 Route) Row Miss Scan InF InB I) as (_ & Shape & tag & Code).
    unfold NextChoice.shape,NextChoice.allowed in Shape. rewrite !andb_true_iff in Shape.
    destruct Shape as [[[[[[_ _] Pre] _] _] _] _].
    destruct (NextChoice.prefix_sound _ _ Pre) as [Ret [[Len _] [Same _]]].
    unfold buffer_args in Len. rewrite length_map in Len.
    exists site,xs,(firstn (List.length (fn_params (callee b))) xs),None.
    split; [exact (Sent Keep)|]. split; [exact (proj1 Route)|]. split.
    - exact (LinkedExact.converted _ _ _ _ _ Len (LinkedExact.equal_result _ _ _ Ret Code)
        (LinkedPacket.wire _ _ _ _ _ _ _ Same Cells)).
    - change (packet_frame (callee b) (firstn (List.length (fn_params (callee b))) xs,xs) = call_frame (callee b) xs).
      unfold call_frame,packet_frame. rewrite length_firstn. destruct (List.length xs <? List.length (fn_params (callee b)))%nat eqn:H.
      + apply Nat.ltb_lt in H. rewrite Nat.min_r by lia. apply Nat.ltb_lt in H. now rewrite H.
      + apply Nat.ltb_ge in H. rewrite Nat.min_l by lia. now rewrite Nat.ltb_irrefl,firstn_firstn,Nat.min_id. }
  intros t _ Actual Full _.
  assert (Event : SelectLibrary.generic_ask (active_world V i D) (program (files i)) (addr (files i)) (table (files i)) c site b xs m p u F thread d \/
    (BufferedOrigin.buffered c = true /\ BufferedOrigin.generic_ask (active_world V i D) (program (files i)) (addr (files i)) (table (files i)) c how site b xs m p u F thread d)).
  { destruct (BufferedOrigin.buffered c) eqn:Buf; [now right|]. left.
    pose proof (LocalExclude.ordinary _ _ _ _ (proj1 (proj1 (proj2 (proj2 Entry)))) Buf) as Eq. subst how.
    now apply BufferedOrigin.generic_ask_fixed in Ask. }
  destruct (Report i D c _ j q p u site b xs m F thread d r t Envs Scan Entry Child Get Def Route Event (Ordinary _ _ _ _ _ _ Actual) Full)
    as (Slots & o & z & Delivery & Accepted & Paid).
  split; [exact Slots|]. exists o,z. split; [exact Delivery|]. split; [exact Accepted|].
  exact (proj2 (Pop i D c l site xs o z Saved (conj (Erase _ _ _ _ _ _ (proj1 Accepted)) (proj2 Accepted)) Paid)).
Qed.
Definition offer_with i D c how j q r l site b xs p u F thread d Child Cut :=
  offer_chosen false i D c how j q r l site b xs p u F thread d Child Cut ltac:(intros; discriminate).
End BeforeCursor.
Definition reserve_named := @reserve_with None.
Definition offer_by := @offer_with None.

Lemma reserve_before (Early : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide mark start first) j :
  needs files L j -> 2^47 <= fst (local_space (shared_world V)) /\ stable (shared_world V).
Proof. exact (reserve_named (SendCut.named_before (extra:=extra) (arms:=arms) raw V providers _ _ _ _ _ _ _ _ Early) j). Qed.
Lemma reserve j : needs files L j -> 2^47 <= fst (local_space (shared_world V)) /\ stable (shared_world V).
Proof. exact (reserve_before (JointFamilies.before_rows arms _ _ _ _ _ _ _ _ _ _ _ Gates) j). Qed.
Theorem offer : forall i D c how j q r l site b xs p u F thread d,
  let A := files i in let w := active_world V i D in
  let B := files j in let m := lc_mem l in let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  BufferedOrigin.generic_ask w (program A) (addr A) (table A) c how site b xs m p u F thread d ->
  getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
  unique_line files locate i (S p) ->
  JointInvariant.offer (extra:=extra) raw locate units relocate V providers start first i D j q how c p SelectIndirectLink.generic_line u
    (fun t => SelectCrossProtect.slots_at (BufferedOrigin.lender c) t /\ exists o z,
      PacketRoot.packet_delivery (LinkedIR.E_link_roots extra L) (fun K => SelectFramedSafety.returned_slots (rebind w d) F child t K z)
        F (rebind w d) (env B) child k t o z /\ Joint.receipt (extra:=extra) raw V providers i D l site xs o z).
Proof.
  intros i D c how j q r l site b xs p u F thread d.
  exact (offer_by (SendCut.named_before (extra:=extra) (arms:=arms) raw V providers _ _ _ _ _ _ _ _ (JointFamilies.before_rows arms _ _ _ _ _ _ _ _ _ _ _ Gates))
    (PushPlan.actual (extra:=extra) raw V providers) _ (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ proof => proof eq_refl) Return i D c how j q r l site b xs p u F thread d
    (PacketStep.push (extra:=extra) raw locate units relocate V providers library provide mark start first Gates i D c how)).
Qed.

Corollary named : JointFamilies.Named (extra:=extra) raw locate units relocate V providers start first.
Proof.
  intros i D c how j q r l site b xs p u F thread d B m k child Cut.
  exact (offer i D c how j q r l site b xs p u F thread d (CallerCut.forget (extra:=extra) _ _ _ _ _ _ _ _ _ _ Cut)).
Qed.
End Image.
End PrivateRoots.

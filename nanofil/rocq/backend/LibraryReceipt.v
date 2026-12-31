(** The callee and the caller must agree on which return took place.
    The callee supplies one memory after releasing its local objects.
    We use that memory both to recover the saved [[root]] words and
    to advance the caller's IR. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import SelectFootprint Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectMoves SelectResult
  SelectRetained SelectProjection SelectInvoke OpenIR OpenLocated OpenReplay SelectImportRoots SelectThunkExit
  SelectImportFrame SelectImport SelectImportEntry SelectImportResume SelectImportResult SelectReservation SelectRelease SelectImportPacket SelectImportLane.
From Backend Require SelectRuntime SelectFramed SelectContext SelectFramedSafety SelectRebind SelectMapChain SelectMapOuter SelectMapLocal SelectStubRoots SelectAuxDelivery.
From Backend Require SelectLocalState SelectLocalPrefix SelectLibraryRoom SelectLibraryLocals InitialCaps SelectBank.
Import ListNotations.
Local Open Scope Z_scope.

(** The caller reclaims its packet before it tests the exception flag.
    The addition changes only the stack pointer and flags, so the
    result still describes the same IR step. *)
From Backend Require PrivateHeap.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition back_at (receipt : Memory.mem -> Prop) {allow_locals : bool} {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c parent rc dest pop resume l site t :=
  let lo := layout_of md in
  fragment result a c ge lo (fun dst here v => dst = None /\ here = l /\ exists m, receipt m /\
    (balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) -> balance w allow_locals c (lc_frame l) (lc_callers l) m) /\
    exists st, let next := resume_at l site m st in
    open_lstep OutsideStep ge lo l next /\ open_reached LinkedIR.E_boundary md ge c next /\ open_replay LinkedIR.E_boundary md ge c next /\
    frame_ready next /\ fragment result a c ge lo (resumed w md os a c parent next)
      (rfast_result rc Registers (channels_of dest)) (resume + length (release pop))%nat next v)
    (release pop) resume l t.

(** An older link survives both calls. The first prefix lets us find
    it in the child's chain, and the child returns both words intact. *)
Lemma older_holds w md c inner cs ls link v K ro arrays m' K' ro' arrays' (loan : Z -> Prop) :
  let s := call_machine c in let t := call_machine inner in
  let D := SelectStubRoots.snapshot md cs (link::ls) c inner (SelectRuntime.registered_frame w) loan K in
  SelectRuntime.ready w md c -> stack t <= stack s -> SelectRuntime.metadata_kept w s t ->
  holds (SelectRuntime.registered_frame w) w c (call_memory inner) t K ro arrays ->
  linked_prefix t (SelectRuntime.top s) (SelectRuntime.top t) (link::ls) ->
  holds D (SelectRuntime.rebind w D) inner m' v K' ro' arrays' ->
  holds (SelectRuntime.registered_frame w) w c m' v K' ro' arrays'.
Proof.
  intros s t D Ready Low Meta [Old _ _ Links Held _ Handles] [Eq [NZ Tail]] [Bytes Slots Space Survive Returned Rows ReturnedH].
  destruct (SelectRuntime.initial_call _ _ _ Ready) as [[_ (spec & u & _ & _ & _ & _ &
    (_ & (InitialK & _ & _ & _ & Roots & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pins & HPins & _) & _) & _)] _].
  assert (Lift : forall i, SelectRuntime.frozen (SelectRuntime.private (SelectRuntime.registered_frame w)) s (Values.addr i) ->
    SelectRuntime.frozen (SelectRuntime.private D) t (Values.addr i)).
  { intros i Word. change (SelectRuntime.top t = link) in Eq. subst link.
    pose proof (proj2 (frozen_source _ _ _ _ _ (SelectRuntime.saved_origin t) _ i Roots Meta Links Old
      (surviving_chain _ _ _ _ _ Links NZ Tail) Word) eq_refl) as (p & o & L & j & Item).
    exists p,o. split; [exact L|]. exists j. destruct Item as [(I & Span & Read)|A]; [left|now right].
    split; [exact I|]. split; [intros x X; left; now apply Span|exact Read]. }
  constructor.
  - intros x X. destruct (Old x X) as [A B], (Bytes x (or_introl X)) as [C E].
    exact (conj (eq_trans C A) (eq_trans E B)).
  - intros p cap Root. exact (Slots p cap (or_introl Root)).
  - intros x X. exact (Space x (or_introl X)).
  - intros p o Frame. change (SelectRuntime.top t = link) in Eq. subst link.
    pose proof (surviving_chain _ _ _ (SelectRuntime.saved_origin t) _ Links NZ Tail p o Frame) as Seen.
    destruct (Survive _ _ Seen) as (A & B & After), (Links _ _ Frame) as (C & E & Before).
    split; [exact (eq_trans A C)|]. split; [exact (eq_trans B E)|]. intros q Q.
    destruct (proj2 (SelectMapChain.initial_shape _ _ _ Ready) _ _ Frame) as (_ & _ & _ & _ & _ & _ & List & _).
    destruct (Before q Q) as [W M], (After q (surviving_storage w s t p o q (stack t+8) Links Meta Frame List ltac:(lia) Q)) as [W' M'].
    exact (conj (eq_trans W' W) (eq_trans M' M)).
  - intros i Pin. apply Returned. split; [exact (Lift i (proj1 (Pins i Pin)))|exact (Held i Pin)].
  - intros b Row. exact (Rows b (or_introl Row)).
  - intros k i Pin. apply ReturnedH. split; [exact (Lift i (proj1 (HPins k i Pin)))|exact (Handles k i Pin)].
Qed.

Definition rows allow md ge l site xs :=
  (forall b, saved_row (lc_callers l) b -> InitialCaps.sources_ok ge (map WPtr extra ++ xs) (lc_mem l)) /\
  (local_objects (lf_fn (lc_frame l)) <> [] -> allow = true /\ InitialCaps.sources_ok ge (map WPtr extra ++ xs) (lc_mem l) /\
    (SelectLocalPrefix.declarations (site_rest site) <> [] -> SelectLibraryRoom.nesting md = true)).

(** A library routine and a compiled function restore the same registers
    and stack links. Each must separately account for the caller's local
    objects, the rows in older frames and the space for future allocations. *)
Lemma restore_scoped {allow_locals : bool} {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c l site b xs o m u entry parent before
    pl rc ls K ro arrays dest k pc v y (loan : Z -> Prop) K' ro' arrays' :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place (layout_of md) f in
  let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := import_context md c l site b k child links K ro arrays in
  let pop := import_pop (site_args site) in
  let D := SelectStubRoots.snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) loan K in
  let W := SelectRuntime.rebind w D in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> SelectLocalState.live w md c l before ->
  SelectLibraryLocals.scoped (lc_callers l) (lc_mem l) m ->
  (local_objects f <> [] -> SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) m) ->
  (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low n,
    fst (SelectRuntime.local_space w) <= low -> SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) (lc_mem l) n ->
    SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) m n) ->
  external_site ge (config_of (layout_of md) l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> home_of pm rc dest ->
  site_result site = binding_of rc dest ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc -> 0 <= pop <= stack_slack - 16 ->
  thunk_saves entry child -> tls child = tls base -> top_link base child = top_link entry entry ->
  chain md base (waiting_calls l site) entry child links -> SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  retained_on w md c l child K ro arrays -> SelectRuntime.origin_links w rt ->
  (forall x, stack entry - 24 <= x < stack base + 8 -> ~ loan x) ->
  SelectFramedSafety.valid_context w F inner ->
  bytes y = bytes v -> mapped y = mapped v -> get_reg S64 RBP y = get_reg S64 RBP child ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) y = get_reg S64 (home_register r) child) ->
  top_link child v = top_link child child -> callers_linked W base child v ->
  caller_registers m y K' ro' (type_of rc dest) k o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower W K' m ro' y (get_reg S64 RCX y) (ptr_cap p)) ->
  SelectContext.retained W base m v K' ro' arrays' -> SelectRuntime.lock_state W (bytes v) (tls base) = SelectRuntime.released ->
  backed c v -> SelectRuntime.word_at v (tls base) = limit base ->
  SelectFramedSafety.returned_slots W F inner v K' m -> holds D W inner m v K' ro' arrays' ->
  (balance w allow_locals c lf (lc_callers l) (lc_mem l) -> balance w allow_locals c lf (lc_callers l) m) ->
  forall receipt : Memory.mem -> Prop, receipt m ->
  saved_words entry y /\ back_at receipt (allow_locals:=allow_locals) (result:=result) w md os a ge c parent rc dest pop pc l site (unwind entry y).
Proof.
  intros base lf f pm inner child links F pop D W Program Ready Reach Replay Control Live Keeps Local PendingRoom Site Args Safe Plan Ctx Framed NZ Home Res
    State Map Suspended SP Room Saves TLS Head Chain (PriorChain & Waiting & Images) Prior Origins Away Context BY MY BP Regs Top
    Child Words Root Heap Lock Back Limit [[Shape Slots] More] Held Reserve receipt Paid.
  pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. rewrite <- Head in Prefix.
  replace (top_link base child) with (top_link child child) in Prefix by (unfold top_link; now rewrite TLS).
  pose proof Saves as (_ & Low & _). pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as Hi.
  pose proof (older_holds w md c inner (waiting_calls l site) ls (frame_link rc parent) v K _ _ _ _ _ _
    loan Ready ltac:(change (stack child <= stack base); lia) (metadata_at _ _ _ _ _ _ _ _ Prior)
    (outside_at _ _ _ _ _ _ _ _ Prior) Prefix Held) as Old.
  destruct Held as [Private Typed _ Survive _ Rows]. fold child in BP,Regs,Top,Child,Private.
  assert (Scan : SelectMap.mapped_slots w base K' m v).
  { split.
    2: { split; [exact Slots|]. refine (SelectAuxDelivery.resume_arrays w base child K (lc_mem l) v K' m _ TLS _ Survive
           (metadata_at _ _ _ _ _ _ _ _ Prior) (SelectContext.metadata_intact _ _ _ _ _ _ _ Heap) (proj2 (proj2 (proj2 Context))) _ More).
         - fold base in Hi. lia.
         - unfold top_link in Top |- *. now rewrite TLS in Top. }
    refine (SelectMapOuter.returned_outer w base child v (frame_link rc parent) ls (SelectMapChain.initial_shape _ _ _ Ready)
      (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Prior)) Prefix Survive _
      (SelectContext.metadata_intact _ _ _ _ _ _ _ Heap) Shape).
    unfold top_link in Top |- *. rewrite TLS in Top at 1. exact Top. }
  assert (Same : forall x, stack entry - 24 <= x < stack base + 8 -> bytes v x = bytes child x /\ mapped v x = mapped child x).
  { intros x X. apply Private. right. split; [change (stack child + 8 <= x < stack base + 8); lia|now apply Away]. }
  split; [apply (saved_after _ _ _ Saves BP); intros; rewrite BY,MY; apply Same; lia|].
  unfold back_at. match goal with |- fragment _ _ _ _ _ ?post _ _ _ _ => set (done := post) end.
  rewrite <- (app_nil_r (release pop)).
  apply release_step; [exact Room|]. intro h. split; [reflexivity|]. split; [reflexivity|].
  set (t := released pop h (unwind entry y)).
  destruct (unwind_saved _ _ _ Saves Regs) as (Base & Kept & Stack).
  assert (Floor : 0 <= get_reg S64 RBP entry - depth rc < size_modulus S64).
  { destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
    change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
    pose proof Suspended as (_ & _ & _ & _ & _ & _ & _ & Base' & _).
    destruct (body_frame _ _ _ _ _ Body) as (Frame & At & _).
    rewrite Base',Frame. unfold at_slot in At. rewrite <- At. apply get_reg_range. }
  pose proof (released_floor _ h _ _ _ (proj1 Room) Stack SP Floor) as Finished. fold t in Finished.
  assert (Image : bytes t = bytes v /\ mapped t = mapped v /\ forall r, r <> RSP -> get_reg S64 r t = get_reg S64 r (unwind entry y)).
  { unfold t. rewrite released_bytes,released_map. split; [exact BY|]. split; [exact MY|]. intros. now apply released_reg. }
  destruct Image as (B & M & Read).
  assert (Frame : get_reg S64 RBP t = get_reg S64 RBP entry) by (now rewrite Read by discriminate).
  assert (Saved : forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) t = get_reg S64 (home_register r) entry).
  { intros r InR. rewrite Read by (destruct r; discriminate). now apply Kept. }
  assert (Bytes : forall x, stack entry + 8 <= x < stack base + 8 -> bytes t x = bytes entry x).
  { intros x X. rewrite B,(proj1 (Same x ltac:(lia))).
    exact (suspended_stack _ _ _ _ _ _ _ _ Chain x X). }
  pose proof Suspended as (Tail & _ & LowEntry & _ & _ & Thread & Link & _).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (High & _ & Thread').
  assert (Top' : top_link entry t = top_link entry entry).
  { unfold top_link in Top,Head |- *. rewrite B. rewrite TLS in Top. rewrite Thread,Thread' in Head |- *. exact (eq_trans Top Head). }
  assert (Change : private_change base v t) by (intros x _; now rewrite B,M).
  assert (Meta : SelectRuntime.metadata_kept w v t) by (intros x _; now rewrite B,M).
  assert (New : callers_linked w base child t) by (eapply keep_links; [exact Ready|exact Child|exact Change|intros; now rewrite B]).
  assert (Mapped : backed c t) by (unfold backed; now rewrite M).
  pose proof (restored_frame w md os a c l parent before ls pl rc entry child t State Map Mapped Plan Ctx Framed NZ Suspended
    ltac:(intros; apply Bytes; unfold base in *; lia) Frame Top' Saved ltac:(now rewrite Finished,Frame) New (eq_trans TLS (eq_sym Thread'))
    ltac:(unfold top_link in Head,Link |- *; rewrite Thread,Thread' in Head; rewrite Thread' in Link |- *; congruence)
    ltac:(unfold SelectRuntime.word_at; rewrite B; exact Limit)) as Restored.
  assert (Older : chain md base (lc_callers l) parent t ls) by (eapply chain_above; [exact Tail|intros; apply Bytes; lia]).
  assert (Size : waiting_all w md K' m ro' t (lc_callers l) ls).
  { refine (SelectLibraryLocals.restore_older_scoped _ _ _ _ _ _ _ _ _ _ _ _ _ child _
      (resume_frame_at site lf (lf_store lf),mkPending (site_result site) None) (frame_link rc parent) PriorChain Waiting _ _ _ _ _).
    - intros x X. destruct (Images x X) as [A C], (SelectContext.metadata_intact _ _ _ _ _ _ _ Heap x X) as [E G].
      rewrite B,M. exact (conj (eq_trans E (eq_sym A)) (eq_trans G (eq_sym C))).
    - intros x X. rewrite Bytes by (fold base in X; lia). apply (proj1 (proj2 (proj2 (proj2 Suspended)))).
      destruct (here _ _ _ _ _ _ _ _ State) as (p & q & A & C & Body).
      change (Abi.lower_function (Abi.module_symbols md) f = Some p) in A. rewrite Plan in A. injection A as <-.
      change (allocated_context (Abi.module_symbols md) f pl = Some q) in C. rewrite Ctx in C. injection C as <-.
      destruct Suspended as (_ & _ & _ & _ & Bounds & _). pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ Body) Bounds). fold base in X. lia.
    - intros x cap Slot. unfold SelectRuntime.word_at. rewrite B.
      eapply home_change; [exact (Typed x cap (or_intror Slot))|reflexivity|auto|auto|auto|exact Meta].
    - intros d H. exact (Rows d (or_intror H)).
    - exact Keeps. }
  exists m. split; [exact Paid|]. split; [exact Reserve|].
  refine (resume_import w md os a ge c l site xs o m t child parent pl rc ls K' ro' arrays' dest k _ Program Ready Reach Replay
    Control _ (or_introl Site) Args Safe Plan Ctx Framed Home Res Restored Mapped Older Size _ _ Origins
    (SelectMapLocal.same_words _ _ _ _ _ _ B M Scan) ltac:(rewrite B; exact Lock) _ _).
  - intro st. refine (SelectLibraryLocals.restore_locals_scoped w md os rt a c l site parent before t m st pl rc ls child K' ro'
      State (SelectImportRoots.direct_at _ _ (proj1 (proj2 Site))) Live Plan Ctx (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Restored)) _ _ _ _ _).
    + destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & C & Body).
      change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
      change (allocated_context (Abi.module_symbols md) f pl = Some r) in C. rewrite Ctx in C. injection C as <-.
      destruct (body_frame _ _ _ _ _ Body) as (_ & SP' & _). destruct Suspended as (_ & _ & _ & SameEntry & _).
      intros d [Range] _ _. apply read_at_agree. intros i I. change (0 <= i < 8) in I.
      unfold at_slot in *. rewrite Bytes by lia. apply SameEntry. lia.
    + exact Local.
    + exact PendingRoom.
    + intros x cap Slot. unfold SelectRuntime.word_at. rewrite B.
      eapply home_change; [exact (Typed x cap (or_intror Slot))|reflexivity|auto|auto|auto|exact Meta].
    + intros b' H. exact (Rows b' (or_intror H)).
  - intros x cap Slot. unfold SelectRuntime.word_at. rewrite B.
    eapply home_change; [exact (Typed x cap (or_intror (or_introl Slot)))|reflexivity|auto|auto|auto|exact Meta].
  - set (last := mkLConfig lf (lc_callers l) m (lc_fuel l)).
    assert (World : retained_on w md c last v K' ro' arrays').
    { destruct Heap as [Hist Locks Caches Storage Data Apart Shadows Info].
      constructor; [exact Hist|exact Locks|exact Caches|exact Storage|exact Data| | |exact Info|exact Old|].
      - exact (proj2 (SelectRebind.apart_same w _ _ _ _ _ _) Apart).
      - exact (proj2 (SelectRebind.rules_same w _ _ _ _ _ _) Shadows).
      - intros d D0. destruct (hidden_at _ _ _ _ _ _ _ _ Prior d D0) as [e F0]. exists e.
        assert (Ok : regions_ok (lc_mem l)) by exact (conj (proj1 Replay) (proj1 (proj2 Replay))).
        pose proof (proj2 Safe Ok) as Boundary.
        apply (proj1 (LinkedIR.lifetimes site (lc_mem l) o m Boundary) d _ F0). left. discriminate. }
    exists last. split; [reflexivity|exact (retained_change _ _ _ _ _ t _ _ _ Ready World M Change)].
  - destruct Words as [Words|[Width [Clear Value]]].
    2: { right. split; [exact Width|]. split; [now rewrite Read by discriminate|].
         rewrite Value. unfold t. now rewrite released_reg by discriminate. }
    left.
    destruct dest as [dest|p d|x z]; cbn [type_of] in Words |- *; [| |exact (False_rect _ Home)].
    2: { assert (X : xmm_bits t = xmm_bits y) by (unfold t,released; destruct (pop >? 0); reflexivity).
         destruct p,o as [[x| | ]| | | | | | | |]; try contradiction; cbn [FileCall.registers SelectLanes.floating];
           rewrite X,Read by discriminate; exact Words. }
    assert (Normal : exit_registers K' ro' m (Returned k) y o).
    { destruct dest as [[d|]|d]; cbn [result_type destination_type] in Words; try destruct (temp_is_w rc d); exact Words. }
    assert (After : exit_registers K' ro' m (Returned k) t o).
    { destruct o as [[x|p|q z]| | | | | | | |]; cbn [exit_registers]; repeat rewrite Read by discriminate; try exact Normal.
      destruct Normal as (Clear & Addr & _). split; [exact Clear|]. split; [exact Addr|].
      refine (proj1 (home_evidence w K' m ro' t (get_reg S64 RCX y) (ptr_cap p) _)).
      eapply home_change; [exact (Root p eq_refl)|reflexivity|auto|auto|auto|]. intros i _. now rewrite B,M,BY,MY. }
    destruct dest as [[d|]|d]; cbn [result_type destination_type]; try destruct (temp_is_w rc d); exact After.
  - intros p Eq. rewrite Read by discriminate. eapply home_change; [exact (Root p Eq)|reflexivity|auto|auto|auto|].
    intros i _. now rewrite B,M,BY,MY.
Qed.

(** A library effect preserves every hidden row. In particular it
    preserves those rows that the caller saved before this call. *)
Lemma restore_delivery {allow_locals : bool} {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c l site b xs o m u entry parent before
    pl rc ls K ro arrays dest k pc v y (loan : Z -> Prop) K' ro' arrays' :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place (layout_of md) f in
  let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := import_context md c l site b k child links K ro arrays in
  let pop := import_pop (site_args site) in
  let D := SelectStubRoots.snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) loan K in
  let W := SelectRuntime.rebind w D in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> SelectLocalState.live w md c l before ->
  (forall d, saved_row (lc_callers l) d -> keeps_rows K (lc_mem l) m) ->
  (local_objects f <> [] -> InitialCaps.sources_ok ge (map WPtr extra ++ xs) (lc_mem l) /\ (E_roots extra) ge site xs (lc_mem l) o m /\
    (SelectLocalPrefix.declarations (site_rest site) <> [] -> SelectLibraryRoom.nesting md = true)) ->
  external_site ge (config_of (layout_of md) l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> home_of pm rc dest ->
  site_result site = binding_of rc dest ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc -> 0 <= pop <= stack_slack - 16 ->
  thunk_saves entry child -> tls child = tls base -> top_link base child = top_link entry entry ->
  chain md base (waiting_calls l site) entry child links -> SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  retained_on w md c l child K ro arrays -> SelectRuntime.origin_links w rt ->
  (forall x, stack entry - 24 <= x < stack base + 8 -> ~ loan x) ->
  SelectFramedSafety.valid_context w F inner ->
  bytes y = bytes v -> mapped y = mapped v -> get_reg S64 RBP y = get_reg S64 RBP child ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) y = get_reg S64 (home_register r) child) ->
  top_link child v = top_link child child -> callers_linked W base child v ->
  caller_registers m y K' ro' (type_of rc dest) k o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower W K' m ro' y (get_reg S64 RCX y) (ptr_cap p)) ->
  SelectContext.retained W base m v K' ro' arrays' -> SelectRuntime.lock_state W (bytes v) (tls base) = SelectRuntime.released ->
  backed c v -> SelectRuntime.word_at v (tls base) = limit base ->
  SelectFramedSafety.returned_slots W F inner v K' m -> holds D W inner m v K' ro' arrays' ->
  (balance w allow_locals c lf (lc_callers l) (lc_mem l) -> balance w allow_locals c lf (lc_callers l) m) ->
  forall receipt : Memory.mem -> Prop, receipt m ->
  saved_words entry y /\ back_at receipt (allow_locals:=allow_locals) (result:=result) w md os a ge c parent rc dest pop pc l site (unwind entry y).
Proof.
  intros base lf f pm inner child links F pop D W Program Ready Reach Replay Control Live Keeps Local Site Args Safe Plan Ctx Framed NZ Home Res
    State Map Suspended SP Room Saves TLS Head Chain Frames.
  refine (restore_scoped (allow_locals:=allow_locals) (result:=result) (OutsideStep:=OutsideStep) w md os a ge c l site b xs o m u entry parent before
    pl rc ls K ro arrays dest k pc v y loan K' ro' arrays' Program Ready Reach Replay Control Live _ _ _ Site Args Safe Plan Ctx Framed NZ Home Res
    State Map Suspended SP Room Saves TLS Head Chain Frames).
  - destruct Frames as [PriorChain [Waiting Images]].
    exact (SelectLibraryLocals.scope_rows _ K _ _ (fun b H => proj1 (proj1 (SelectLibraryLocals.older_rows _ _ _ _ _ _ _ _ _ _ _ PriorChain Waiting) b H)) Keeps).
  - intro Has. destruct (Local Has) as (Sources & Effect & _).
    exact (SelectLibraryLocals.scope_rows _ (plain (fun _ => False)) _ _ (fun _ _ h => h) (fun _ _ =>
      SelectLibraryLocals.outside_rows _ _ _ _ _ _ _ Sources (conj (proj1 Replay) (proj1 (proj2 Replay))) (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Effect))).
  - intros Has Pending low n. destruct (Local Has) as (_ & Effect & Test).
    destruct Program as (Valid & Plain & Reads & Env).
    pose proof (proj1 (reached_ready _ _ _ _ _ Valid Plain Reads Env Ready Reach)) as Member.
    exact (SelectLibraryRoom.pending_room _ _ _ _ _ _ _ _ _ _ _ _ Ready Member Has (Test Pending) (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Effect)).
Qed.

Theorem resume_delivery {allow_locals : bool} {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c l site b xs o m u entry parent before
    pl rc ls K ro arrays dest k pc v y (loan : Z -> Prop) K' ro' arrays' :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place (layout_of md) f in
  let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := import_context md c l site b k child links K ro arrays in
  let pop := import_pop (site_args site) in
  let D := SelectStubRoots.snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) loan K in
  let W := SelectRuntime.rebind w D in
  program_ok md ge -> SelectRuntime.ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> SelectLocalState.live w md c l before ->
  rows allow_locals md ge l site xs -> (E_roots extra) ge site xs (lc_mem l) o m ->
  external_site ge (config_of (layout_of md) l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> home_of pm rc dest ->
  site_result site = binding_of rc dest ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc -> 0 <= pop <= stack_slack - 16 ->
  thunk_saves entry child -> tls child = tls base -> top_link base child = top_link entry entry ->
  chain md base (waiting_calls l site) entry child links -> SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  retained_on w md c l child K ro arrays -> SelectRuntime.origin_links w rt ->
  (forall x, stack entry - 24 <= x < stack base + 8 -> ~ loan x) ->
  SelectFramedSafety.valid_context w F inner ->
  bytes y = bytes v -> mapped y = mapped v -> get_reg S64 RBP y = get_reg S64 RBP child ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) y = get_reg S64 (home_register r) child) ->
  top_link child v = top_link child child -> callers_linked W base child v ->
  caller_registers m y K' ro' (type_of rc dest) k o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower W K' m ro' y (get_reg S64 RCX y) (ptr_cap p)) ->
  SelectContext.retained W base m v K' ro' arrays' -> SelectRuntime.lock_state W (bytes v) (tls base) = SelectRuntime.released ->
  backed c v -> SelectRuntime.word_at v (tls base) = limit base ->
  SelectFramedSafety.returned_slots W F inner v K' m -> holds D W inner m v K' ro' arrays' ->
  SelectRuntime.preserves w (lc_mem l) m ->
  forall receipt : Memory.mem -> Prop, receipt m ->
  saved_words entry y /\ back_at receipt (allow_locals:=allow_locals) (result:=result) w md os a ge c parent rc dest pop pc l site (unwind entry y).
Proof.
  intros base lf f pm inner child links F pop D W Program Ready Reach Replay Control Live (Allows & Active) Actual Site Args Safe Plan Ctx Framed NZ Home Res
    State Map Suspended SP Room Saves TLS Head Chain Frames Prior Origins Away Context BY MY BP Regs Top
    Child Words Root Heap Lock Back Limit Slots Held Reserve.
  refine (restore_delivery (allow_locals:=allow_locals) (result:=result) w md os a ge c l site b xs o m u entry parent before
    pl rc ls K ro arrays dest k pc v y loan K' ro' arrays' Program Ready Reach Replay Control Live _ _ Site Args Safe Plan Ctx Framed NZ Home Res
    State Map Suspended SP Room Saves TLS Head Chain Frames Prior Origins Away Context BY MY BP Regs Top
    Child Words Root Heap Lock Back Limit Slots Held _).
  - intros d Found.
    exact (SelectLibraryLocals.outside_rows _ _ _ _ _ _ K (Allows d Found) (conj (proj1 Replay) (proj1 (proj2 Replay))) (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Actual)).
  - intro Has. destruct (Active Has) as (_ & Sources & Test). auto.
  - unfold balance. destruct allow_locals.
    + intros Spare H Stable lo n Start N Space. exact (SelectBank.library_reserved _ _ _ _ _ _ _ _ _ _
        (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Actual) (Z.le_trans _ _ _ H Start) (Spare H Stable lo n Start N Space)).
    + intros [OldFrames Spare]. split; [exact OldFrames|].
      assert (Decls : local_objects f = []).
      { destruct (local_objects f) eqn:E; [reflexivity|]. exfalso. apply Bool.diff_false_true. apply Active. change (local_objects f <> []). rewrite E. discriminate. }
      rewrite (proj1 (proj2 Control) Decls) in Spare.
      exact (SelectBank.resume _ _ _ _ (SelectBank.chain _ _ _ _ (SelectBank.refund w c [] _ _ Spare eq_refl) Reserve)).
Qed.
End PrivateRoots.

(** A nested call can run out of stack after the processor pushes its
    return address. The caller lends the callee its stack reservation
    and keeps the continuation for every suspended frame. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler
  Amd64Labels Amd64AuditInterface Amd64AuditWorld Amd64NativeHeap Amd64Survives Located LocatedAllocation
  LocatedTyped SelectTerms Gimso SelectRep SelectFile SelectStack SelectCall SelectDriver
  SelectFlight SelectReturn SelectFragment SelectInv SelectFamilies SelectRelease SelectTrack.
From Backend Require SelectRuntime SelectRetained SelectFramed SelectFramedExample SelectMap SelectMapLocal
  SelectInstall SelectHomes SelectTyped LocatedReplay SelectResult SelectSuspended SelectForwardWindow
  SelectForwardTrace SelectPoll SelectWire SelectImport SelectLibrary.
Import ListNotations.
Local Open Scope Z_scope.

Section Nested.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Let lo := layout_of md.

(** A caller can pass a pointer after the collector has changed its
    [[lower]]. The callee must read the word that the caller actually
    sent, which can differ from the one the loader supplied. *)
Definition packet c inner l :=
  let s := call_machine inner in let m := call_memory inner in
  lc_mem l = m /\ lc_callers l <> [] /\ SelectLocalState.entry_credit w md c s (call_function inner) (lc_callers l) /\
  limit s - stack_slack + 8 <= stack s /\ stack s mod 16 = 8 /\ backed c s /\
  SelectCall.packet_at (call_function inner) (call_arguments inner) (SelectWire.direct_args md (call_function inner)) s /\
  (exists j, line_at a (caller_pc s) = Some j) /\
  returns_to w md os a c s (call_function inner) (lc_callers l) /\
  lc_fuel l < 0 /\ borrowed c inner /\ callers_linked w (call_machine c) s s /\
  ((forall i, In (LocStack i) (inputs (call_function inner)) -> 0 <= i) /\
   (forall pl rc, Abi.lower_function (Abi.module_symbols md) (call_function inner) = Some pl ->
     Amd64StaticUsesLines.allocated_context (Abi.module_symbols md) (call_function inner) pl = Some rc -> depth rc + 8 <= stack s)) /\
  List.length (call_arguments inner) = List.length (fn_params (call_function inner)) /\
  (exists ls, chain md (call_machine c) (lc_callers l) s s ls /\
    Forall2 (SelectSuspended.caller md rt s) (lc_callers l) ls) /\
  exists K ro arrays, SelectRetained.retained_on w md c l s K ro arrays /\
    SelectRetained.incoming_roots w md K m ro s (lc_frame l) /\
    SelectRetained.caller_demands w md c l s K ro /\
    SelectMap.mapped_slots w (call_machine c) K m s /\
    SelectRuntime.lock_state w (bytes s) (tls s) = SelectRuntime.released.

Lemma pushed_packet c inner fr cs fuel :
  let l := mkLConfig fr cs (call_memory inner) fuel in let s := call_machine inner in
  cs <> [] -> (exists b, lf_at fr = Enter b None) ->
  incoming_frame w md os a c inner cs fuel -> backed c s ->
  SelectRetained.resident w md c l s -> packet c inner l.
Proof.
  intros l s Nonempty [b At] [Credit [(Eq & Bad & _)|(Neg & Loan & PC & (ls & Chain & Saves) & Links & Ret & Bound & Align & Space & Args & _ & Size)]] Back
    (K & ro & arrays & Heap & _ & [Active _] & Parents & Slots & Lock); [contradiction|].
  split; [reflexivity|]. split; [exact Nonempty|]. split; [exact Credit|]. split; [exact Bound|]. split; [exact Align|].
  split; [exact Back|]. split; [exact Args|]. split; [exact PC|]. split; [exact Ret|].
  split; [exact Neg|]. split; [exact Loan|]. split; [exact Links|]. split; [exact Space|].
  split; [exact Size|]. split; [now exists ls|].
  exists K,ro,arrays. split; [exact Heap|]. split.
  - unfold SelectRetained.active_demands in Active. cbn [l lc_frame lc_callers] in Active.
    rewrite At in Active. destruct cs; [contradiction|exact Active].
  - split; [exact Parents|]. split; [exact Slots|]. rewrite (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))). exact Lock.
Qed.

(** The caller supplies a path through the original program. This is
    where an open call will need a replacement for closed IR replay.
    The stack check itself needs no such change. *)
Lemma reenter c inner fr st cs fuel pc x :
  let l := mkLConfig (placed fr st) cs (call_memory inner) fuel in let s := call_machine inner in
  SelectRuntime.ready w md c -> returns_outside a c /\ SelectRuntime.sites_for w md c a ->
  (exists j, label_pc (output_lines os) (call_label c) = Some j) ->
  reached md ge c l -> LocatedReplay.replay md ge c l -> program_ok md ge ->
  call_frame (call_function inner) (call_arguments inner) = Some fr ->
  loaded (lo_place lo (call_function inner)) (fr_env fr) st ->
  SelectWire.direct_seed rt md inner (fr_env fr) st ->
  site os md x l pc -> (exists b, fr_at fr = Enter b None) ->
  match action x with
  | Entry => has_private_entry (entry_plan (fn x) (lowered x)) = false
  | PrivateEntry => SelectInstall.before_setup rt inner SelectInstall.Original s
  | _ => False end ->
  local_objects (fr_fn fr) = [] -> SelectRuntime.preserves w (call_memory c) (call_memory inner) ->
  Forall (fun p => local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) cs ->
  packet c inner l -> rep os md (settled w md os a ge false) c l pc s.
Proof.
  intros l s Ready Outside Start Path Replay Program Frame Load Seed Site [b Entered] Kind Empty Reserved
    Older (_ & Nonempty & Credit & Bound & Align & Back & Args & PC & Ret & Neg & Loan & Links & Space & Size &
      (ls & Chain & Saves) & K & ro & arrays & Heap & Active & Parents & Slots & Lock).
  assert (Here : pc = start os x).
  { destruct Site as (_ & _ & _ & Match). unfold matches in Match.
    change (matches os md x (fr_at fr) pc) in Match. rewrite Entered in Match.
    unfold matches in Match. destruct (action x); contradiction || exact (proj1 Match). }
  split; [now exists x|]. left. split.
  2: { exists x. split; [exact Site|]. unfold fam_silent. destruct (action x); contradiction || reflexivity. }
  constructor; try assumption.
  - change (cs <> []) in Nonempty.
    refine (arriving w md os a c inner fr st cs fuel pc s Frame Load _ _ _).
    + now destruct cs.
    + split; [exact Credit|]. right. split; [exact Neg|]. split; [exact Loan|]. split; [exact PC|]. split; [now exists ls|].
      split; [exact Links|]. split; [exact Ret|]. split; [exact Bound|]. split; [exact Align|].
      split; [exact Space|]. split; [exact Args|]. now split.
    + exists x. split; [exact (proj1 Site)|]. split; [exact Here|]. destruct (action x); try contradiction.
      * split; [reflexivity|congruence].
      * destruct cs; [contradiction|now split].
  - exists K,ro,arrays. split; [exact Heap|]. split; [now apply SelectRetained.empty_locals|]. split.
    + apply SelectRetained.at_cut.
      * change (SelectForwardWindow.vacant (fr_fn fr) (fr_at fr)).
        unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _) eqn:Blocks; [discriminate|].
        injection Frame as <-. cbn [fr_at] in Entered. destruct (variadic_func _) eqn:Var; [discriminate|].
        eapply SelectForwardWindow.arrival; exact Blocks.
      * unfold SelectRetained.active_demands. cbn [l lc_frame placed lf_at lc_callers]. rewrite Entered.
        destruct cs; [now elim Nonempty|exact Active].
    + split; [exact Parents|]. split; [exact Slots|]. now rewrite <- (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))).
  - intros Has. now elim (Has Empty).
  - split; [exact Older|now apply SelectBank.resume].
Qed.

(** We can start inside a nested call and follow the machine back to
    its caller. We check every step, including the five instructions
    that check the stack. The path to this point and the rest of the
    run must agree on what outside calls can do. The outer call
    determines the final result. *)
Theorem from_cut table c l pc u :
  dispatch_closed w md ->
  validated md -> covered family md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> environment_of md rt ge -> SelectRuntime.honest w rt ->
  SelectLibrary.links OutsideStep w table rt _ a md ge ->
  cuts os md pc = true -> amd64_reaches a c pc u -> rep os md (settled w md os a ge false) c l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l ->
  exists sel : selected (fun call => SelectRuntime.ready w md call /\ returns_outside a call /\ SelectRuntime.sites_for w md call a)
    FileCall.owned (FileCall.result (SelectRuntime.function_lower w)) a hs ge lo,
    sel_rep _ _ _ _ _ _ _ sel c l pc u.
Proof.
  intros Registry Valid (Plain & Reads & All) Built Unique Env Honest Link Cut Reach [Point State] Actual.
  assert (Typed : forall call here, SelectRuntime.ready w md call -> reached md ge call here -> located_operands lo here).
  { intros call here Ready (fuel & init & first & Neg & Start & Path). destruct Env as [Env _].
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Reads (proj1 Env)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start
      (SelectTyped.typed_call w md Valid ge call fuel init first Env Ready Neg Start) here Path). }
  destruct (proj2 (SelectScope.whole family md) (conj Plain (conj Reads All))) as (_ & _ & Closed & Checks).
  destruct (simulation_for w md os a ge hs false false Built Unique Typed Valid table _ (SelectRuntime.ready w) (FileCall.result (SelectRuntime.function_lower w))
    (fun _ _ _ _ => Registry) ltac:(discriminate) ltac:(discriminate) Closed Checks (unrestricted md ge (SelectRuntime.ready w md)) (fun _ _ _ _ _ H => proj1 H) Plain Reads Env Honest
    (fun origin ready => conj ready (conj eq_refl (SelectLibrary.open_closed _ _ _ _ _ _ _ _ origin Link)))) as [Seed Run].
  set (rel := fun call here j v => rep os md (tracking OutsideStep md ge (SelectRuntime.ready w md) (settled w md os a ge false)) call here j v /\ amd64_reaches a call j v).
  assert (Step : forall call here j v, cuts os md j = true -> rel call here j v ->
    segment FileCall.owned (FileCall.result (SelectRuntime.function_lower w)) a hs ge lo (cuts os md) rel call false here j v).
  { intros call here j v Boundary [[[x Site] Inv] Path]. apply reached_segment; [|exact Path].
    exact (Run x call here j v (checked family md x All (proj1 Site)) Site Boundary Path Inv). }
  assert (Initial : SelectRuntime.ready w md c).
  { destruct State as [[Inv _]|[[d Inv]|(i & f & pl & rc & _ & _ & _ & _ & _ & _ & _ & _ & _ & Inv)]];
      now destruct Inv. }
  refine (ex_intro _ (compose _ _ _ _ _ _ _ (cuts os md) rel Step _) (Step _ _ _ _ Cut (conj (conj Point (conj State (conj Initial Actual))) Reach))).
  Unshelve. intros call j [Ready Outside] At. destruct (Seed call j Ready Outside At) as
    (fr & st & fuel & Frame & Neg & Load & Boundary & Rep).
  exists fr,st,fuel. split; [exact Frame|]. split; [exact Neg|]. split; [exact Load|].
  split; [exact Boundary|]. split; [exact Rep|]. exists hs,0%nat. now apply at_entry.
Qed.

(** A failed comparison stops the machine. The IR has no stack limit,
    so no IR ending can witness this particular processor exception. *)
Lemma overflow c l v :
  finished (FileCall.result (SelectRuntime.function_lower w)) ge lo c l (Procedure StackOverflow) v /\
  processor_exception (Procedure StackOverflow) /\ forall o, ~ same_exit StackOverflow o.
Proof. split; [exact I|]. split; [now left|intros o; destruct o; easy]. Qed.

(** ## Restoring a suspended caller

    The callee restores its own return registers, but the heap must
    stay separate from the outermost reservation. The collector can
    change the heap, so we compare only the suspended stack bytes. *)
Definition returned_void c inner l links v :=
  let s := call_machine inner in let outer := call_machine c in
  SelectFramed.restored inner (caller_pc s) v /\ backed c v /\
  SelectRuntime.word_at v (tls s) = limit s /\ callers_linked w outer s v /\
  (forall x, stack s + 8 <= x < stack outer + 8 -> bytes v x = bytes s x) /\
  get_reg S64 RAX v = 0 /\ exists K ro arrays,
    SelectRetained.retained_on w md c l v K ro arrays /\
    SelectRetained.waiting_all w md K (lc_mem l) ro v (lc_callers l) links /\
    SelectMap.mapped_slots w outer K (lc_mem l) v /\
    SelectRuntime.lock_state w (bytes v) (tls outer) = SelectRuntime.released.

(** The epilogue removes the callee's link and pops its return address.
    It leaves the saved roots and the mappings of all older frames in
    the same heap that the callee used at its return cut. *)
Lemma export_void c inner fr lf pd cs m fuel links u K ro arrays rc pc resume :
  let s := call_machine inner in let outer := call_machine c in
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  SelectRuntime.ready w md c -> backed c u -> chain md outer ((lf,pd)::cs) s u links ->
  callers_linked w outer s u -> SelectRuntime.word_at u (tls s) = limit s ->
  (stack outer + 8 <= tls s \/ tls s + 24 <= stack s) ->
  SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectMapLocal.return_map w K m outer s u ->
  SelectRuntime.lock_state w (bytes u) (tls outer) = SelectRuntime.released ->
  frame rc s u -> exit_area rc s u ->
  line_at a (caller_pc s) = Some resume ->
  fragment (FileCall.result (SelectRuntime.function_lower w)) a inner ge lo
    (fun dst next v => dst = Some (Resume resume) /\ next = l /\ returned_void c inner l links v)
    (rframe_pop rc ++ rsuccess rc Plan.Registers) pc l u.
Proof.
  intros s outer l Ready Back Chain Links Limit Apart Kept Waiting Slots Free Frame Area Addr.
  eapply numeric_exit; [exact Frame|exact Area|exact Addr|].
  intros v Map Bytes Clear _ _ _ SP BP Top Saved. fold s in Bytes.
  pose proof (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) as TLS.
  assert (Private : private_change outer u v).
  { intros x Out. split; [apply Bytes; lia|now rewrite Map]. }
  assert (Same : forall x, stack s + 8 <= x < stack outer + 8 -> bytes v x = bytes u x)
    by (intros; apply Bytes; lia).
  exists l. split; [apply rt_refl|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact (conj eq_refl (conj SP (conj BP (conj Saved Top))))|]. split; [unfold backed; now rewrite Map|].
  fold s outer.
  split; [rewrite <- Limit; apply read_at_agree; intros i I; cbn in I; apply Bytes; lia|].
  split; [eapply keep_links; [exact Ready|exact Links|exact Private|intros; now apply Bytes]|].
  split; [intros x H; rewrite Same by assumption; exact (suspended_stack _ _ _ _ _ _ _ _ Chain x H)|].
  split; [exact Clear|]. exists K,ro,arrays. split; [eapply SelectRetained.retained_change; eassumption|].
  assert (Meta : SelectRuntime.metadata_kept w u v).
  { intros x H. apply Private. destruct (proj2 (proj2 (SelectRuntime.initial_origins _ _ _ Ready)) x H) as [_ Outside].
    unfold reserved,cc,cc_at in Outside. unfold outer,cc,cc_at. lia. }
  split; [exact (SelectRetained.waiting_change _ _ _ _ _ _ _ _ _ _ _ _ Chain Waiting eq_refl (SelectRetained.same_rows _ _) Meta Same)|].
  split.
  - refine (SelectMapLocal.unlink_map _ _ _ _ _ _ _ Slots _ Meta Map Bytes).
    unfold top_link at 1. rewrite <- TLS. exact Top.
  - exact (eq_trans (proj2 (SelectRuntime.private_stable _ _ _ Ready _ _ _
      (SelectRetained.history_at _ _ _ _ _ _ _ _ Kept) Private)) Free).
Qed.

(** A void call has no result move. Even so, the caller must test
    the exception flag, refresh its volatile registers and recover
    the [[lower]] of every pointer that it still needs. *)
Theorem resume_void allow_locals c inner lf cs m fuel rc resume parent before rest links f st b v :
  let s := call_machine inner in let pd := mkPending CVoid None in
  let l := mkLConfig (mkLFrame f st [] None (Exec b [] JRetVoid)) ((lf,pd)::cs) m fuel in
  let next := mkLConfig (with_store lf (refresh (lf_store lf) v)) cs m fuel in
  program_ok md ge -> SelectRuntime.ready w md c -> returns_outside a c /\ SelectRuntime.sites_for w md c a ->
  (exists j, label_pc (output_lines os) (call_label c) = Some j) ->
  reached md ge c l -> LocatedReplay.replay md ge c l -> fn_ret f = RVoid ->
  saved_continuation md os a s (packet_bytes inner) lf cs m fuel rc (SelectImportLane.General (SelectResult.Plain None)) resume ->
  suspended md (call_machine c) cs parent before rest rc s s ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> backed c before ->
  active_frame w md os a c parent (mkLConfig lf cs m fuel) before ->
  frame_ready (mkLConfig lf cs m fuel) -> chain md (call_machine c) ((lf,pd)::cs) s s links ->
  (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s) ->
  saved_locals md c lf cs -> balance w allow_locals c lf cs m -> returned_void c inner l links v ->
  lstep ge lo l next /\ segment FileCall.owned (FileCall.result (SelectRuntime.function_lower w))
    a hs ge lo (cuts os md) (rep os md (inv w md os a ge allow_locals)) c false next resume v.
Proof.
  intros s pd l next [Valid [Plain [Reads Env]]] Ready Outside Start Path Replay Ret
    (_ & Suffix & Window & Site & Point & Address & Room & Stack & pl & Plan & Ctx & _)
    Suspended Framed NZ Back Old Control Chain Apart Saved Reserved
    ([_ [SP [BP [Regs Top]]]] & Map & Limit & Links & Same & Clear & K & ro & arrays & Heap & Waiting & Slots & Free).
  pose proof Old as [(p & q & P & Q & Body) _ _ _ _ _ _ _ _].
  cbn [lc_frame lf_fn] in P,Q. rewrite Plan in P. injection P as <-. rewrite Ctx in Q. injection Q as <-.
  assert (Restored : forall h, body (function_placement (Abi.module_symbols md) (lf_fn lf)) rc parent
    (refresh (lf_store lf) v) (released (packet_bytes inner) h v)).
  { intro h. pose proof (released_body md (call_machine c) lf cs s v parent rest pl rc before (packet_bytes inner) h
      Suspended Same Plan Ctx Body BP Top Regs SP (proj1 Room) Stack) as Fresh.
    unfold released in *. destruct (packet_bytes inner >? 0); exact Fresh. }
  assert (Step : lstep ge lo l next).
  { eapply lstep_return with (s1:=refresh (lf_store lf) v) (c':=mkConfig (frame_of lo lf) (callers_of lo cs) m fuel);
      [apply step_next|reflexivity|apply refresh_loses|].
    - reflexivity.
    - split; [intros n k H [Bad|Bad]; [exact (False_rect _ Bad)|now elim Bad]|reflexivity]. }
  pose proof (SelectPoll.suspended_bytes _ _ _ _ _ _ _ Chain Same) as After.
  assert (Pending : forall h0, pending_result (fun t => exists base, active_frame w md os a c base next t) rc None
    (released (packet_bytes inner) h0 v)).
  { intro h0. split; [apply clear_bit; now rewrite released_reg by discriminate|]. intro h. exists parent.
    specialize (Restored h0). unfold released in *; destruct (packet_bytes inner >? 0).
    all: refine (restore_parent w md os a c s parent before lf cs m fuel rc pl rest v _ _ pd links
      Ready After Links Limit Apart Suspended Plan Ctx Framed NZ Back _ _ _ Old _);
      [exact Map|intros; split; reflexivity|intros; reflexivity|exists pl,rc; split; [exact Plan|]; split; [exact Ctx|]; now apply flags_body]. }
  split; [exact Step|]. apply (forget_regions (SelectRouting.FileRun a hs)).
  refine (finish_register w md os a ge allow_locals hs c next resume v rc None _ _ Control Room Window Pending).
  assert (Program : program_ok md ge) by (exact (conj Valid (conj Plain (conj Reads Env)))).
  assert (Roots : SelectRetained.resident w md c next v /\ SelectLocalState.live w md c next v).
  2: { destruct Roots. constructor; try assumption.
  - destruct Path as (z & init & first & Neg & Begin & Reach). exists z,init,first. split; [exact Neg|].
    split; [exact Begin|eapply SelectLiveness.append_core; [exact Reach|now apply rt_step]].
  - exact (replay_one w md ge _ _ _ Program Ready Replay Step eq_refl).
  - refine (resuming w md os a c next resume v rc (SelectImportLane.General (SelectResult.Plain None)) Suffix _ Point). split; [exact Control|].
    exists (packet_bytes inner). exact (conj Room (conj Window (or_introl Pending))). }
  pose proof Suspended as (Tail & _ & _ & _ & _ & TLS & Link & _).
    assert (Head : top_link s s = frame_link rc parent).
    { unfold top_link at 1. rewrite TLS. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Link. exact Link. }
    refine (return_roots w md ge allow_locals c s parent v v rc pl pd [] lf cs m fuel _ (lc_frame l) K ro arrays links
      Valid Plain Reads Env Ready Path Step After Waiting Heap (fun _ _ => Slots) Free Saved Reserved Plan Ctx Framed _ Point Head
      (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Tail))) Apart eq_refl _ _ _ _).
    + intros n Class _ [].
    + intros; split; reflexivity.
    + intros; reflexivity.
    + exists (released (packet_bytes inner) (hs 0 0) v). split; [exact (body_frame _ _ _ _ _ (Restored _))|].
      split; [apply released_bytes|apply released_reg; discriminate].
    + intros _ Active. apply SelectRetained.at_cut.
      * exact (SelectForwardTrace.caller_cut _ _ _ _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path).
      * apply (proj1 (in_body w md c next v K ro (fun n => Point n None))). exact Active.
Qed.

End Nested.

(** ## A caller with a redirected argument

    The caller passes the address of an object that the collector has
    already freed. The register and the suspended slot both contain the
    free singleton, which is a runtime header rather than an IR object. *)
Module Redirect.
Import IRNotation.
Definition outer := ir_fn{ "export" "outer"(P %"x") -> RVoid {
  @"entry": call void $"inner"(P %"x") => ret void
} }.
Definition inner := ir_fn{ "export" "inner"(P %"x") -> RVoid {
  @"entry": => ret void
} }.
Definition program := [IFunc outer; IFunc inner].
Definition m := mkMem (fun _ => 0) [mkRegion (Oid 64 O) 64 Heap Freed] (fun _ => CNone) (fun _ => None).
Definition xs := [WPtr (mkPtr 64 (Obj (Oid 64 O)))].
(** The caller subtracts 48 from RBP. Its link is eight bytes above
    RSP and its first saved lower is sixteen bytes above the link. *)
Definition before := set_reg S64 RSP 131440 (set_reg S64 RBP 131488 (set_reg S64 RDX 64 (set_reg S64 RCX 2064
  (set_bytes (write_at S64 (write_at S64 (write_at S64 (bytes SelectFramedExample.s)
    144 131448) 131456 1536) 131464 2064) SelectFramedExample.s)))).
Definition code := Eval vm_compute in output_lines (SelectDriverExample.build program).
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (Abi.module_symbols program) inner) in
  lazymatch value with Some ?x => exact x end.
Defined.
End Redirect.
Import Redirect.

Example direct_call : validated program /\ covered family program /\
  List.length (filter (fam_call program) (items program)) = 1%nat.
Proof.
  split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity]. split.
  - intros g [E|[E|[]]]; injection E as <-; reflexivity.
  - split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[E|[]]]; injection E as <-;
      intros _ _ _ [<-|[]]; [intros [<-|[]]|intros []]; exact I.
Qed.

(** Where will the callee return? Both words fit in registers, so
    the caller has no stack space to release. The call saves the
    address of the exception test at line 25. *)
Section Push.
Context {rt} (a : addresses rt code).
Let s := push_address before (address_of a 25).

Example emitted_call h : exists dst line,
  label_pc code (symbol spec) = Some dst /\ nth_error code 24 = Some line /\
  file_step a h 24 line before = Some (Go dst,s) /\
  line_at a (caller_pc s) = Some 25%nat /\
  limit s < stack s - stack_depth (bounds spec) + 16.
Proof.
  assert (Bound : (25 < List.length code)%nat) by (vm_compute; lia).
  eexists. eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - change (line_at a (read_at S64 (write_at S64 (bytes before) 131432 (address_of a 25)) 131432) = Some 25%nat).
    rewrite read_write_at_same,wrap_small by (apply address_word; exact Bound). eapply (Amd64File.returns_to _ _ a 24); [reflexivity|exact Bound].
  - vm_compute. easy.
Qed.

Example redirected : SelectCall.packet inner xs s /\
  SelectRuntime.home_lower SelectFramedExample.model (plain (fun _ => False)) m (fun _ => false) s
    (get_reg S64 RCX s) (Obj (Oid 64 O)) /\
  SelectRuntime.traced_slot SelectFramedExample.model s (SelectRuntime.saved_origin s) 2064.
Proof.
  split.
  - intros env Eq n. change (match lookup n [(TAtom "x"%string,SelectRep.Pointer (LocReg "d"%string) (LocReg "c"%string))],
      lookup n [(TAtom "x"%string,WPtr (mkPtr 64 (Obj (Oid 64 O))))] with
      | None,None => True | Some arg,Some x => SelectRep.describes env (SelectPacket.lower_argument inner xs (SelectRep.args_of inner)) arg x
      | _,_ => False end).
    cbn [lookup]. destruct (name_eqb _ _); [|exact I]. split.
    + change (Some (get_reg S64 RDX (initial env)) = Some 64). now rewrite Eq.
    + exists (TAtom "x"%string),(LocReg "d"%string),(mkPtr 64 (Obj (Oid 64 O))). split; [now left|]. repeat split.
  - split.
    + left. right. exists (Oid 64 O),(mkRegion (Oid 64 O) 64 Heap Freed). repeat split; try reflexivity; discriminate.
    + exists 131448,1536. split; [apply SelectRuntime.current; discriminate|]. split; [discriminate|].
      split; [exists None; now left|]. exists 0. repeat split; reflexivity.
Qed.

Example no_fresh_entry : ~ FileCall.ready program (mkFunctionCall (symbol spec) inner xs m s).
Proof.
  intros [T [[_ (i & env & Found & _ & Mem & State & [Placed _] & _ & _ & _ & Arg & _)] _]].
  change (Some spec = Some i) in Found. injection Found as <-.
  change (Obj (Oid 64 O) = authority env RCX) in Arg. change (s = initial env) in State. change (m = objects env) in Mem.
  pose proof (call_roots _ _ Placed RCX (or_introl eq_refl)) as Root.
  unfold root_word in Root. rewrite <- Arg,<- State,<- Mem in Root.
  change (SelectFunctionRoot.selection_root T m (read_only env) 2064 (Obj (Oid 64 O))) in Root.
  destruct Root as [Native|(n & Bad & _)]; [|discriminate]. inversion Native as [|[d] reg F]. cbn [Values.addr] in *. subst. discriminate.
Qed.
End Push.

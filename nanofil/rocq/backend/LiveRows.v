(** The caller can leave objects in both its own [[frame]] and older
    frames. We read the current frame's storage map and the suspended
    callers' registrations to recover their live regions at a call. *)
From Stdlib Require Import List ZArith Lia Bool String.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Machine Amd64Flow Amd64File Amd64Compiled
  Amd64StaticUsesLines Amd64AuditCompiler Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews
  Located LocatedAllocation SelectTrack SelectDriver SelectRouting SelectInv SelectLifetime SelectReserved.
From Backend Require Joint JointInvariant JointFamilies SelectLocalState SelectLocalInit SelectImportRoots
  SelectRetained SelectLiveness Lift BufferedOrigin DirectManifest NextChoice LinkedIR Ownership LiveCut.
From Backend Require CallerCut RootCut ImageOrigin PacketRoot OpenLocated LiveReturn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition planned md f := exists pl rc, Abi.lower_function (Abi.module_symbols md) f = Some pl /\
  allocated_context (Abi.module_symbols md) f pl = Some rc.

(** A local slot names the region that the allocator installed. Its
    checked size gives the lower bound on the end of that region. *)
Lemma installed w m f ls : named f ls ->
  (forall x n b, In (x,n) (local_objects f) -> Term.lookup x ls = Some (Some b) ->
    exists pl rc bp u, SelectLocalInit.layout_ok f pl rc x n = true /\
      SelectLocalState.installed_at (local_space w) rc bp u m x n b) -> local_rows w m ls.
Proof.
  intros Names Get b Hit r Found Life. apply in_map_iff in Hit as ([x v] & E & I). cbn in E. subst v.
  destruct (Names _ _ I) as (n & Decl & Read).
  destruct (Get _ _ _ Decl Read) as (pl & rc & bp & u & Layout & Span & End & _ & Row & _).
  rewrite Row in Found. injection Found as <-. split; [exact Span|]. exists (Values.addr b+n). split; [|reflexivity].
  unfold SelectLocalInit.layout_ok in Layout. destruct (SelectLocalInit.storage _ _) as [[o p]|]; [|discriminate].
  rewrite !andb_true_iff in Layout. assert (Nonneg : (0 <=? n) = true) by tauto. apply Z.leb_le in Nonneg. lia.
Qed.

(** Each older caller has its own slice of the arena. We widen the
    bounds of its registered objects to cover the whole arena. *)
Lemma older w md K m ro u cs links : SelectRetained.waiting_all w md K m ro u cs links ->
  Forall (fun p => named (lf_fn (fst p)) (lf_locals (fst p))) cs ->
  (forall p, In p cs -> planned md (lf_fn (fst p))) ->
  local_rows w m (flat_map (fun p => lf_locals (fst p)) cs).
Proof.
  revert links. induction cs as [|p cs IH]; intros [|link links] Wait Names Plans b Hit; try contradiction.
  cbn [flat_map] in Hit. rewrite map_app,in_app_iff in Hit. destruct Wait as [(_ & _ & Cases) Rest].
  inversion Names as [|? ? Name Tail]; subst. destruct Hit as [Here|There].
  - refine (installed _ _ _ _ Name _ b Here). intros x n obj Decl Read.
    destruct (Plans p (or_introl eq_refl)) as (pl & rc & Plan & Context).
    destruct (Cases ltac:(intro Nil; rewrite Nil in Decl; contradiction)) as (_ & _ & _ & Low & High & Get).
    destruct (Get pl rc Plan Context x n Decl) as [Layout Data].
    destruct (existsb _ _) in Data; [rewrite Read in Data; destruct Data as [Bad _]; discriminate|].
    destruct Data as (base & slot & root & Read' & Data & _).
    rewrite Read in Read'. injection Read' as <-. do 4 eexists. split; [exact Layout|].
    refine (SelectLocalState.widen _ _ _ _ _ _ _ _ _ _ Low _ Data).
    unfold SelectRetained.used_end. pose proof (SelectLocalSpace.budget_nonnegative (SelectLocalState.remaining (lf_at (fst p)))). lia.
  - exact (IH links Rest Tail (fun q Q => Plans q (or_intror Q)) b There).
Qed.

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
Variable marks : id -> bool.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable i : id.
Let A := files i.
Let md := program A.
Let ge := env A.

(** The file check supplies a register assignment for every function.
    This also gives us the assignments of callers below the active frame. *)
Lemma plans : Joint.checked_with raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) = true ->
  forall f, In (IFunc f) md -> planned md f.
Proof.
  intros Pass f F. apply In_nth_error in F as [j At].
  pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as H.
  unfold Joint.file_check_with in H. apply andb_true_iff in H as [_ H].
  destruct (force_pieces _) as [os|]; [|discriminate]. apply andb_true_iff in H as [_ All].
  assert (M : In (items_of (Abi.module_symbols md) j (IFunc f)) (pieces md)).
  { apply numbered_in. exists j,(IFunc f). split; [exact At|now left]. }
  pose proof (proj1 (forallb_forall _ _) All _ M) as Test. unfold items_of in Test.
  destruct (setjmp_func f); [discriminate|]. unfold planned.
  destruct (Abi.lower_function _ _) as [pl|]; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:R; [exists pl,rc; now split|discriminate].
Qed.

(** Both entries reach the same IR call. We use the public function's
    membership in the file to recover the names of all live slots. *)
Theorem invocation D c l site u :
  let w := active_world V i D in
  Joint.checked_with raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) = true ->
  program_ok md ge -> In (IFunc (call_function c)) md -> SelectLiveness.reached md ge c l ->
  OpenLocated.open_reached (LinkedIR.E_link_roots extra L) md ge c l ->
  (exists K ro, SelectRetained.caller_demands w md c l u K ro) -> SelectLocalState.live w md c l u ->
  balance w true c (lc_frame l) (lc_callers l) (lc_mem l) ->
  SelectImportRoots.invocation_at l site ->
  JointPolicy.path (private:=extra) raw V providers i BufferedOrigin.ordinary (JointInvariant.initial raw V providers i c) l /\
  balance w true c (lc_frame l) (lc_callers l) (lc_mem l) /\ local_rows w (lc_mem l) (LiveReturn.waiting l).
Proof.
  intros w Pass (Valid & Plain & Reads & Env) Member Path Actual Roots Live Bank (ins & Call & _).
  split.
  - destruct Actual as (fuel & initial & first' & Neg & (fr & store & Frame & Load & _ & Init) & Run).
    exists first'. split; [exists fr,store,fuel; exact (conj Neg (conj Frame (conj Load Init)))|exact Run].
  - split; [exact Bank|].
    destruct (SelectLiveness.reached_live_member _ _ _ _ Valid Plain Reads Env Member Path)
      as (d & Link & _ & fuel & init & first & (fr & st' & Frame & _ & -> & _) & Run).
    assert (Start : stack_ok (mkConfig fr [] (call_memory c) fuel)).
    { unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
      injection Frame as <-. split; [apply bindings_start|constructor]. }
    destruct (names_run _ _ _ Run Start) as [[Current _] Prior].
    assert (Names : named (lf_fn (lc_frame l)) (lf_locals (lc_frame l))) by (destruct Link; exact Current).
    assert (Old : Forall (fun p => named (lf_fn (fst p)) (lf_locals (fst p))) (lc_callers l)).
    { destruct Link as [f e st ls why pt cs ds m ticks defs M Stack].
      pose proof (LocatedLive.callers_match _ _ _ _ _ Stack) as Match.
      cbn [c_callers lc_callers] in Prior |- *. clear -Match Prior.
      induction Match as [|a b cs ds [[F [Eq _]] _] More IH]; constructor.
      - inversion Prior; subst. rewrite <- F,<- Eq. unfold bindings_ok in *; tauto.
      - apply IH. now inversion Prior. }
    clear Member.
    assert (Members : In (IFunc (lf_fn (lc_frame l))) md /\ forall p, In p (lc_callers l) -> In (IFunc (lf_fn (fst p))) md).
    { destruct Link as [f e st ls why pt cs ds m ticks defs Member Stack]. split; [exact Member|].
      intros [lf pd] I. exact (LiveCut.members _ _ _ _ Stack _ (in_map (fun p => (frame_of (layout_of md) (fst p), snd p)) ds (lf,pd) I)). }
    destruct Roots as (K & ro & Wait).
    unfold SelectRetained.caller_demands in Wait. rewrite Call in Wait. destruct Wait as (links & Waiting & _).
    unfold LiveReturn.waiting. intros b Hit. rewrite map_app,in_app_iff in Hit. destruct Hit as [Here|There].
    + refine (installed _ _ _ _ Names _ b Here). intros x n obj Decl Read.
      destruct (plans Pass _ (proj1 Members)) as (pl & rc & Plan & Context).
      destruct (Live ltac:(intro Nil; rewrite Nil in Decl; contradiction)) as (_ & _ & Body).
      rewrite Call in Body. destruct Body as (_ & _ & Low & [_ Bound] & High & _ & Get).
      destruct (Get pl rc Plan Context x n Decl) as [Layout Data].
      destruct (existsb _ _) in Data; [rewrite Read in Data; destruct Data as [Bad _]; discriminate|].
      destruct Data as (base & Read' & Data). rewrite Read in Read'. injection Read' as <-.
      do 4 eexists. split; [exact Layout|]. exact (SelectLocalState.widen _ _ _ _ _ _ _ _ _ _ Low (Z.le_trans _ _ _ Bound High) Data).
    + exact (older _ _ _ _ _ _ _ _ Waiting Old (fun p P => plans Pass _ (proj2 Members p P)) b There).
Qed.

(** A direct call already supplies the callee's name. We combine its
    argument values with the live slots shared by both kinds of call. *)
Theorem caller D c l site xs u :
  let w := active_world V i D in
  Joint.checked_with raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) = true ->
  program_ok md ge -> In (IFunc (call_function c)) md -> SelectLiveness.reached md ge c l ->
  OpenLocated.open_reached (LinkedIR.E_link_roots extra L) md ge c l ->
  (exists K ro, SelectRetained.caller_demands w md c l u K ro) -> SelectLocalState.live w md c l u ->
  balance w true c (lc_frame l) (lc_callers l) (lc_mem l) ->
  SelectImportRoots.call_at l site ->
  map_option (arg_x ge (fr_env (c_frame (config_of (layout_of md) l)))) (site_args site) = Some xs ->
  CallerCut.cut (extra:=extra) raw V providers i D BufferedOrigin.ordinary c l site xs.
Proof.
  intros w Pass Program Member Path Actual Roots Live Bank Call Args.
  destruct (invocation D c l site u Pass Program Member Path Actual Roots Live Bank (SelectImportRoots.direct_at _ _ Call)) as [Start Rest].
  exact (conj Start (conj Call (conj Args Rest))).
Qed.

(** The fixed driver keeps its allocation trace for the resumption. *)
Corollary fixed root first D c l site xs os {rt} (a:addresses rt (output_lines os)) (mode:routing a) pc u :
  let w := active_world V i D in
  JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks root first ->
  tracking (LinkedIR.E_link_roots extra L) md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode)) c l pc u ->
  SelectImportRoots.call_at l site ->
  map_option (arg_x ge (fr_env (c_frame (config_of (layout_of md) l)))) (site_args site) = Some xs ->
  JointInvariant.cut (extra:=extra) raw V providers i D BufferedOrigin.ordinary c l site xs.
Proof.
  intros w (_ & _ & _ & _ & _ & _ & _ & ((Pass & _) & _) & _) [[Trace Inv] [_ Actual]] Call Args.
  destruct Inv as [Ready Out Origin Path Replay Back Phase Roots Program Live Bank].
  destruct Roots as (K & ro & arrays & _ & _ & _ & Wait & _).
  destruct (caller D c l site xs u Pass Program (proj1 (proj1 (ready_at _ _ _ Ready))) Path Actual
    (ex_intro _ K (ex_intro _ ro Wait)) Live Bank Call Args)
    as (Start & _ & _ & Rest).
  exact (conj Start (conj Call (conj Args (conj Trace Rest)))).
Qed.

(** The adapter keeps its public entry and follows the private machine. *)
Corollary adapter root first D c l site xs os {rt} (a:addresses rt (output_lines os)) sites inner pc u :
  let w := active_world V i D in
  JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks root first ->
  PacketRoot.adapter c = true -> RootCut.current w md os a ge true sites [] c inner l pc u ->
  OpenLocated.open_reached (LinkedIR.E_link_roots extra L) md ge c l -> SelectImportRoots.call_at l site ->
  map_option (arg_x ge (fr_env (c_frame (config_of (layout_of md) l)))) (site_args site) = Some xs ->
  CallerCut.cut (extra:=extra) raw V providers i D BufferedOrigin.ordinary c l site xs.
Proof.
  intros w (_ & _ & _ & _ & _ & _ & _ & ((Pass & _) & _) & _) Test [Facts _ _ Program Path _ _ _ _ _ Roots Live Bank] Actual.
  pose proof (ImageOrigin.initial _ _ _ Facts) as Ready. unfold ImageOrigin.source in Ready. rewrite Test in Ready.
  destruct Roots as (K & ro & arrays & _ & _ & _ & Wait & _).
  exact (caller D c l site xs u Pass Program (proj1 (PacketRoot.Generic.initial_call _ _ _ Ready)) Path Actual
    (ex_intro _ K (ex_intro _ ro Wait)) Live Bank).
Qed.
End Image.
End PrivateRoots.

(** A fixed child reads the same registers whether its caller received
    converted arguments or ordinary ones. Its arithmetic changes the
    current frame, while the caller's [[snapshot]] stays above it. *)
From Stdlib Require Import List Relations ZArith Lia Bool.
From Nanofil Require Import Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64File
  Amd64AuditCompiler Amd64Compiled Amd64Labels Located Gimso SelectTerms SelectRep SelectRuntime SelectDriver
  SelectInv SelectRouting SelectLayout SelectWindows SelectFragment SelectFile SelectArith SelectCompare SelectExtend SelectALU.
From Backend Require BufferedAccess BufferedAdvance BufferedLet BufferedAdd BufferEntry FixedSender
  ConvertedCut ConvertedChild ConvertedInvoke ConvertedDelivery ConvertedLive RemoteSnapshot RemoteReplay
  MissEntry PacketTransfer ProviderLoan SelectRun SelectLocalState SelectLocalKeep BufferedInteger
  RemoteLoad RemoteForward SelectLoadForm SelectForwardForm SelectStoreForm RemotePayload BufferedStoreRetained
  BufferedBase RemoteStore SelectClearForm.
Import ListNotations.

Definition accepts x := fam_add x || fam_compare x || fam_extend x || fam_alu x.

Section Child.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : call_site).
Let result := ConvertedDelivery.returned E w ge call.
Let combined := ConvertedChild.combined E w md os a mode ge c ys call.
Let lo := layout_of md.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) combined c false.

Lemma level s l u : SelectRep.active md s l u -> (forall b, lf_at (lc_frame l) <> Enter b None) ->
  BufferedAccess.level l u = stack s.
Proof.
  intros State Exec. unfold BufferedAccess.level. pose proof (SelectLocalState.active_base _ _ _ _ State).
  destruct (lf_at _) as [|b [pred|]|]; try lia. now elim (Exec b).
Qed.

(** The instruction proof supplies a private step and the next cut.
    The same local path advances both IR executions. Only the outer
    call needs the address of the saved packet. *)
Lemma advance K ro words rc l pc u root s : origin_links w rt -> program_ok md ge ->
  MissEntry.entry w md c K ro call ys words rc -> ConvertedInvoke.nested E w md os a ge c ys c l pc u ->
  ConvertedCut.anchor w md os a c ys root u -> ConvertedInvoke.direct md c root l u ->
  active_frame w md os a root s l u -> In (IFunc (lf_fn (lc_frame l))) md ->
  (forall b, lf_at (lc_frame l) <> Enter b None) ->
  forall next j v, (exists x, site os md x next j) -> item_start os md j -> frame_ready next ->
    SelectRep.active md s next v -> private_step ge lo s l u next v -> combined c next j v.
Proof.
  intros Origins Program Entry (_ & NE & Actual & Replay & Account & Bank & Map & Roots & Alive & _)
    Anchor Direct State At First next j v Site Begin Frame After [Effect (results & Local & Keep & Slots)].
  pose proof (proj1 (proj1 Entry)) as Member.
  destruct (ConvertedChild.setup w md os a c ys call _ _ _ _ _ _ Entry Anchor) as [Setup _].
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedAccess.private_root _ _ _ _ Setup) as (Low & _ & TLS & Limit & Top & _).
  pose proof (BufferedAccess.limits _ _ _ Ready) as (_ & Apart & _).
  pose proof (proj1 (bounds_at _ _ _ _ _ _ _ _ State)) as Height.
  pose proof (here _ _ _ _ _ _ _ _ State) as Before.
  pose proof Keep as (Locals & _ & Words). pose proof Effect as (Mem & CS & _ & Mapped & Same & Bytes).
  pose proof (fun b => proj2 (proj2 (proj2 Frame)) b None) as Last.
  destruct (BufferedAdvance.edge_roots_body w md os a ge c root s l u next v next Origins
    (BufferedAccess.preserve _ _ _ Ready) Program (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay))
    Apart (conj Low (conj TLS (conj Limit Top))) Roots Alive State At First After
    (conj Effect (ex_intro _ results (conj Local Slots))) After Effect Last Locals Words (fun _ _ H => H)) as [New Held].
  right. left.
  split; [exact Site|]. split; [reflexivity|]. split; [now rewrite CS|].
  split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Member Actual Local)|].
  split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Member Replay Local)|].
  split; [now rewrite Mem|]. split; [unfold balance in *; now rewrite Locals,CS,Mem|].
  split; [unfold FixedSender.backed; now rewrite Mapped|]. split; [exact Held|]. split.
  - eapply SelectLocalKeep.private_live; [exact Alive|exact Before|exact After|exact (area _ _ _ _ _ _ _ _ State)|exact First|exact Last|exact Mem|exact CS|exact Same|exact Keep].
  - split; [exact Begin|]. exists root. split.
    + eapply ConvertedChild.keep; [exact Anchor|]. intros p Range0. apply Bytes. right. left. lia.
    + split; [apply running; [exact Frame|now exists s|exact Begin]|].
      unfold ConvertedInvoke.direct in *. rewrite CS,Same,(level _ _ _ After Last). now rewrite (level _ _ _ Before First) in Direct.
Qed.

Theorem step K ro words rc fam x l pc u : origin_links w rt -> program_ok md ge ->
  MissEntry.entry w md c K ro call ys words rc -> BufferedLet.scalar w md os a ge mode fam ->
  fam x = true -> site os md x l pc -> cuts os md pc = true ->
  ConvertedInvoke.nested E w md os a ge c ys c l pc u -> run l pc u.
Proof.
  intros Origins Program Entry Step Ok Site Cut Child.
  pose proof Child as (_ & _ & _ & Replay & _ & _ & _ & _ & _ & _ & root & Anchor & Phase & Direct).
  destruct (ConvertedChild.setup w md os a c ys call _ _ _ _ _ _ Entry Anchor) as [Setup _].
  pose proof (BufferedAccess.private_root _ _ _ _ Setup) as (Low & _ & _ & Limit & _).
  destruct (Step x root l pc u Ok Site Cut (or_introl Phase)
    (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) (fun _ => result c) (PacketTransfer.physical c))
    as (s & successor & State & First & Stay & Nonempty & (Pos & Interior & Exit) & _ & Impl).
  destruct Site as (X & Fn & Listing & _). pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  destruct (item_facts _ _ X) as (At & _). apply nth_error_In in At. rewrite <- Fn in At.
  destruct (bounds_at _ _ _ _ _ _ _ _ State) as [Height Lim].
  assert (Range : within (PacketTransfer.physical c) s) by (change ((stack s <= stack (call_machine c))%Z /\ limit s = limit (call_machine c)); lia).
  specialize (Impl Range (here _ _ _ _ _ _ _ _ State)). destruct (emitted x) as [|line lines]; [contradiction|].
  refine (ProviderLoan.transfer a mode E result ge lo c (cuts os md) combined (cuts os md) (fun _ H => H) false _ pc u _).
  refine (segment_local (ProviderLoan.restricted a mode) (PacketTransfer.physical c) ge lo (cuts os md) _ _ _ l _ _ _ _ _ Stay
    (rt_refl _ _ _) Here eq_refl Interior (Impl pc Here)).
  intros dst next v j Reach [[Next After] Effect] Dst.
  destruct (Exit dst next j Reach Next Dst) as ([Stop Begin] & Site & Frame).
  split; [exact Stop|]. unfold ProviderLoan.next. rewrite Stop. apply as_tree,SelectRun.leaf.
  exact (advance _ _ _ _ l pc u root s Origins Program Entry Child Anchor Direct State At First next j v Site Begin Frame After Effect).
Qed.

(** The register rules share a single continuation. Each instruction
    gets its operands from the child's replay and returns to a cut
    that still records the original caller. *)
Theorem integer K ro words rc x l pc u : origin_links w rt -> program_ok md ge ->
  MissEntry.entry w md c K ro call ys words rc -> force_pieces (module_code_allocated md) = Some os ->
  accepts x = true -> site os md x l pc -> cuts os md pc = true ->
  ConvertedInvoke.nested E w md os a ge c ys c l pc u -> run l pc u.
Proof.
  intros Origins Program Entry Built Ok. pose proof Program as (V & P & R & _).
  unfold accepts in Ok. rewrite !orb_true_iff in Ok. destruct Ok as [[[Add|Cmp]|Ext]|Alu].
  - exact (step _ _ _ _ _ x l pc u Origins Program Entry (BufferedAdd.scalar_add w md os a ge mode V P R Built) Add).
  - exact (step _ _ _ _ _ x l pc u Origins Program Entry (BufferedInteger.run_compare_by w md os a ge mode V P R Built) Cmp).
  - exact (step _ _ _ _ _ x l pc u Origins Program Entry (BufferedInteger.run_extend_by w md os a ge mode V P R Built) Ext).
  - exact (step _ _ _ _ _ x l pc u Origins Program Entry (BufferedInteger.run_alu_by w md os a ge mode V P R Built) Alu).
Qed.

(** An access has no result move at which a suspended call can resume.
    Its instruction therefore starts in a running frame. *)
Lemma access_frame x l pc u root ord eb off e : force_pieces (module_code_allocated md) = Some os ->
  site os md x l pc -> phase w md os a root l pc u -> action x = Instruction ord eb off e ->
  resumes os md x = [] -> frame_ready l /\ exists s, active_frame w md os a root s l u.
Proof.
  intros Built (X & _ & _ & Match) Phase Act Empty.
  unfold matches in Match. rewrite Act in Match.
  assert (Start : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [H|[Bad _]]; [exact H|now rewrite Empty in Bad]. }
  destruct Start as [Pos (b & pre & g & post & _ & _ & _ & _ & _ & Point & _)].
  destruct Phase as [inner fr st cs fuel pc v Fr _ _ _ _|l pc v Frame Active _|l pc v rc' d Resume _ _|].
  - unfold call_frame in Fr. destruct (_ <? _)%nat in Fr; [discriminate|]. destruct (fn_blocks _) in Fr; [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Point. now destruct (variadic_func _).
  - now split.
  - destruct Resume as (y & Y & Here & Bound). pose proof (resume_bound os md _ _ Here).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
  - discriminate.
Qed.

(** A pointer write can call the collector. The store proof returns
    the surviving roots and the packet bytes for the next cut. *)
Theorem pointer_store K ro words rc x l pc u : honest w rt -> program_ok md ge ->
  MissEntry.entry w md c K ro call ys words rc -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> returns_outside a c /\ BufferedBase.support w md os a mode c ->
  BufferedStoreRetained.pointer w c -> (SelectClearForm.fam_variable x || SelectClearForm.fam_clear x) = true ->
  site os md x l pc -> reaches mode c pc u -> ConvertedInvoke.nested E w md os a ge c ys c l pc u -> run l pc u.
Proof.
  intros Honest Program Entry Built Labels Outside Stable Ok Site Reach
    (_ & NE & Actual & Replay & Account & Bank & Map & Roots & Alive & _ & root & Anchor & Phase & Direct).
  assert (Test : exists accept, SelectClearForm.pointer_store_form false accept x = true).
  { apply orb_true_iff in Ok as [Var|Clear].
    - unfold SelectClearForm.fam_variable in Var. eexists. exact Var.
    - unfold SelectClearForm.fam_clear in Clear. eexists. exact Clear. }
  destruct Test as [accept Test].
  destruct (SelectClearForm.clear_site os md x _ _ Built Test) as (ord & eb & off & e & p & n & idx & side & Act & _ & _ & Empty & _).
  destruct (access_frame _ _ _ _ _ _ _ _ _ Built Site Phase Act Empty) as [Frame [s Active]].
  refine (RemoteStore.write E w md os a ge mode x c ys call _ _ _ _ l pc u root s combined Honest Built Labels Program Entry
    Outside Stable Ok Site Reach Frame Actual Replay Account Bank Map Roots Alive Anchor Active _).
  intros next j v Next Begin Ready CS Fn Real Later Paid Spare Back Resident Private New After.
  right. left. split; [exact Next|]. split; [reflexivity|]. split; [now rewrite CS|].
  split; [exact Real|]. split; [exact Later|]. split; [exact Paid|]. split; [exact Spare|]. split; [exact Back|].
  split; [exact Resident|]. split; [exact Private|]. split; [exact Begin|]. exists root. split; [exact New|].
  split; [apply running; [exact Ready|now exists s|exact Begin]|].
  pose proof (fun b => proj2 (proj2 (proj2 Frame)) b None) as First.
  pose proof (fun b => proj2 (proj2 (proj2 Ready)) b None) as Last.
  unfold ConvertedInvoke.direct in *. rewrite CS,Fn,(level _ _ _ (here _ _ _ _ _ _ _ _ After) Last).
  now rewrite (level _ _ _ (here _ _ _ _ _ _ _ _ Active) First) in Direct.
Qed.

(** A scalar read advances like arithmetic. A pointer read can add a
    retained object, so it returns the new roots along with the value.
    A write needs the initial caller's payload guarantee. *)
Theorem access K ro words rc x l pc u : honest w rt -> program_ok md ge ->
  MissEntry.entry w md c K ro call ys words rc -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (RemoteLoad.accepts_by true x = true \/
   (SelectForwardForm.fam_forward x = true /\ (RemoteForward.accepts x = true \/ BufferedStoreRetained.scalar w c)) \/
   (SelectStoreForm.fam_store x = true /\ BufferedStoreRetained.scalar w c)) ->
  site os md x l pc -> local_objects (fn x) = [] ->
  ConvertedInvoke.nested E w md os a ge c ys c l pc u -> run l pc u.
Proof.
  intros Honest Program Entry Built Labels Ok Site No Child.
  pose proof Child as (_ & NE & Actual & Replay & Account & Bank & Map & Roots & Alive & _ & root & Anchor & Phase & Direct).
  pose proof Site as (X & Fn & _). destruct (item_facts _ _ X) as (At & _).
  apply nth_error_In in At. rewrite <- Fn in At.
  assert (Running : frame_ready l /\ exists s, active_frame w md os a root s l u).
  { assert (Access : exists test, SelectLoadForm.access_family true test x = true).
    { destruct Ok as [Load|[[Forward _]|[Store _]]].
      - exists RemoteLoad.item. exact (proj1 (proj1 (andb_true_iff _ _) Load)).
      - now exists SelectForwardForm.forward_item.
      - now exists SelectStoreForm.store_item. }
    destruct Access as [test Access].
    destruct (SelectLoadForm.access_site true test os md x Access) as (ord & eb & off & e & Act & _ & Empty & _).
    exact (access_frame _ _ _ _ _ _ _ _ _ Built Site Phase Act Empty). }
  destruct Running as [Frame [s Active]].
  pose proof (fun b => proj2 (proj2 (proj2 Frame)) b None) as First.
  pose proof (advance _ _ _ _ l pc u root s (linked_origins _ _ Honest) Program Entry Child Anchor Direct Active At First) as Scalar.
  assert (Pointer : forall next j v d, (exists y, site os md y next j) -> item_start os md j -> frame_ready next ->
    local_path ge lo [d] l next -> lc_mem next = lc_mem l -> lc_callers next = lc_callers l ->
    lf_fn (lc_frame next) = lf_fn (lc_frame l) -> preserves_locals lo s l u next v ->
    mapped v = mapped u -> local_bytes s u v -> SelectRetained.resident w md c next v ->
    active_frame w md os a root s next v -> combined c next j v).
  { intros next j v d Next Begin Ready Path Mem CS Same Keep M Bytes New After.
    pose proof (proj1 (proj1 Entry)) as Member. pose proof (proj1 Keep) as Locals.
    pose proof (fun b => proj2 (proj2 (proj2 Ready)) b None) as Last.
    right. left. split; [exact Next|]. split; [reflexivity|]. split; [now rewrite CS|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Member Actual Path)|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Member Replay Path)|].
    split; [now rewrite Mem|]. split; [unfold balance in *; now rewrite Locals,CS,Mem|].
    split; [unfold FixedSender.backed; now rewrite M|]. split; [exact New|]. split.
    + exact (SelectLocalKeep.private_live _ _ _ _ _ _ _ _ Alive (here _ _ _ _ _ _ _ _ Active)
        (here _ _ _ _ _ _ _ _ After) (area _ _ _ _ _ _ _ _ Active) First Last Mem CS Same Keep).
    + split; [exact Begin|]. exists root. split.
      * eapply ConvertedChild.keep; [exact Anchor|]. intros p Range. apply Bytes. right. left.
        pose proof (proj1 (bounds_at _ _ _ _ _ _ _ _ Active)). lia.
      * split; [apply running; [exact Ready|now exists s|exact Begin]|].
        unfold ConvertedInvoke.direct in *. rewrite CS,Same,(level _ _ _ (here _ _ _ _ _ _ _ _ After) Last).
        now rewrite (level _ _ _ (here _ _ _ _ _ _ _ _ Active) First) in Direct. }
  destruct Ok as [Load|[[Forward Law]|[Store Stable]]].
  - exact (RemoteLoad.read E w md os a ge mode x c ys call _ _ _ _ l pc u root s true combined
      Honest Built Labels Program Entry Load Site No Frame Replay Roots Anchor Active Scalar Pointer).
  - exact (RemoteForward.access E w md os a ge mode x c ys call _ _ _ _ l pc u root s
      Honest Built Labels Program Entry Forward Law Site No Frame Child Direct Replay Roots Anchor Active Scalar Pointer).
  - exact (RemotePayload.store E w md os a ge mode c ys call _ _ _ _ x root s l pc u
      Honest Built Labels Program Entry Stable Store Site No Frame Child Anchor Direct Active).
Qed.

Theorem load K ro words rc x l pc u : honest w rt -> program_ok md ge ->
  MissEntry.entry w md c K ro call ys words rc -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> (RemoteLoad.accepts_by true x || RemoteForward.accepts x) = true ->
  site os md x l pc -> local_objects (fn x) = [] ->
  ConvertedInvoke.nested E w md os a ge c ys c l pc u -> run l pc u.
Proof.
  intros Honest Program Entry Built Labels Ok.
  refine (access _ _ _ _ x l pc u Honest Program Entry Built Labels _).
  apply orb_true_iff in Ok as [Load|Forward]; [now left|].
  right. left. split; [|now left].
  unfold RemoteForward.accepts, SelectForwardForm.fam_forward, SelectLoadForm.access_family, RemoteForward.item in *.
  destruct (action x); try discriminate. apply andb_true_iff in Forward as [Item Rest].
  apply andb_true_iff. exact (conj (proj1 (proj1 (andb_true_iff _ _) Item)) Rest).
Qed.
End Child.

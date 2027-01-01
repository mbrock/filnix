(** A variadic function can bind a converted argument and still read
    the original word from its [[snapshot]]. The private prologue installs
    those bindings before the machine reaches the first block label. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler Amd64LoopGuard Amd64Survives Amd64Labels
  Amd64AuditInterface Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectLayout SelectDriver SelectInstall SelectHomes SelectInv
  SelectRetained SelectRuntime SelectRouting SelectVariadicStep SelectCopy PacketBodyCut OpenLocated SelectStack SelectWindows SelectFragment.
From Backend Require PacketRoot ProviderRoot SelectFamilies SelectLocalStart SelectSnapshotLines BufferEntry RootPosition RootEntry
  RootBridge ProviderBody ProviderCursor SelectRun OpenIR RootProvider RootInstall ConvertedPrefix ConvertedPath ConvertedDelivery
  RemoteReplay MissEntry Ledger SelectForwardWindow SelectImport SelectBank.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Packet.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : call_site).
Let f := call_function c.
Let s := call_machine c.
Let xs := call_arguments c.
Let m := call_memory c.
Let result := ConvertedDelivery.returned E w ge call.
Let cut := cuts os md.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) cut.

(** The private return address and the saved registers belong to the
    public adapter. The body must keep those bytes until it returns. *)
Definition anchor inner v := let t := call_machine inner in
  exists pl base resume, Abi.lower_function (Abi.module_symbols md) f = Some pl /\
    (xs = [] -> base = 0) /\ (xs <> [] -> fresh m (packet_request xs) base /\
      base + req_extent (packet_request xs) <= 2^48) /\
    inner = mkFunctionCall (impl_symbol (pl_sig pl) (name_text (fn_name f))) (private_body f)
      (ys ++ [hidden m xs base]) (promoted m xs base) t /\
    resume_at a c t resume /\ line_at a (address_of a resume) = Some resume /\
    (forall res, Abi.adapter_return (fn_ret f) = Some res -> forall j,
      (resume <= j < resume + List.length (SelectSnapshotLines.finish (call_label c) res (PacketRoot.drop f)))%nat -> cut j = false) /\
    borrowed c inner /\ PacketRoot.backed c t /\ surviving s t /\ metadata_kept w s t /\ callers_linked w s t t /\
    (forall p, stack t <= p < stack s+8 -> bytes v p = bytes t p).

(** The public packet determines the IR execution. The private call
    determines the stack pointer from which the machine built its [[frame]]. *)
Definition first origin l pc v := origin = c /\ (exists x, SelectDriver.site os md x l pc) /\
  item_start os md pc /\ lc_callers l = [] /\ lf_fn (lc_frame l) = f /\ frame_ready l /\
  RemoteReplay.replay E md ge c ys l /\ RemoteReplay.replay LinkedIR.E_boundary md ge c ys l /\
  Ledger.account w m (lc_mem l) /\
  SelectBank.spare w c (lf_locals (lc_frame l)) (lc_mem l) /\ PacketRoot.backed c v /\ resident w md c l v /\
  exists inner, anchor inner v /\ active_frame w md os a inner (call_machine inner) l v.

(** The indirect call may stop at the prologue itself. In that case
    the driver already has the proof that runs it to the first block. *)
Definition initial origin l pc v := first origin l pc v \/ run first c false l pc v.

Lemma lift l p u : run first c false l p u -> run initial c false l p u.
Proof.
  intro Steps. apply as_tree in Steps. apply as_tree.
  exact (SelectRun.carry_path a E E _ _ result result ge _ c cut first initial l false l p u
    (fun _ _ _ _ _ H => H) (fun _ _ _ _ H => or_introl H) (fun _ _ _ _ _ H => H) Steps (rt_refl _ _ _)).
Qed.

(** The driver needs a body proof only when it reaches an actual
    instruction. The saved prologue proof handles the other stop. *)
Lemma restart :
  (forall l p u, reaches mode c p u -> first c l p u -> run initial c false l p u) ->
  forall l p u, reaches mode c p u -> run initial c (cut p) l p u -> run initial c false l p u.
Proof.
  intros Again l p u Reach Step. destruct (cut p); [|exact Step]. apply as_tree in Step.
  inversion Step; subst. match goal with H : initial _ _ _ _ |- _ => destruct H; [now apply Again|now apply lift] end.
Qed.

Theorem enter dst x b bs im ws res address outside before flags words :
  variadic_func f = true -> MissEntry.entry w md c before flags call ys words (context x) ->
  RootProvider.rows w md os a mode ge c dst x b bs im ws res address outside ->
  ProviderCursor.cursor a mode c (fun p u => reaches mode c p u /\
    exists l, ConvertedPath.path E md ge c ys xs l /\ run initial c (cut p) l p u) dst s.
Proof.
  intros Var Entry (Honest & Program & Built & Unique & Label & Placed & Out & Services & X & Fn & Act & Blocks & Phis & Object & Ret & Public & Pos & Fits & Words & Free & Image & Saves & Origin & Params & Slots & Link & Own & Read & Local & Apart & Open).
  destruct (item_facts _ _ X) as (At & Plain & Plan & Ctx & _).
  destruct (emitted_listing md os _ _ Built At Plain) as (pl & rc & P0 & C0 & Listed).
  rewrite Plan in P0. injection P0 as <-. rewrite Ctx in C0. injection C0 as <-.
  pose proof (linked_tail _ _ _ a _ _ _ Built (nth_error_In _ _ At) Plain Plan Ctx) as Names.
  pose proof (@SelectFamilies.origin_address md os rt a Built x "c" X (or_introl eq_refl)) as Symbol.
  pose proof (RootBridge.placement md os rt a mode x b bs im Built X Act Listed) as Place.
  assert (Item : In (Item (index x) (fn x) (lowered x) (context x) SelectDriver.Entry) (items md)).
  { destruct x. cbn in Act. now subst. }
  pose proof (first_site os md _ _ _ _ b bs Item Listed) as First.
  rewrite Fn in Plan,Ctx,Listed,Names,Place,First.
  destruct (Place Blocks Ret Public Image) as (Nonempty & Here & Stay & Interior & AtLabel & Length).
  specialize (First Blocks). rewrite Length in First.
  destruct First as ([Cut Begin] & locs & rest & Split & Erased & Site).
  destruct (ConvertedPrefix.admission a c w md before flags call ys words _ Var Entry) as [Adapter _].
  destruct (ConvertedPrefix.public _ _ _ _ _ _ _ _ _ _ Entry Adapter Plan Ctx) as [Ready _].
  pose proof Ready as (Member & _ & No & _).
  assert (Kind : Abi.adapter_return (fn_ret f) = Some res).
  { unfold Abi.public_object in Object. destruct (Abi.adapter_return _) eqn:K; [|discriminate].
    fold f in Object. rewrite Var in Object. injection Object. intros. congruence. }
  refine (ProviderBody.enter_by (OutsideStep:=E) (result:=result) w md a mode ge cut initial c dst outside b bs
    (lowered x) (context x) im ws res address (start os x) ys (ConvertedPath.path E md ge c ys xs)
    (fun K ro args => K = before /\ ro = flags /\ args = SelectImport.buffer_args (site_args call)) _
    Honest (ex_intro _ os (conj Built (conj eq_refl Unique))) Label Placed Out Services Blocks Object Plan Ctx Params Link Own Read Local Apart Open _).
  - right. exists before,flags,call,words. exact (conj Var (conj Entry (conj eq_refl eq_refl))).
  - intros ro base y resume more arr mem args child t init l Empty Fresh End Path Heap Canon Load Args Roots Nonneg Root Resume Addr Back Align Residents Links Paid Account Tail.
    set (inner := mkFunctionCall (impl_symbol (pl_sig (lowered x)) (name_text (fn_name f))) (private_body f) args mem t).
    assert (Private : ProviderRoot.root c inner).
    { pose proof (ProviderRoot.below _ _ Root) as Low. destruct Root as (A & B & [Same|Loan]); [rewrite Same in Low;lia|].
      exact (conj A (conj B (or_intror Loan))). }
    set (next := at_inst f init (SelectLocalStart.pending f) [] (b_label b) rest (b_jump b) mem (-2)).
    pose proof (RemoteReplay.promote E w md ge c before flags call ys words _ b bs (-1) init base Program Entry Var Blocks ltac:(lia) Fresh End Canon Load) as Replay.
    pose proof (SelectFamilies.enter ge (layout_of md) f init b bs [] (-1) mem locs rest ltac:(lia) Blocks Phis Split Erased) as Path0.
    pose proof (RemoteReplay.local E md ge c ys [] l next Program Member Replay Path0) as Next.
    pose proof (RemoteReplay.promote LinkedIR.E_boundary w md ge c before flags call ys words _ b bs (-1) init base
      Program Entry Var Blocks ltac:(lia) Fresh End Canon Load) as Boundary.
    pose proof (RemoteReplay.local LinkedIR.E_boundary md ge c ys [] l next Program Member Boundary Path0) as Typed.
    destruct Residents as (K & flags' & arrays & Held & _ & Incoming & _ & _ & _ & Pages & Lock).
    pose proof (RootEntry.install w md c inner os rt a ge (index x) (lowered x) (context x) b bs im (start os x) K flags' (fun _ => result c)
      Ready Private Back Align Nonneg eq_refl Load Args Incoming Plan Ctx Listed Blocks Ret Public Pos Fits Names Free Image Saves Origin Symbol Params) as Segment.
    assert (Steps : run first c false l (start os x) t).
    { refine (RootPosition.segment E md os a mode ge c result first _ _ _ l t Nonempty Here Stay
        ltac:(intros;apply Interior;lia) (RootEntry.transport a c inner ge _ result _ _ _ _ _ _ Private Segment (fun _ _ _ H => H)) _).
      intros dst' here v j (-> & -> & Map & Safe & Installed & Active & [Bits Agree] & Space) Target.
      cbn [destination] in Target. subst j. unfold cut.
      rewrite Interior by (destruct (rentry_lines (context x) (entry_plan (call_function c) (lowered x))); [contradiction|cbn [List.length];lia]).
      eapply routed_label; [exact AtLabel|exact (local_run _ _ _ _ _ Path0)|]. rewrite Cut. apply as_tree,SelectRun.leaf.
      assert (Vacant : SelectForwardWindow.vacant f (lf_at (lc_frame next))).
      { intros pm p q Win. apply (SelectForwardWindow.arrival f b bs None Blocks pm p q).
        refine (SelectForwardWindow.block_start f (b_label b) b locs rest _ Split Erased pm p q Win).
        unfold f. rewrite Blocks. cbn. now rewrite Walk.name_eqb_refl. }
      destruct (RootInstall.after w md c inner os rt a (lowered x) (context x) b im K flags' arrays v rest Ready Private Align eq_refl Load Args Held Incoming Pages Lock
        Plan Ctx (linked_origins _ _ Honest) Pos Fits Words Free Saves Slots Vacant Map Safe Installed Active Bits Agree Space) as (Frame & Hold & Keep).
      split; [reflexivity|]. split; [exact (Site next eq_refl eq_refl)|]. split; [exact Begin|]. split; [reflexivity|]. split; [reflexivity|]. split.
      - split; [reflexivity|]. split; [intro;unfold next,at_inst,SelectLocalStart.pending,f;cbn;now rewrite No|]. split; [cbn;lia|discriminate].
      - split; [exact Next|]. split; [exact Typed|]. split; [exact Account|]. split; [exact (RootEntry.bank w c mem f Paid No)|].
        split; [intros p H;rewrite Map;exact (Back p H)|]. split; [exact Hold|]. exists inner. split; [|exact Frame].
        exists (lowered x),base,resume. split; [exact Plan|]. split; [exact Empty|]. split; [intros H;split;auto|].
        split; [reflexivity|]. split; [exact Resume|]. split; [exact Addr|]. split.
        + intros r R. rewrite Kind in R. injection R as <-. exact Tail.
        + exact (conj (proj2 (proj2 Private)) (conj Back (conj (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Held))
            (conj (metadata_at _ _ _ _ _ _ _ _ Held) (conj Links Keep))))). }
    destruct (cut (start os x)); [apply as_tree,SelectRun.leaf;now right|now apply lift].
Qed.
End Packet.

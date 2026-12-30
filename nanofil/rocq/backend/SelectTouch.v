(** A program can test a pointer without loading or storing a value.
    The IR consumes the proof with a touch, but the processor goes
    straight from the [[check]] to the next instruction. We match that
    branch even when the program checks only one bound. *)
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse EmitInst Emit Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64File Amd64AuditEffect Amd64Labels Amd64Compiled
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Amd64EmitListing Amd64Checks Amd64Survives
  Located LocatedAllocation LocatedTyped SelectRep SelectFile Gimso SelectFragment SelectCompare SelectAccessStep
  SelectDriver SelectScalar SelectInv SelectMoves SelectLayout SelectCopy SelectWindows SelectLocalWindow
  SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource SelectLoadForm SelectLoadResult SelectLoad
  SelectLet SelectFootprint SelectRetained.
From Backend Require LocatedCuts LocatedFrameDemand SelectPollPath SelectRuntime SelectPanic.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition touch_ok x p n r al :=
  let rc := context x in
  match slot (rc_cx rc) (KLower (KTmp p)) with
  | Some _ => base_ok rc p None && SelectPanic.link_ok rc && has_kind x n r al && temp x p P && kept x p
  | None => false end.

Definition touch_item x e := match e with
  | EPlain _ (PInst (FFused (HalfCheck _ 0 n r al) (ATouch (AtValue (Tmp p)))))
  | EPlain _ (PInst (FFused (Check 0 n r al) (ATouch (AtValue (Tmp p))))) => touch_ok x p n r al
  | _ => false end.

Definition fam_touch := access_family true touch_item.

Lemma touch_source raw q p : proven_access Heap raw q p = Some (ATouch p) -> raw = Touch q.
Proof.
  unfold proven_access. intro E. repeat match type of E with
  | (if name_eqb ?x ?y then _ else _) = _ => destruct (name_eqb x y) eqn:Same
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate. apply term_eqb_eq in Same. now subst.
Qed.

Lemma touch_shape x e : touch_item x e = true -> exists p side n r al,
  touch_ok x p n r al = true /\
  (forall b, reinst_lines (context x) b e = checked_lines (context x) p None side n r al []) /\
  forall xs, selected_chunk xs e -> exists q old,
    xs = [prepared_guard q (Tmp p) side n r al old; Touch q] /\ supported_check n al.
Proof.
  unfold touch_item. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: intro Good; lazymatch type of Good with touch_ok _ ?p ?n ?r ?al = true =>
    let side := match goal with |- context [FFused (HalfCheck ?bd _ _ _ _) _] => constr:(Some bd) | _ => constr:(@None bound) end in
    exists p,side,n,r,al; split; [exact Good|]; split;
    [intro label; unfold checked_lines; cbn [reinst_lines rpinst_lines access_place rflight_load]; rewrite ?app_assoc; reflexivity|];
    intros xs Pick; destruct (selected_check xs _ [] (Tmp p) side n r al (ATouch (AtValue (Tmp p))) Pick eq_refl
      ltac:(repeat split; try congruence)) as (q & old & raw & Eq & Access & Size & _);
    rewrite (touch_source _ _ _ Access) in Eq; now exists q,old
  end.
Qed.

(** A touch changes neither the store nor the set of live objects.
    The next source location can therefore share its machine address. *)
Lemma touch_step ge lo f st locals cs b q trail rest j m fuel : prepared_insts trail = [] ->
  local_path ge lo [] (cursor f st locals cs b (Touch q :: trail ++ rest) j m fuel)
    (cursor f st locals cs b rest j m fuel).
Proof.
  intro Skip. eapply rt_trans; [|exact (local_locations ge lo [] f st locals cs b trail rest j m fuel Skip)].
  apply rt_step. split; [|split; [reflexivity|split; [reflexivity|intros n _ []]]].
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=config_of lo (cursor f st locals cs b (trail ++ rest) j m fuel)); try apply loses_same; try reflexivity.
  - apply step_next. reflexivity.
  - split; [|intros; reflexivity]. intros n k Member [Bad|Bad]; [contradiction|exfalso; apply Bad; reflexivity].
Qed.

(** Where should the IR stop when the processor loads the [[lower]]?
    If the pointer passes, we can already skip the touch. Otherwise
    we stop at the check so that the reporter can match its trap. *)
Theorem run_touch_by {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result) {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) :
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  preserving_by w md os a ge allow_locals mode (result:=result) fam_touch.
Proof.
  intros Honest Built Labels Typed x c l pc u Ok Site Cut Machine Inv.
  destruct (access_site true touch_item os md x Ok) as (ord & eb & k & e & Act & Test & Empty & Original).
  destruct (touch_shape _ _ Test) as (p & side & n & r & al & Good & Lines & Source).
  destruct (instruction_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ Built Act Empty Site Inv)
    as (s & st & locals & cs & b & pre & g & post & extra & rest & m & fuel & -> & -> & (_ & Objects & Neg & _) & Active & B & Aligned & Prefix & Pick & One & Extra & Body & Here & Inside & [End Begin] & Next).
  destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
  destruct (Source _ Chunk) as (q & old & Src & Size).
  destruct (access_interval true _ p p None q side n r al old (Touch q) All Src I)
    as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & _).
  set (tail := trail ++ extra). assert (Last : prepared_insts tail = []) by (unfold prepared_insts,tail in *; now rewrite flat_map_app,Trail,Extra).
  set (ins := original_guard q p side n r al prior :: locs ++ Touch q :: tail ++ rest).
  assert (Eq : source g ++ extra ++ rest = lead ++ ins).
  { unfold ins,tail. rewrite Code. cbn [prefix_code]. rewrite <- !app_assoc. cbn [app]. now rewrite <- !app_assoc. }
  rewrite Eq in Active,Body,Inv |- *.
  assert (Lines' : emitted x = checked_lines (context x) p None side n r al []) by (unfold emitted; rewrite Act; apply Lines).
  rewrite Lines' in Here,Inside,End,Begin,Next.
  pose proof (proj1 Site) as X. destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  pose proof Inv as [Ready Outside Origin Path Replay Back _ Roots Program Live].
  pose proof Program as (Valid & Plain & Reads & Env). pose proof (valid_function_temps _ _ Valid At) as Unique.
  assert (Q : In (q,A) (function_temps (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
    apply in_flat_map. exists (original_guard q p side n r al prior). split; [|now left].
    rewrite Body. apply in_or_app. right. apply in_or_app. right. now left. }
  unfold touch_ok in Good. cbn zeta in Good. destruct (slot _ _) as [off|] eqn:Slot; [|discriminate].
  rewrite !andb_true_iff in Good. destruct Good as [[[[Base Frame] Kind] PI] PH].
  apply temp_member in PI. apply kind_member in Kind.
  set (lo := layout_of md). set (pm := lo_place lo (fn x)).
  assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
  assert (LP : pm_lower pm p = HSlot off).
  { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc. unfold kept in PH. now rewrite PH,Slot. }
  assert (Ghost : pm_home pm q = HGhost q false).
  { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
    exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ Unique H (or_introl eq_refl) Q). }
  set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
  assert (Use : In p (next_uses (lf_at (lc_frame cur)))) by
    exact (checked_use pm p p None gap q side n r al prior _ _ _ eq_refl).
  pose proof Roots as (K & ro & arrays & Ret & _ & [Old _] & _).
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Strip Old) as (_ & Reach & Current).
  pose proof (here _ _ _ _ _ _ _ _ Active) as Rep. pose proof (bounds_at _ _ _ _ _ _ _ _ Active) as Bounds.
  assert (Image : body pm (context x) s st u).
  { destruct Rep as (pl & rc & Plan' & Ctx' & Image). cbn [at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Image.
    rewrite Plan in Plan'. injection Plan' as <-. rewrite Ctx in Ctx'. now injection Ctx' as <-. }
  rewrite <- Inventory in PI,Q.
  destruct (read_base a c lo x pm s st u p off None 0 Pm PH Base PI LP Image (Typed _ _ Ready Reach p P Use PI) eq_refl Bounds)
    as (addr & cap & Input & Lower & Bits & Fits & Move).
  { intros ofs Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P ofs Plan Ctx);
      cbn [at_inst lc_frame lf_fn]; rewrite <- Pm; [exact PI|now left]. }
  assert (Access : slot_access (context x) c s m u off S64 Read).
  { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Image))].
    eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P off Plan Ctx); cbn [at_inst lc_frame lf_fn]; rewrite <- Pm; [exact PI|now right]. }
  rewrite Inventory in PI. destruct (named_operand w md rt K m ro u (lc_frame cur) p _ off Honest Current PI Use Bits LP) as [Root Link].
  assert (U : forall k, In (q,k) (pm_temps pm) -> k = A).
  { rewrite Inventory in Q |- *. intros j J. exact (LocatedCuts.unique_class _ _ _ _ Unique J Q). }
  destruct (access_path ge md (fn x) st locals cs (b_label b) gap locs (Touch q :: tail ++ rest) (b_jump b) m fuel p p None 0 q addr cap
    side n r al prior w c K ro arrays u _ (conj Count (fun _ => conj Program (conj Ready (conj Reach
      (replay_local _ _ _ _ _ _ _ Program Ready Replay Strip))))) (retained_heap _ _ _ _ _ _ _ _ Ret) Root
    eq_refl Gap Skip eq_refl Input Lower Fits (proj1 (proj1 Size)) Q U Ghost Inventory) as [Half Check].
  set (answer := access_res m (raw_address addr 0) cap n r al).
  assert (Target : exists out code, let next := cursor (fn x) out locals cs (b_label b) code (b_jump b) m fuel in
    local_path ge lo [] cur next /\ (answer = Some ok -> code = rest /\ only_ghosts st out) /\
    (forall why, answer = Some (RTrap why) -> next = cur)).
  { destruct answer as [[[]|why|why]|] eqn:A; try (exists st,ins; split; [apply rt_refl|split; [discriminate|reflexivity]]).
    destruct (Check ok A) as (out & Run & Only & _). exists out,rest. split.
    - eapply rt_trans; [exact Run|exact (touch_step _ _ _ _ _ _ _ _ _ _ _ _ _ Last)].
    - split; [now split|discriminate]. }
  destruct Target as (out & code & Run & Pass & Fail).
  set (next := cursor (fn x) out locals cs (b_label b) code (b_jump b) m fuel).
  assert (Heap : retained_on w md c next u K ro arrays) by (destruct Ret; constructor; assumption).
  pose proof (rt_trans _ _ _ _ _ Strip Run) as Steps.
  refine (checked_segment_by Failure os md x a mode ge lo (region_post m (rep os md (inv_by w md os a ge allow_locals mode))) w c s
    (at_inst (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel) next u K ro arrays p addr off None 0 cap side n r al (start os x) []
    Built Labels X Frame Kind (report_at w md os a c s _ u K m ro (lc_frame cur) p _ off _ _ _ _ Ready Active Plan Ctx Image Current PI Use Bits LP)
    Heap Root Link (Move _) Slot Access (local_run _ _ _ _ _ Steps) Half Size Here Inside _ _).
  - intros why Bad. fold next in Fail. rewrite (Fail why Bad). exact (Check _ Bad).
  - intros i t Ok' _ Len Bytes Map _ _ Keep _ _. destruct (Pass Ok') as [Done Only]. subst code.
    cbn [List.length] in Len. rewrite Nat.add_0_r in Len. subst i. rewrite End. apply as_tree, SelectRun.leaf. split; [reflexivity|]. split; [now apply Next|].
    assert (State : active md s next t).
    { exists (lowered x),(context x). split; [exact Plan|]. split; [exact Ctx|]. apply Keep. eapply ghost_body; eassumption. }
    assert (Effect : private_effect s (at_inst (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel) u next t).
    { split; [reflexivity|]. split; [reflexivity|]. split; [exact (proj1 Only)|]. split; [exact Map|]. split; [reflexivity|intros y _; now rewrite Bytes]. }
    constructor; try assumption.
    + exact (proj1 (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Steps)).
    + exact (replay_local _ _ _ _ _ _ _ Program Ready Replay Steps).
    + unfold backed. rewrite Map. exact Back.
    + apply running; [|exists s; eapply keep_frame; eassumption|exact Begin]. split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
    + eapply private_roots; [exact Ready|exact Active|exact State|exact Roots|exact Effect|reflexivity|discriminate|discriminate|exact (SelectRuntime.linked_origins _ _ Honest)|exact Program|exact Path|exact Live|apply unchanged_words; exact Bytes| |].
      * intros K0 ro0 pl rc f Lower0 Ctx0 Meta BP Before. pose proof (proj1 Before) as Current0. rewrite BP in Current0.
        eapply SelectMapFlow.flow_row with (last:=out); [exact Lower0|exact Ctx0|apply fixed_slots; exact Bytes|exact Meta|exact Current0].
      * intros K0 ro0 Meta Before. eapply local_demands; [exact Valid|exact Plain|exact Reads|exact Env|exact Ready|exact Path|exact Steps|apply fixed_slots; exact Bytes|exact Rep|exact State|exact Meta|reflexivity|exact Before].
    + eapply keep_locals; [exact Active|exact State|exact Live|discriminate|discriminate|exact Effect|].
      split; [reflexivity|]. split; [|apply unchanged_words; exact Bytes]. symmetry.
      exact (access_declarations lead p p None gap q side n r al prior locs (Touch q) tail rest Lead Gap Skip Last I).
Qed.
Definition run_touch {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result) {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :=
  @run_touch_by result Failure OutsideStep w md os rt a ge (FileRun a hs).
End CallerMode.

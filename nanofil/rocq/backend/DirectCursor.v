(** An ordinary direct cursor sends the processor either to a named
    function or to a getter. The caller's choice fixes the instruction,
    but it need not fix the callee's argument capabilities. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Memory Semantics Steps ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectImport SelectCrossEdge FunctionImage FileCuts ImageViews ImageExtended.
From Backend Require LinkedIR LinkedRows ImagePoint ImageAdmission PacketRoot UniqueCheck.
From Backend Require DirectEntry DirectInventory DirectPolicy DirectMachine DirectHistory StackWindow.
From Backend Require BufferedOrigin EntryCarry DirectPrefix Push NativeEntry.
Import ListNotations.
Local Open Scope string_scope.
Section Direct.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Variable scope : id -> bool.
Variable sites : world -> id -> function_call -> Prop.
Variable request : DirectMachine.ByRequest.requests count.
Let admitted := ImageAdmission.entry_with files sites.
Let cur := DirectMachine.ByRequest.cursor files locate relocate V L request.

(** The processor may return from a getter on behalf of the caller.
    Only a body return supplies an outcome from the IR. *)
Definition actual (frame : @suspended count) (prev : BufferedOrigin.binding) (i caller : id) D c (how : BufferedOrigin.binding) v :=
  caller = i -> DirectHistory.actual files V L i D c v.
Let W := active_world V.
Let account := explains_extended files locate units relocate V L start first.
Definition called i D c := NativeEntry.called_at files locate units relocate V L start first i D c BufferedOrigin.ordinary.

(** A getter runs in another file on the caller's behalf. We retain
    the caller's argument agreement while the getter owns the cursor. *)
Definition state (rest : list (@suspended count * BufferedOrigin.binding)) i caller D c how p u :=
  (how = BufferedOrigin.ordinary /\ globals files V (call_memory c) /\
    caller = i /\ scope i = true /\ admitted (W i D) i c /\ DirectInventory.anchor (W i D) first c /\
    PacketRoot.stack_space (W i D) c /\ (stack (call_machine c) <= stack (call_machine first))%Z /\
    StackWindow.within first c /\ called i D c /\ ready (W i D) (program (files i)) c /\
    DirectPrefix.finish files locate V L first (map fst rest) i D c /\ cur i D c p u) \/
  (how = BufferedOrigin.ordinary /\ globals files V (call_memory c) /\
    caller <> i /\ agrees c /\ ImagePoint.visiting files locate relocate V L (map fst rest) i caller D c p u).
Hypothesis Closed : closed_scope files locate units start scope.
Variable other : id -> nat -> line -> Prop.
Hypothesis Cases : DirectMachine.ByRequest.cases files locate units relocate V L request other.
Hypothesis Indirect : forall i p l, other i p l -> l = fast_line.
Hypothesis Good : forall i, scope i = true -> built (files i).
Hypothesis Envs : LinkedRows.environments L.
Hypothesis Place : placed files locate units relocate.
Hypothesis Linked : image_linked files locate units relocate.
Hypothesis Table : forall i n b, table (files i) n = Some b ->
  exists sig x, fast_object (shared_world V) n = Some (sig,x) /\ symbol_name b = impl_symbol sig (name_text n).
Hypothesis InventoryOK : forall j, DirectEntry.check V first j (program (files j)) = true.
Hypothesis Laws : forall j, view_laws files V j.
Definition dynamic := forall i D origin site b xs m p u F thread d name j q,
  let c := invoke b xs m u (address_of (addr (files i)) (S p)) in
  sites (W i D) i origin -> direct_ask (W i D) (files i) origin site b xs m p u F thread d name ->
  overrides files units i name j q -> direct_route L (files i) (files j) site b q ->
  called j d c -> (stack (call_machine c) < stack (call_machine first))%Z ->
  honest (W j d) (rt (files j)) /\ sites (W j d) j c.
Hypothesis Dynamic : dynamic.
Hypothesis Select : forall i D c p, scope i = true -> admitted (W i D) i c -> called i D c ->
  ready (W i D) (program (files i)) c -> PacketRoot.stack_space (W i D) c ->
  label_pc (code (files i)) (call_label c) = Some p -> cur i D c p (call_machine c).
Hypothesis Routes : forall i D c, called i D c -> admitted (W i D) i c ->
  ready (W i D) (program (files i)) c -> PacketRoot.stack_space (W i D) c -> DirectPolicy.routes files units V L i D c.
Let crossing := Push.crossing files locate relocate start first first.
Lemma override log i p u j q v rest D origin how : crossing log i p u j q v ->
  account log rest i i D origin how -> state rest i i D origin how p u ->
  Push.override (extra:=nil) files units V L first state i p u j q v rest D origin how.
Proof.
  intros (Run & _ & _ & op & suf & args & h & At & Step) Parent
    [(-> & _ & _ & Scope & Start & Anchor & ParentSpace & Bound & Within & Called & Ready & End & Cursor)|(_ & _ & Ne & _)]; [|contradiction].
  intros site b xs m F thread d name C Over Ask Target Facts.
  destruct (proj1 Facts) as [Room Global].
  destruct (DirectMachine.ByRequest.choose files locate units relocate V L i D origin request other Cases Linked
    _ _ _ _ _ _ _ _ _ Cursor At Step) as [Extra|Named].
  { destruct Ask as (_ & _ & _ & _ & _ & _ & Line & _). rewrite At,(Indirect _ _ _ Extra) in Line. discriminate. }
  destruct Named
    as [(symbol & s0 & b0 & xs0 & m0 & f0 & th0 & d0 & Eq & Over0 & Ask0 & Can & _)|(key & answer & Eq & _)].
  2: { destruct Ask as (_ & _ & _ & _ & _ & _ & Line & _). rewrite At,Eq in Line. discriminate. }
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
  assert (Pushed : v = call_machine C).
  { unfold step in Step. rewrite Away in Step. unfold enter_local in Step.
    destruct (_ && _)%bool; [now inversion Step|discriminate]. }
  subst v.
  assert (Reached : called j d C).
  { exists (into i p u j q::log),((Suspend i (S p) D origin (receives L (files i) (files j) (W i D) d F C
      (address_of (addr (files i)) (S p)) site xs m),BufferedOrigin.ordinary)::rest),q.
    split; [exact (execute files locate relocate start first log i p u op suf args h j q (Some (into i p u j q)) _ Run At Step)|].
    split; [exact (proj2 (proj2 Target))|].
    eapply override_call; [exact Parent|exact Over|exact Ask|exact Target|exact Facts]. }
  pose proof (proj1 (proj2 Closed i Scope) _ _ _ Over) as There.
  pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter0 & (_ & _ & Base & _ & Less & _) & _).
  fold C in Enter0,Less. pose proof (Z.lt_le_trans _ _ _ Less Bound) as Smaller.
  pose proof (DirectEntry.inherit_space _ (W j d) _ _ _ Enter0 Base Less eq_refl eq_refl ParentSpace) as ChildSpace.
  destruct (Dynamic i D origin site b xs m p u F thread d name j q
    (proj2 (proj2 (proj2 Start))) Ask Over Target Reached Smaller) as [Runtime Sites].
  destruct (Routes i D origin Called Start Ready ParentSpace _ _ _ _ _ _ _ _ _ _ _ _ Ask Over) as [Route Found].
  pose proof (find_fn_in _ _ _ Found) as Member.
  rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good j There)))))) in Member.
  destruct (DirectEntry.cross V first i j D origin (files i) (files j) site b xs m p u F thread d name
    (InventoryOK j) (Good j There) Anchor Ask Found (Table i _ _ (proj1 Ask)) (proj1 (proj2 Can))
    (EntryCarry.pending files V j D C Global) (requirements files V j D C (Laws j) Member Room)) as [Cross Anchor2].
  destruct (DirectPolicy.admit files locate units relocate V L i D Linked (Good i Scope) Place
    sites origin site b xs m p u F thread d name j q Start Over Ask Route Cross Runtime Sites) as (_ & Unique & _ & Child & Fixed & _ & Pc).
  pose proof (StackWindow.child first origin C _ _ F _ Fixed (proj1 Anchor2) Enter0 Base Less Bound) as Slots.
  left. split; [reflexivity|]. split; [exact Global|]. split; [reflexivity|]. split; [exact There|].
  split; [exact Child|]. split; [exact Anchor2|]. split; [exact ChildSpace|]. split; [exact (Z.lt_le_incl _ _ Smaller)|].
  split; [exact Slots|]. split; [exact Reached|]. split; [exact Fixed|]. split.
  - intros y Actual. destruct (DirectPrefix.packet_result files V L _ _ _ _ Fixed Actual) as (o & before & Result).
    fold C in Pc. rewrite Pc,(proj1 Unique). intro Map. pose proof (proj1 Route) as Link.
    destruct Cross as (_ & _ & _ & _ & _ & _ & _ & Nonvar & _).
    destruct Ask as (_ & _ & Name & Sig & Params & (tag & Code & _) & _ & _ & _ & Cont & _ & _ & Context & Enter & Source & Reg).
    destruct (ImageAdmission.accept files V L i D origin j site b xs m p u F thread d
      Envs ParentSpace Nonvar Link Name Found Sig Params (ex_intro _ tag Code) Cont Context Enter Source Reg _ y o before (fun _ _ => Within y Map) Result)
      as [Address Delivery].
    eexists. exists (map fst rest). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|now exists o].
  - exact (Select j d C q There Child Reached Fixed ChildSpace (proj2 (proj2 Target))).
Qed.
End Direct.

(** A pointer call fixes the return address but may admit several
    descriptions of the callee's arguments. We start a cursor for each
    one and prove its receipt from the memory that the callee returns. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Memory Semantics Steps ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectImport SelectCrossEdge FunctionImage FileCuts ImageViews ImageExtended.
From Backend Require LinkedIR LinkedRows ImagePoint ImageAdmission PacketRoot UniqueCheck.
From Backend Require DirectEntry DirectInventory DirectPolicy DirectMachine StackWindow.
From Backend Require BufferedOrigin EntryCarry DirectPrefix Push NativeEntry.
From Backend Require HitCursor HitEntry HitMachine HitReturn FastEvent ImageCore SelectCrossProtect
 SelectFileExit SelectReturn ViewTransport ExitHistory DirectHistory Spine DirectCursor.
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
Let admitted := ImageAdmission.entry_with files sites.
Let cur := HitCursor.cursor files locate units relocate V L first scope.
Let W := active_world V.
Let account := explains_extended files locate units relocate V L start first.
Let called := DirectCursor.called files locate units relocate V L start first.
Let state := DirectCursor.state files locate units relocate V L start first scope sites (HitCursor.request files locate units relocate V L first scope).
(** The loader supplies the linked environments and the inventory of
    origins. Selection covers every admitted entry in scope, including
    calls below the root where the runtime supplies fresh site facts. *)
Hypothesis Envs : LinkedRows.environments L.
Hypothesis Good : forall i, scope i = true -> built (files i).
Hypothesis InventoryOK : forall j, DirectEntry.check V first j (program (files j)) = true.
Hypothesis Laws : forall j, view_laws files V j.
Hypothesis Dynamic : forall j D c, called j D c ->
  (stack (call_machine c) < stack (call_machine first))%Z -> honest (W j D) (rt (files j)) /\ sites (W j D) j c.
Hypothesis Select : forall i D c p, scope i = true -> admitted (W i D) i c -> called i D c ->
  ready (W i D) (program (files i)) c -> PacketRoot.stack_space (W i D) c ->
  label_pc (code (files i)) (call_label c) = Some p -> cur i D c p (call_machine c).
Let crossing := Push.crossing files locate relocate start first first.
(** The instruction fixes the destination. For each explanation of its
    arguments, we prove that the child can start and that its return
    supplies the receipt that this particular explanation requires. *)
Theorem fast log i p u j q v rest D origin how : crossing log i p u j q v ->
  account log rest i i D origin how -> state rest i i D origin how p u ->
  Push.fast (extra:=nil) files locate relocate V L first state i p u j q v rest D origin how.
Proof.
 intros (Run & _ & _ & op & suf & args & h & At & Step) Parent Current d c receive Fast Facts.
 destruct Fast as [i D origin how p u j q site b xs ys m F thread d A B w k C Route Ask].
 destruct Current as [(-> & _ & _ & Scope & Start & Anchor & ParentSpace & Bound & Within & Called & Ready & End & Cursor)|(_ & _ & Ne & _)];[|contradiction].
 pose proof Ask as (_ & _ & _ & _ & _ & Found & (_ & _ & Target) & _ & _ & _ & _ &
   (Cont & _ & Context & [(Valid & _ & Base & Loan & Less & Links & Rows & Mapped) Sources] & Line & Wire & Enter) & _ & Reg & _).
 unfold A in Line. rewrite Line in At. injection At as <- <- <-.
 destruct (HitCursor.focus files locate units relocate V L first scope i D origin p u h j q v Cursor Line Step)
   as (accept & [(There & Unique & (_ & Can & _) & Floor & Check) _] & _).
 destruct (HitMachine.crossing files locate relocate i _ _ _ _ _ _ Step) as (_ & _ & Pushed & Ne & Addr).
 pose proof (HitCursor.alternate files locate V L i D origin site b xs ys m p u F thread d j q Check Ne Addr Ask) as Match.
 change (v = call_machine C) in Pushed. subst v.
 assert (Reached : called j d C).
 { exists (into i p u j q::log),((Suspend i (S p) D origin (FastEvent.fast_receives L A B w d F C k site xs m),BufferedOrigin.ordinary)::rest),q.
   split;[exact (execute files locate relocate start first log i p u _ _ _ h j q (Some (into i p u j q)) _ Run Line Step)|]. split;[exact Target|].
   eapply fast_call;[exact Parent|econstructor;[exact Route|exact Ask]|exact Facts]. }
 destruct Facts as [[Room Global] _]. fold C in Less,Enter,Context,Wire,Reg,Links,Rows,Mapped,Sources.
 pose proof (Z.lt_le_trans _ _ _ Less Bound) as Smaller.
 pose proof (DirectEntry.inherit_space _ (W j d) _ _ _ Enter Base Less eq_refl eq_refl ParentSpace) as ChildSpace.
 destruct (Dynamic j _ _ Reached Smaller) as [Runtime Sites].
 pose proof (find_fn_in _ _ _ Found) as Member. unfold B in Member.
 rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good j There)))))) in Member.
 destruct (HitEntry.cross V first L i j D origin A B site b xs ys m p u F thread d q (InventoryOK j) (Good j There)
   Anchor Ask Ready Floor Can (EntryCarry.pending files V j D C Global) (requirements files V j D C (Laws j) Member Room)) as [Cross Anchor2].
 pose proof (ImagePoint.fixed_not_adapter _ _ _ Ready) as Ordinary.
 assert (Plain : BufferedOrigin.buffered origin = false).
 { unfold BufferedOrigin.buffered. rewrite (ready_agreement _ _ _ Ready),Ordinary. reflexivity. }
 unfold BufferedOrigin.lent in Loan. rewrite Plain in Loan.
 assert (Fixed : ready (W j d) (program B) C).
 { refine (ImageCore.cross_ready_without_sites V D i j (program A) (program B) origin F C thread d (rt A)
    Valid Ready (proj1 Start) Cross Base Loan Less Wire Enter Links Rows _ Sources Reg).
   split;[exact Mapped|]. destruct Context as (_ & _ & _ & _ & Words). now rewrite Base in Words. }
 assert (Pc : SelectReturn.caller_pc (call_machine C) = k) by exact (eq_trans (proj1 Enter) Cont).
 assert (Child : admitted (W j d) j C).
 { split;[exact Runtime|]. split;[now left|]. split;[|exact Sites].
   change (line_at (addr B) (SelectReturn.caller_pc (call_machine C)) = None). rewrite Pc. exact (proj2 Unique j Ne). }
 pose proof (StackWindow.child first origin C _ _ F _ Fixed (proj1 Anchor2) Enter Base Less Bound) as Slots.
 left. split;[reflexivity|]. split;[exact Global|]. split;[reflexivity|]. split;[exact There|].
 split;[exact Child|]. split;[exact Anchor2|]. split;[exact ChildSpace|]. split;[exact (Z.lt_le_incl _ _ Smaller)|].
 split;[exact Slots|]. split;[exact Reached|]. split;[exact Fixed|]. split.
 - intros y (o & last & ls & [Result Clean] & Book). rewrite Pc in Result,Clean,Book |- *.
   unfold k,A. rewrite (proj1 Unique). intro Full.
   assert (Moved : SelectFileExit.cleanup_result (LinkedIR.E_link L) (rebind w d) (env B) ls C (Returned k) y o last).
   { split;[exact Result|]. intros z Eq. destruct (Clean _ Eq) as (t & Delivery & Rest). exists t.
     exact (conj (ViewTransport.transport V d j i _ _ _ _ _ _ _ Delivery) Rest). }
   assert (Space : SelectCrossProtect.stack_space w origin).
   { unfold PacketRoot.stack_space,PacketRoot.stack_end in ParentSpace. now rewrite Ordinary in ParentSpace. }
   assert (Lender : BufferedOrigin.lender origin = origin) by (unfold BufferedOrigin.lender;now rewrite Plain).
   destruct (HitReturn.through L w A B origin BufferedOrigin.ordinary site b xs ys m p u F thread d q y o last ls m
     Envs Ask Match ltac:(now rewrite Lender) ltac:(rewrite Lender;exact (Within y Full)) (ExitHistory.begin _ _ m) (Book k eq_refl) Moved)
     as (t & Given & Accepted & _).
   eexists. exists (map fst rest). split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. now exists o,t.
 - exact (Select j d C q There Child Reached Fixed ChildSpace Target).
Qed.
(** Only the child selected by the caller needs to resume its instruction
    proof. Its actual return supplies the cleanup and the ledger. *)
Theorem choose log i p u j q v : crossing log i p u j q v ->
 nth_error (code (files i)) p = Some fast_line ->
 Spine.covers (extra:=nil) files locate units relocate V L start first state log i p u ->
 Spine.suspend (extra:=nil) files locate units relocate V L start first first state (DirectCursor.actual files V L) log i p u j q.
Proof.
 intros (_ & _ & _ & op & suf & args & h & At & Step) Line Cover rest caller D c how Parent.
 destruct (Cover _ _ _ _ _ Parent) as [(-> & Global & -> & Scope & Start & Anchor & Space & Bound & Within & Called & Ready & End & Cursor)|
   (-> & Global & Ne & Agree & _ & st & Here & All)].
 2: { destruct (All _ _ Here) as (_ & _ & _ & _ & Go).
      destruct (Go _ _ _ _ _ _ At Step) as [(k & Eq & _)|[(k & r & Eq & _)|(n & why & _ & Eq & _)]]; discriminate. }
 rewrite Line in At. injection At as <- <- <-. split;[reflexivity|].
 destruct (HitCursor.focus files locate units relocate V L first scope i D c p u h j q v Cursor Line Step)
   as (accept & (_ & d & child & receive & Fast & Facts & ->) & Resume).
 exists receive,j,d,child,BufferedOrigin.ordinary. split;[eapply fast_call; eassumption|].
 intros t _ Actual Map Replay. specialize (Actual eq_refl). left. split;[reflexivity|]. split;[exact Global|].
 split;[reflexivity|]. do 8 (split;[assumption|]). split;[exact End|].
 apply Resume;[|exact Replay]. split;[exact (Within t Map)|].
 assert (Pc : SelectReturn.caller_pc (call_machine child) = address_of (addr (files i)) (S p)).
 { inversion Fast;subst. match goal with H:FastEvent.fast_ask_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
   destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (Cont & _ & _ & _ & _ & _ & Enter) & _);
   exact (eq_trans (proj1 Enter) Cont) end. }
 unfold DirectHistory.actual in Actual. rewrite Pc in Actual. exact Actual.
Qed.
End Direct.

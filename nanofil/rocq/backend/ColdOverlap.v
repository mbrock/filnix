(** A table call can also have an ordinary [[getter]] explanation.
    The ordinary cold rule requires a declaration with no relocations.
    A checked table contains at least one symbol, so only the warm
    rule can explain this same instruction. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Amd64AuditRegisters
  Amd64AuditTransfer Amd64NativeHeap Located Gimso SelectTerms SelectRep SelectRuntime
  SelectRetained SelectHelper SelectCold SelectGetter SelectGetterRoots SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require ColdRequest ColdPolicy ColdAlternative ColdGetter ColdProvider GetterRelocProbe FrozenCold
  DirectManifest NextChoice DirectProvider DirectGetter JointInvariant GetterState GetterMatch ReturnRows
  BufferedOrigin BufferedVisit PacketTransfer ImagePolicy Push LinkedStack Frozen ImageEnvironment
  StackWindow ImageGetter Ownership.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma retains xs off rs : snd (EmitData.payload_items xs off rs) = [] -> rs = [].
Proof.
  revert off rs. induction xs as [|x xs IH]; intros off rs; [exact (fun H => H)|].
  cbn [EmitData.payload_items]. destruct (EmitData.payload_item x off rs) as [[l a] more] eqn:Item.
  destruct (EmitData.payload_items xs a more) as [[ls b] last] eqn:Tail.
  intro Empty. specialize (IH a more). rewrite Tail in IH. specialize (IH Empty). subst more.
  apply (f_equal (@snd _ _)) in Item.
  destruct x; try match goal with w : width |- _ => destruct w end; try exact Item; discriminate.
Qed.

Section Image.
Context {count:nat} {extra:list ptr}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs s frames gs).
Variable i j : id.
Variable D : footprint.
Let A := files i.
Let B := files j.
Let w := active_world V i D.

(** The loader accepts just one declaration of this name. Its first
    item already contributes a relocation that later items preserve. *)
Lemma nonempty n q g a its flag :
  ColdGetter.check files locate relocate V T data hs s frames gs i n = Some (j,q,g,a,its) ->
  ~ no_relocations files j n flag.
Proof.
  unfold ColdGetter.check. destruct (relocate _ _) as [x|]; [|discriminate].
  destruct (imported_data _ _) as [[h []]|]; try discriminate.
  destruct (locate x) as [[k r]|]; [|discriminate]. destruct (Fin.eq_dec i k); [discriminate|].
  destruct (_ && _); [|discriminate]. unfold ColdGetter.row. cbv zeta.
  destruct (label_pc _ _); [|discriminate].
  destruct (ColdProvider.replay _ _ _ _ _ _ _ _ _ _) as [[[[md b] t] xs]|] eqn:Replay; [|discriminate].
  destruct (_ && _); [|discriminate]. cbn [option_map]. intros [= <- <- <- <- <-] (lk & align & ys & fs & InY & _ & _ & Empty).
  pose proof (ColdProvider.linked _ _ _ _ _ _ _ _ _ _ _ _ _ _ Replay) as (_ & _ & _ & _ & _ & Test).
  unfold ColdProvider.replay in Replay. cbn beta in Replay.
  destruct (ColdProvider.declared _ _) as [it|] eqn:Decl; [|discriminate].
  unfold ColdProvider.declared in Decl. remember (filter _ _) as rows eqn:Rows.
  assert (Member : In (IData n lk align ys) rows).
  { rewrite Rows. apply filter_In. split; [exact InY|]. unfold name_eqb. now rewrite term_eqb_refl. }
  destruct rows as [|z [|y zs]]; try discriminate. destruct Member as [->|[]]. injection Decl as <-.
  destruct lk; try discriminate. destruct (ColdProvider.local _ _ _); [|discriminate].
  destruct (ImageEnvironment.symbol _ _ _); [|discriminate]. destruct (_ && _); [|discriminate].
  injection Replay as _ _ _ Eq. subst ys. unfold FrozenCold.start,FrozenCold.test_array in Test.
  apply andb_true_iff in Test as [Test _]. apply andb_true_iff in Test as [Test _].
  destruct xs as [|y xs].
  { apply andb_true_iff in Test as [Test _]. apply andb_true_iff in Test as [Test _].
    apply andb_true_iff in Test as [_ Bad]. discriminate. }
  pose proof (GetterRelocProbe.selected _ _ _ _ _ _ _ _ O y Test eq_refl) as Head.
  destruct y; try discriminate. cbn [EmitData.payload_items EmitData.payload_item] in Empty.
  destruct (EmitData.payload_items xs _ _) as [[ls pos] rs] eqn:Tail.
  apply (f_equal (@snd _ _)) in Tail. pose proof (retains _ _ _ (eq_trans Tail Empty)) as Bad. discriminate.
Qed.

(** A matching assembly symbol alone need not identify the IR name.
    The binding of the other explanation resolves that ambiguity.
    The provider then needs no helper loan for the published pair. *)
Theorem warm c how rest p q x u n receive accept :
  built A -> built B -> LinkedStack.on_stack raw V providers start first ->
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  ColdPolicy.cut (extra:=extra) raw locate relocate V providers T data hs s frames gs i D j q how c p x u accept ->
  getter_route files locate i j q n -> helper_form x = ins0 "call" [plt (getter_symbol (name_text n))] ->
  ReturnRows.requested raw V providers i D c how j n x u receive ->
  JointInvariant.visit (extra:=extra) raw locate relocate V providers first
    ((Suspend i (S p) D c receive,how)::rest) j i D c how q (push_address u (address_of (addr A) (S p))).
Proof.
  intros (Valid & _ & _ & Env) Build Runtime (Called & _ & [Src _] & Honest & _)
    (k & l & K & ro & arr & -> & At & Away & Push & Kind & Old & New & _ & _ & Room & State & _)
    Route Form Req.
  fold files in Old,New. unfold DirectGetter.provided in Old. unfold ColdAlternative.provided in New.
  destruct (DirectGetter.library files V i k); [discriminate|].
  apply andb_true_iff in New as [Agree Test]. rewrite Agree in Old.
  destruct (ColdAlternative.resolved files locate relocate V T data hs s frames gs i D k u j q Test Env Honest Kind Away)
    as (_ & Row & PC & Same & [Plain|[Value (g & a & its & Check & _)]]).
  { rewrite Plain in Old. discriminate. }
  assert (Bind : getter_binding files w i j n).
  { destruct Req as [Ord|[_ (_ & _ & l' & K' & ro' & arr' & h & flag & Data & _)]]; [|right; now exists h].
    destruct Ord as [b [Fn|(h & Data & _)]|l' K' ro' arr' h flag _ _ Data _ _ _ _ _ _];
      [left; now exists b|right; now exists h|right; now exists h]. }
  change (ins0 "call" [plt (DirectProvider.sym_of k)] = ins0 "call" [plt (DirectProvider.sym_of n)]) in Form.
  injection Form as Names. specialize (Same n ltac:(unfold DirectProvider.sym_of; now rewrite Names) Bind). subst k.
  pose proof (nonempty n q g a its) as Reloc.
  destruct Req as [Ord|[_ (_ & _ & l' & K' & ro' & arr' & h & flag & _ & _ & Plain & _)]];
    [|exact (False_rect _ (Reloc flag Check Plain))].
  destruct Ord as [b Pair|l' K' ro' arr' h flag _ _ _ _ Plain _ _ _ _]; [|exact (False_rect _ (Reloc flag Check Plain))].
  pose proof Room as ([Low High] & _ & Limit & Bound & _).
  pose proof (Runtime j D (LinkedStack.reached_with (extra:=extra) raw units V providers locate relocate start first i D c how Called)) as Service.
  pose proof (proj1 (BufferedVisit.protected _ _ _ _ Src)) as Protected.
  destruct (ImageGetter.warm files locate relocate V i D (PacketTransfer.physical c) j q n p u (lc_mem l) b Build Service
    (fun key h bit Cache z Range Stack => entry_cache _ _ _ Protected key h bit Cache z Range (or_introl Stack))
    Route Row (history_at _ _ _ _ _ _ _ _ State) Pair (PC p At) Push Limit ltac:(unfold stack_slack; lia) High)
    as (state & Start & All).
  eapply (GetterState.package (extra:=extra) raw locate relocate V providers first i j D c how p _ rest q _ state);
    [exact (proj1 Route)|exact Valid|exact Src| |exact Start].
  intros r t Here. destruct (All _ _ Here) as (Rec & Prog & Own & Instr & Run).
  split; [exact Rec|]. split; [exact Prog|]. split; [intros; apply GetterMatch.physical; now apply Own|].
  split; [now left|]. intros op suf args h action z Line Next.
  destruct (Run _ _ _ _ Line Next); [now left|right; now left].
Qed.
End Image.

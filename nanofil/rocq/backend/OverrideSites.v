(** Can either function call a runtime helper? We follow the caller
    through every choice of processor flags until it returns. We also
    check that the callee stays in its file when it receives other
    arguments at its fast entry. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64ProcedureLoop
  Gimso SelectRuntime SelectRep SelectRebind SelectRetained SelectContext SelectFramed SelectFramedSafety
  SelectImportPacket SelectImport SelectCrossEntry SelectCrossProtect SelectCrossEdge SelectCrossLinks
  SelectNine SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossCut SelectCrossExample
  SelectCrossPair FunctionImage OverrideExample.
From Backend Require LinkedIR LinkedRows SelectCrossLeaf SelectFree SelectDriver SelectGetterExample ImageOpcode ImagePolicy.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ordinary i l := match local_call (SelectCrossEdge.code (pair i)) l, helper_form l with
  | None, Ins "call" None [OPlt _] => false | _,_ => true end.

Fixpoint path (fuel : nat) i p u : Prop := match fuel with
  | O => False
  | S n => match nth_error (SelectCrossEdge.code (pair i)) p with
    | Some (Label (LSym _)) => path n i (S p) u
    | Some (Ins op suf args as l) => ordinary i l = true /\ forall h,
      match step pair locate relocate i p h l u with
      | Some (next j q _ ,v) => path n j q v
      | _ => True end
    | _ => False end end.

Lemma caller_path log i p u : reaches pair locate relocate source_id call log i p u ->
  exists n, path (S n) i p u.
Proof.
  intro Run. induction Run as [p At|log i p u name Run [n Tail] At|log i p u op suf args h j q e v Run [n Tail] At Step].
  - change (Some 5%nat = Some p) in At. injection At as <-. exists 41%nat. vm_compute. repeat constructor.
  - cbn [path] in Tail. rewrite At in Tail. destruct n; [contradiction|now exists n].
  - cbn [path] in Tail. rewrite At in Tail. specialize (proj2 Tail h) as Rest. rewrite Step in Rest.
    destruct n; [contradiction|now exists n].
Qed.

Lemma first_sites : image_sites pair locate relocate shared source_id call.
Proof.
  intros log j p l name u m A _ _ _ Run [-> _] At Actual _ [(_ & _ & _ & Kind)|[Listed _]].
  2: { unfold data_getter in Listed. rewrite Bool.andb_true_iff in Listed. destruct Listed as [_ Bad]. discriminate. }
  destruct Actual as [[Local [Form _]]|(a & _ & _ & _ & Target)].
  - destruct (caller_path _ _ _ _ Run) as [n Tail]. cbn [path] in Tail. unfold A in *. rewrite At in Tail.
    destruct l as [| |op suf args|]; try discriminate; try contradiction.
    destruct Tail as [Plain _]. unfold ordinary in Plain. rewrite Local,Form in Plain. discriminate.
  - change (external_at caller (word_at u (effective_address a u)) = Some name) in Target. cbn [caller link external_at] in Target.
    destruct (_ =? _); [|discriminate]. injection Target as <-. vm_compute in Kind. intuition discriminate.
Qed.

Lemma initial : entry pair locate relocate shared source_id call.
Proof.
  split; [apply runtime_ok; now left|]. split; [left; exact caller_ready|].
  split; [exact (proj2 (proj2 first_call))|exact first_sites].
Qed.

Lemma no_free i : ~ SelectFree.required (program (pair i)).
Proof.
  intros (_ & _ & _ & _ & f & b & src & Member & Block & Inst & _).
  destruct (either_file i) as [->| ->]; destruct Member as [E|[]]; injection E as <-.
  - destruct Block as [<-|[<-|[<-|[]]]]; try contradiction. destruct Inst as [Bad|[]]. discriminate.
  - destruct Block as [<-|[]]. contradiction.
Qed.

Lemma services : direct_services pair locate (ImageViews.constant shared).
Proof.
  intros i l name A Member Local Form.
  assert (Check : forallb (fun x => match local_call (SelectCrossEdge.code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym s)] => match symbol_address (SelectCrossEdge.rt A) s with
      | Some y => match locate y with None => true | Some _ =>
        if Fin.eq_dec i source_id then String.eqb s "pizlonated_inner" else false end
      | None => true end
    | _,_ => true end) (SelectCrossEdge.code A) = true).
  { unfold A. destruct (either_file i) as [->| ->]; vm_compute; reflexivity. }
  apply forallb_forall with (x:=l) in Check; [|exact Member]. rewrite Local, Form in Check.
  cbn [ins0 plt] in Check.
  destruct (symbol_address (SelectCrossEdge.rt A) name) as [y|] eqn:Sym; [|left; congruence].
  destruct (locate y) as [[j q]|] eqn:Found; [|left; congruence].
  destruct (Fin.eq_dec i source_id) as [->|]; [|discriminate]. apply String.eqb_eq in Check. subst name.
  right. exists leaf_id,q,inner. split; [reflexivity|]. split.
  - vm_compute in Sym. injection Sym as <-. vm_compute in Found. injection Found as <- <-.
    split; [discriminate|]. split; [reflexivity|]. eexists. now split.
  - left. exists 4096. split; [left; exact (proj1 (proj1 linked_table inner row eq_refl))|].
    split; [reflexivity|]. split; [reflexivity|]. now split.
Qed.

Lemma no_external_data : external_data pair locate.
Proof.
  intros i n [Copy _]. destruct (either_file i) as [->| ->]; [|contradiction (no_data _ Copy)].
  destruct Copy as (g & b & d & [E|[]] & B & I). injection E as <-.
  destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[]]. discriminate.
Qed.

(** No instruction along the fast path calls another file. A return
    can leave the file, but that step ends the invocation. *)
Lemma leaf_path_only c log i p u : call_label c = impl -> 8 <= stack (call_machine c) ->
  returns_outside target c -> reaches pair locate relocate leaf_id c log i p u ->
  forall n, depth log n -> n = O /\ i = leaf_id /\ amd64_reaches target c p u.
Proof.
  intros Name Low Outside Run.
  induction Run as [p At|log i p u name Run IH At|log i p u op suf args h j q e v Run IH At Step]; intros n Level.
  - inversion Level; subst. split; [reflexivity|]. split; [reflexivity|]. exists quiet,O. now apply at_entry.
  - destruct (IH n Level) as [-> [-> [hs [tick Arr]]]]. split; [reflexivity|]. split; [reflexivity|].
    exists hs,tick. eapply at_label; [exact Arr|exact At].
  - assert (Past : exists d, depth log d).
    { destruct e as [[|]|]; inversion Level; subst; eauto using empty_depth, deeper, shallower. }
    destruct Past as [d Prev]. destruct (IH d Prev) as [-> [-> Reach]].
    assert (Inside : (p <= 16)%nat).
    { refine (SelectGetterExample.getter_only target (fun k => (k <= 16)%nat) 16 20 c 12 p u
        _ eq_refl eq_refl ltac:(vm_compute; lia) (SelectCrossLeaf.leaf_all _ Low) Outside Reach). now rewrite Name. }
    assert (No : op <> "call").
    { assert (All : forallb (fun k => match nth_error listing k with
        | Some (Ins nm _ _) => negb (String.eqb nm "call") | _ => true end) (seq 0 17) = true) by reflexivity.
      apply forallb_forall with (x:=p) in All; [|rewrite in_seq; lia].
      change (nth_error listing p = Some (Ins op suf args)) in At. rewrite At in All. intros ->. discriminate. }
    pose proof (ImageOpcode.ordinary pair locate relocate leaf_id op suf args u No) as Local.
    unfold ImagePolicy.leaves in Local. unfold step in Step. destruct (foreign _ _ _ _ _ _) as [[k r]|]; [discriminate|].
    unfold routed_line in Step. destruct (outside_call _ _ _ _ _) eqn:Silent; [discriminate|].
    destruct (file_step _ _ _ _ _) as [[[z|[[y| |]| | | |]] t]|] eqn:Go; try discriminate.
    + inversion Step; subst. destruct (IH n Level) as [-> _]. split; [reflexivity|]. split; [reflexivity|].
      exact (SelectDriver.reaches_step target c p u op suf args h q v Reach At Go).
    + destruct (locate y) as [[k r]|]; [|discriminate]. inversion Step; subst. inversion Level; subst.
      match goal with H : depth log (S _) |- _ => discriminate (proj1 (IH _ H)) end.
Qed.

Lemma child_sites w c : call_label c = impl -> 8 <= stack (call_machine c) ->
  image_sites pair locate relocate w leaf_id c.
Proof.
  intros Name Low log j p l name u m A Honest Build Outside Run [-> Level] At Actual Mem Site Lock.
  assert (One : forall d, call_label d = impl -> call_machine d = call_machine c ->
    reaches pair locate relocate leaf_id d log leaf_id p u -> valid_call w name u /\ borrows w d name u).
  { intros d N E R. assert (L : 8 <= stack (call_machine d)) by now rewrite E.
    assert (Out : returns_outside target d) by (unfold returns_outside; rewrite E; exact Outside).
    destruct (leaf_path_only _ _ _ _ _ N L Out R O Level) as [_ [_ Reach]].
    eapply SelectCrossLeaf.any_sites; [exact N|exact L|exact Honest|exact Build|exact Out|exact Reach|exact At| |exact Mem| |].
    - destruct Actual as [[Local [Form _]]|(a & _ & _ & _ & Bad)]; [left; now split|discriminate].
    - unfold data_getter_site. rewrite E. exact Site.
    - rewrite E. exact Lock. }
  destruct (One c Name eq_refl Run) as [Valid Loan]. split; [exact Valid|]. split; [exact Loan|].
  apply (One (ImageOrigin.lender c)); [| |apply reach_lender; exact Run];
    unfold ImageOrigin.lender; destruct (PacketRoot.adapter c); easy.
Qed.

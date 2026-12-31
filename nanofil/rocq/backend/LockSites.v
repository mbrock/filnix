(** A crossing identifies the caller's return address even when a
    helper stops. The most recent event tells us when to start
    following the provider's local instructions. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge
  Amd64GetterCache Amd64GetterCold Amd64AuditRegisters Amd64AuditTransfer SelectCold SelectReturn
  FunctionImage ViewFiles ViewReady ViewCold LockHeap LockPublish LockHelpers LockPath.
From Backend Require ImageBinding ImageOrigin.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma tracing image find_line resolve line c log j p v : image dst = files dst ->
  (forall s, resolve dst s = symbol_address (SelectCrossEdge.rt (image dst)) s) ->
  address_of (SelectCrossEdge.addr (image src)) (S line) = 50184 ->
  reaches image find_line resolve src c log j p v ->
  forall u tail, log = into src line u dst 153 :: tail -> j = dst /\ path p v.
Proof.
  intros Provider Symbols Return Run. induction Run as [p At|log i p u name Run IH At|log i p u op suf args h j q e v Run IH At Step];
    intros x tail E; [discriminate| |].
  - destruct (IH _ _ E) as [-> Path]. split; [reflexivity|].
    rewrite Provider in At. change (nth_error (listing dst) p = Some (Label (LSym name))) in At.
    destruct Path as [p u n _ Path|p u Bad _ _]; [exact Path|]. exfalso. apply (Bad name). now apply nth_error_nth.
  - unfold step in Step. destruct (foreign _ _ _ _ _ _) as [[a b]|].
    + destruct (enter_local _ _ _ _) as [[[r|why] t]|] eqn:Push; try discriminate.
      injection Step as J Q Event T. subst j q e v. injection E as A B C F G Tail. subst i p u a b log.
      split; [reflexivity|]. apply enter. unfold enter_local in Push. destruct (_ && _); [|discriminate].
      injection Push as _ <-. unfold stack,word_at. rewrite get_set_reg_same by reflexivity. rewrite wrap_wrap.
      cbn [set_reg set_bytes bytes]. rewrite read_write_at_same,Return. reflexivity.
    + destruct (file_step _ _ _ _ _) as [[[r|[[z| |]| | | | |z]] t]|] eqn:Local; try discriminate.
      * injection Step as J Q Event T. subst j q e v. destruct (IH _ _ E) as [-> Path]. split; [reflexivity|].
        rewrite ImageBinding.symbolic in Local by exact Symbols.
        rewrite Provider in At,Local. change (nth_error (listing dst) p = Some (Ins op suf args)) in At.
        destruct Path as [p u n Lab _|p u _ _ Next]; [congruence|].
        apply (Next h). unfold at_line. rewrite (@nth_error_nth _ _ _ _ _ At). exact Local.
      * destruct (find_line z) as [[a b]|]; [|discriminate]. injection Step as J Q Event T. subst e. discriminate.
      * destruct (find_line z); discriminate.
Qed.
Lemma pc p : nth_error (listing src) p = Some (ins0 "call" [plt (getter_symbol (name_text key))]) -> p = 22%nat.
Proof.
  intro Here. assert (All : forallb (fun i => match nth_error (listing src) i with
    | Some (Ins "call" _ [OPlt (LSym "pizlonated_g")]) => Nat.eqb i 22 | _ => true end)
    (seq 0 (List.length (listing src))) = true) by (vm_compute; reflexivity).
  apply forallb_forall with (x:=p) in All; [rewrite Here in All; now apply Nat.eqb_eq|].
  rewrite in_seq. split; [lia|]. apply nth_error_Some. congruence.
Qed.
Lemma permissions packet image find_line resolve D c line u : image dst = files dst ->
  (forall s, resolve dst s = symbol_address (SelectCrossEdge.rt (image dst)) s) ->
  address_of (SelectCrossEdge.addr (image src)) (S line) = 50184 ->
  (forall name v, In name [begin_name;end_name] -> foreign image find_line resolve dst (ins0 "call" [plt name]) v = None) ->
  high (call_machine c) -> provider_sites image find_line resolve (configured packet dst D) src c dst 153 line u.
Proof.
  intros Provider Symbols Return Local H log r name v m _ Run Line Names Rep Site _.
  pose proof (underlying packet v m Rep) as Hist.
  pose proof (low_map _ _ Hist 16 ltac:(lia)) as M. pose proof (low_map _ _ Hist 24 ltac:(lia)) as N.
  split; [now apply Local|]. split.
  2: { split; [exact H|]. unfold ImageOrigin.lender. destruct (PacketRoot.adapter c); exact H. }
  destruct Names as [<-|[<-|[]]]; [left; auto|].
  destruct (tracing image find_line resolve line _ _ _ _ _ Provider Symbols Return Run u log eq_refl) as [_ Path].
  rewrite Provider in Line.
  change (nth_error (listing dst) r = Some (ins0 "call" [plt end_name])) in Line.
  destruct Path as [r v n Lab _|r v _ Guard _]; [rewrite Lab in Line; discriminate|].
  destruct (Guard (@nth_error_nth _ _ _ _ (ins0 "ud2" []) Line)) as (L & X & Y & S).
  right. split; [reflexivity|]. split.
  - destruct Site as (_ & _ & [E|[Bad|Bad]] & _); [rewrite E; exact (proj1 (proj2 H))| |];
      unfold reporter in *; simpl in Bad; intuition discriminate.
  - split; [exact S|]. split; [exact L|]. repeat split; assumption.
Qed.
Theorem sites D c : high (call_machine c) -> cold_sites files locate reloc (W src D) (W dst D) src c dst 153 key.
Proof.
  intros H p u g flag At _ _ _ _ _. apply pc in At. subst p.
  apply permissions; [reflexivity|intro; reflexivity|reflexivity|intros name v [<-|[<-|[]]]; reflexivity|exact H].
Qed.

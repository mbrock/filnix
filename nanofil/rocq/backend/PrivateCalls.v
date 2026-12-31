(** A nested call can release a private [[root]], but it cannot remove
    the object's identity. The caller's region history therefore lets us
    check registration at each library call inside a compiled body. *)
From Stdlib Require Import List ZArith Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Identity Validate ExternalCalls ExternalMachine.
From Backend Require Import OpenIR LinkedIR InitialCaps SelectCrossEdge LocatedMemory
  LocalNested LocalPath LocalCore LocalPop LocalPush LocalLinked.
From Backend Require LinkedRows.
From Backend Require PrivateHeap.
Import ListNotations.
Section Image.
Context {count : nat} (files : Fin.t count -> file) (L : links) (extra : list ptr).
Definition guard (E : OpenIR.effect) : OpenIR.effect := fun ge s xs m o t =>
  PrivateHeap.registered extra m /\ E ge s xs m o t.

Lemma guard_path E ge m c d : valid (ge_module ge) = Some true -> ge_free ge = free_res ->
  canonical_environment ge -> protects files (guard E) -> ImageExtended.identities files m ->
  PrivateHeap.registered extra m -> open_reachable E ge c d -> state files ge m c ->
  open_reachable (guard E) ge c d.
Proof.
  intros V Free Env IH G R Run. induction Run as [c d Step|c|c u d A X B Y]; intro Start.
  - apply rt_step. destruct Step as [c d S|c site xs o t e Site Args Eff Bind].
    + now apply open_core.
    + eapply open_return; [exact Site|exact Args| |exact Bind]. split; [|exact Eff].
      destruct Start as (_ & _ & _ & _ & Book & _).
      exact (PrivateHeap.retained _ _ _ (LinkedRows.kept_ids _ _ _ Book) R).
  - apply rt_refl.
  - specialize (X Start). eapply rt_trans; [exact X|]. apply Y.
    exact (path files (core files) _ _ _ _ _ V Free Env IH G X Start).
Qed.

Lemma external : protects files (guard (E_roots extra)).
Proof.
  intros ge s xs m o t [R E] (Bytes & Empty & G & Src & _).
  pose proof (PrivateHeap.effect_arguments _ _ _ _ _ _ _ E) as Safe.
  destruct (LinkedRows.leaves _ _ _ _ _ _ Safe Bytes Empty) as [M B].
  destruct (PrivateHeap.preserve _ _ _ _ _ _ _ E R Src) as (_ & P & ys & Packet & After).
  split; [exact M|]. split; [exact B|]. split; [exact (retained files _ _ P G)|]. split.
  - assert (returned_words o = ys) as -> by (clear -Packet; destruct (site_result s),o; cbn in Packet |- *; intuition congruence). exact After.
  - split; [exact (helpers _ _ _ _ _ _ (PrivateHeap.sources _ _ _ _ R Src) Safe)|left; now exists ys].
Qed.

Theorem nested : targets files L -> forall n, protects files (guard (E_n_roots extra L n)).
Proof.
  intros T n. induction n; intros ge s xs m o t [R Eff] Pre.
  - exact (external _ _ _ _ _ _ (conj R (proj2 Eff)) Pre).
  - cbn [E_n_roots] in Eff. unfold extend_roots in Eff.
    destruct (L ge (site_name s)) as [[dst f]|] eqn:F; [|exact (external _ _ _ _ _ _ (conj R Eff) Pre)].
    destruct Eff as (Name & Found & ys & cv & fr & fuel & ir & raw & Conv & Frame & Neg & Run & Rest).
    eapply (body files L (core files) T _ IHn); [exact F|exact Name|exact Found| |exact Pre].
    exists ys,cv,fr,fuel,ir,raw. split; [exact Conv|]. split; [exact Frame|]. split; [exact Neg|]. split; [|exact Rest].
    destruct (T _ _ _ _ F) as ([j ->] & V & M & Free & Env).
    exact (guard_path _ _ _ _ _ V Free Env IHn (proj1 (proj2 (proj2 Pre))) R Run
      (push files ge s m xs j f ys cv fr fuel V M Pre Conv Frame)).
Qed.

Theorem linked : targets files L -> protects files (guard (E_link_roots extra L)).
Proof.
  intros T ge s xs m o t [R [n Eff]]. exact (nested T n _ _ _ _ _ _ (conj R Eff)).
Qed.

(** The same path supplies the arguments at the next call and the heap
    identities required to protect the suspended caller's local objects. *)
Theorem reached ge m c d : targets files L -> valid (ge_module ge) = Some true ->
  ge_free ge = free_res -> canonical_environment ge -> ImageExtended.identities files m ->
  PrivateHeap.registered extra m -> state files ge m c -> open_reachable (E_link_roots extra L) ge c d ->
  state files ge m d /\ PrivateHeap.registered extra (c_mem d).
Proof.
  intros T V F Env G R Start Run.
  pose proof (guard_path _ _ _ _ _ V F Env (linked T) G R Run Start) as Checked.
  pose proof (path files (core files) _ _ _ _ _ V F Env (linked T) G Checked Start) as End.
  split; [exact End|]. destruct End as (_ & _ & _ & _ & Book & _).
  exact (PrivateHeap.retained _ _ _ (LinkedRows.kept_ids _ _ _ Book) R).
Qed.
End Image.

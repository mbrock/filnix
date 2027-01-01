(** Running an old program needs no new service assumptions. An empty
    event trace gives exactly the old execution at the same depth. If
    services are disabled, every trace must be empty. *)
From Stdlib Require Import List Relations ZArith.
From Nanofil Require Import Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import OpenIR OpenLocated LinkedIR Located.
From Backend Require Import ServiceLink.
Import ListNotations.

Section Old.
Variable extra : list Values.ptr.
Variable svc : OpaqueService.service.
Variable L : links.
Definition same (R : named) (E : effect) := forall ge s xs m o t,
  R [] ge s xs m o t <-> E ge s xs m o t.

Lemma empty_edge R E : same R E -> forall ge c d,
  edge extra svc R ge [] c d <-> open_step E ge c d.
Proof.
  intros H ge c d. split.
  - intro Move. inversion Move; subst; [now apply open_core|].
    eapply open_return; [eassumption|eassumption|apply H; eassumption|eassumption].
  - intro Move. destruct Move; [now apply core|].
    eapply call; [eassumption|eassumption|apply H; eassumption|eassumption].
Qed.

Lemma empty_path R E : same R E -> forall ge c d,
  path extra svc R ge [] c d <-> open_reachable E ge c d.
Proof.
  intros H ge c d. split.
  - intro Run. remember (@nil (genv * Memory.mem * OpaqueService.event)) as log eqn:Eq in Run.
    induction Run as [log c d Move|c|left right c d z A P B Q].
    + subst log. apply rt_step. now apply (empty_edge _ _ H).
    + apply rt_refl.
    + apply app_eq_nil in Eq as [X Y]. eapply rt_trans; [now apply P|now apply Q].
  - intro Run. induction Run; [apply single; now apply (empty_edge _ _ H)|apply stay|].
    exact (join _ _ _ _ [] [] _ _ _ IHRun1 IHRun2).
Qed.

Theorem empty_depth n : same (depth extra svc L n) (E_n_roots extra L n).
Proof.
  induction n; intros ge s xs m o t.
  - cbn [depth E_n_roots]. unfold library. tauto.
  - cbn [depth E_n_roots]. unfold ServiceLink.extend,extend_roots.
    destruct (L ge (site_name s)) as [[dst f]|]; [|unfold library; tauto].
    split; intros (N & F & ys & words & fr & fuel & ir & raw & Conv & Frame & Neg & Run & Done);
      split; [exact N| |exact N|]; split; [exact F| |exact F|]; exists ys,words,fr,fuel,ir,raw;
      split; [exact Conv| |exact Conv|]; split; [exact Frame| |exact Frame|]; split; [exact Neg| |exact Neg|];
      split; [apply (empty_path _ _ IHn); exact Run|exact Done|apply (empty_path _ _ IHn); exact Run|exact Done].
Qed.

Theorem empty_link : same (linked extra svc L) (E_link_roots extra L).
Proof. intros ge s xs m o t. split; intros [n Run]; exists n; now apply (empty_depth n). Qed.

(** Each event has a caller at the registered address, a successful
    service reply and the original memory bound for that result. *)
Definition justified (stamp : genv * Memory.mem * OpaqueService.event) :=
  let '(ge,m,x) := stamp in exists c e, c_mem c = m /\ OpaqueService.returns extra svc ge c x e.
Definition sound (R : named) := forall log ge s xs m o t, R log ge s xs m o t -> Forall justified log.

Lemma events R : sound R -> forall ge log c d, path extra svc R ge log c d -> Forall justified log.
Proof.
  intros H ge log c d Run. induction Run as [log c d Move|c|]; [|constructor|now apply Forall_app].
  destruct Move as [c d Move|c s xs o t e log Site Args Named Bind|c x e Return].
  - constructor.
  - eapply H. exact Named.
  - constructor; [exists c,e; now split|constructor].
Qed.

Lemma sound_depth n : sound (depth extra svc L n).
Proof.
  induction n; intros log ge s xs m o t Run.
  - destruct Run as [_ [-> _]]. constructor.
  - cbn [depth] in Run. unfold ServiceLink.extend in Run.
    destruct (L ge (site_name s)) as [[dst f]|]; [|destruct Run as [-> _]; constructor].
    destruct Run as (_ & _ & ys & words & fr & fuel & ir & raw & _ & _ & _ & Steps & _).
    exact (events _ IHn _ _ _ _ Steps).
Qed.

Theorem sound_link : sound (linked extra svc L).
Proof. intros log ge s xs m o t [n R]. exact (sound_depth n _ _ _ _ _ _ _ R). Qed.
End Old.

Section Disabled.
Variable extra : list Values.ptr.
Variable L : links.
Let off := OpaqueService.disabled.
Lemma silent log : Forall (justified extra off) log -> log = [].
Proof.
  destruct log as [|[[ge m] x] tail]; [reflexivity|].
  intro H. destruct (Forall_inv H) as (c & e & _ & _ & _ & Bad & _). contradiction.
Qed.
Theorem old_depth n log ge s xs m o t : depth extra off L n log ge s xs m o t <->
  log = [] /\ E_n_roots extra L n ge s xs m o t.
Proof.
  split; [intro R|intros [-> R]; now apply empty_depth].
  pose proof (silent _ (sound_depth extra off L n _ _ _ _ _ _ _ R)) as Eq. subst log.
  split; [reflexivity|now apply (empty_depth extra off L n)].
Qed.
Theorem old_link log ge s xs m o t : linked extra off L log ge s xs m o t <->
  log = [] /\ E_link_roots extra L ge s xs m o t.
Proof.
  split; [intros [n R]; apply old_depth in R as [-> H]; split; [reflexivity|now exists n]|].
  intros [-> [n R]]. exists n. now apply old_depth.
Qed.
Theorem old_path log ge c d : path extra off (linked extra off L) ge log c d <->
  log = [] /\ open_reachable (E_link_roots extra L) ge c d.
Proof.
  pose proof (empty_path extra off _ _ (empty_link extra off L) ge c d) as Eq.
  split; [intro P|intros [-> P]; now apply Eq].
  pose proof (silent _ (events _ _ _ (sound_link extra off L) _ _ _ _ P)) as Empty.
  subst log. split; [reflexivity|now apply Eq].
Qed.
End Disabled.

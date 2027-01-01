(** An unnamed service can return inside a compiled function in another
    file. The caller sees a named return, but the callee's service events
    still belong to the execution. We keep them in order across files. *)
From Stdlib Require Import List Relations ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps ExternalCalls ExternalMachine.
From Backend Require Import OpenIR OpenLocated LinkedIR Located.
From Backend Require OpaqueService.
Import ListNotations.
Local Open Scope Z_scope.

Definition trace := list (genv * Memory.mem * OpaqueService.event).
Definition named := trace -> OpenIR.effect.
Definition forget (R : named) : OpenIR.effect := fun ge s xs m o t => exists log, R log ge s xs m o t.
Definition sub (R T : named) := forall log, includes (R log) (T log).

Section Lane.
Variable extra : list Values.ptr.
Variable svc : OpaqueService.service.

(** A core step emits nothing. A named return carries exactly the events
    from the linked body. Only a checked call at a registered lower can
    add a service event of its own. *)
Inductive edge (R : named) (ge : genv) : trace -> config -> config -> Prop :=
| core c d : step_rel ge c d -> edge R ge [] c d
| call c s xs o t e log : open_site ge c s ->
    map_option (arg_x ge (fr_env (c_frame c))) (site_args s) = Some xs ->
    R log ge s xs (c_mem c) o t -> returned_env (site_result s) o (fr_env (c_frame c)) = Some e ->
    edge R ge log c (resume_external c s e t)
| service c x e : OpaqueService.returns extra svc ge c x e ->
    edge R ge [(ge,c_mem c,x)] c (OpaqueService.resume_ir c x e).

Inductive path (R : named) (ge : genv) : trace -> config -> config -> Prop :=
| single log c d : edge R ge log c d -> path R ge log c d
| stay c : path R ge [] c c
| join left right c d z : path R ge left c d -> path R ge right d z -> path R ge (left ++ right) c z.

Definition crossing (R : named) log dst f s xs m o t := exists ys words fr fuel ir raw,
  indirect_call_conv f (site_result s) (site_args s) xs = Some (Converted ys words) /\
  packet_frame f (ys,xs) = Some fr /\ fuel < 0 /\
  path R dst log (mkConfig fr [] m fuel) ir /\ c_callers ir = [] /\ final dst ir raw /\
  invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some t /\
  delivery (site_result s) words raw = Some o.

Variable L : links.
Definition library : named := fun log ge s xs m o t => log = [] /\ E_roots extra ge s xs m o t.
Definition extend (R : named) : named := fun log ge s xs m o t =>
  match L ge (site_name s) with
  | None => library log ge s xs m o t
  | Some (dst,f) => fn_name f = site_name s /\ find_fn dst (site_name s) = Some (Defined f) /\
      crossing R log dst f s xs m o t
  end.

Fixpoint depth (n : nat) : named := match n with
  | O => fun log ge s xs m o t => L ge (site_name s) = None /\ library log ge s xs m o t
  | S k => extend (depth k)
  end.
Definition linked : named := fun log ge s xs m o t => exists n, depth n log ge s xs m o t.

Lemma lift R T : sub R T -> forall ge log c d, path R ge log c d -> path T ge log c d.
Proof.
  intros H ge log c d Run. induction Run as [log c d Step|c|]; [|apply stay|eapply join; eassumption].
  apply single. destruct Step; [now apply core|eapply call; [eassumption|eassumption|eapply H; eassumption|eassumption]|now apply service].
Qed.

Lemma monotone R T : sub R T -> sub (extend R) (extend T).
Proof.
  intros H log ge s xs m o t Run. unfold extend in *. destruct (L ge (site_name s)) as [[dst f]|]; [|exact Run].
  destruct Run as (Name & Found & ys & words & fr & fuel & ir & raw & Conv & Frame & Neg & Steps & Done).
  split; [exact Name|]. split; [exact Found|]. exists ys,words,fr,fuel,ir,raw.
  exact (conj Conv (conj Frame (conj Neg (conj (lift _ _ H _ _ _ _ Steps) Done)))).
Qed.

Lemma deeper n k : (n <= k)%nat -> sub (depth n) (depth k).
Proof.
  assert (Next : forall j, sub (depth j) (depth (S j))).
  { intro j. induction j; [|now apply monotone]. intros log ge s xs m o t [No Run].
    cbn [depth]. unfold extend. now rewrite No. }
  intro H. induction H; [intros log ge s xs m o t R; exact R|].
  intros log ge s xs mem0 o t R. apply Next. now apply IHle.
Qed.

(** A service is a leaf, even when it changes memory. The maximum of
    the depths of two consecutive paths suffices for their concatenation. *)
Theorem finite_depth ge log c d : path linked ge log c d <-> exists n, path (depth n) ge log c d.
Proof.
  split.
  - intro Run. induction Run as [log c d Step|c|left right c d z A [n P] B [k Q]].
    + destruct Step as [c d Step|c s xs o t e log Site Args [n R] Bind|c x e Reply].
      * exists O. now apply single,core.
      * exists n. apply single. eapply call; eassumption.
      * exists O. now apply single,service.
    + exists O. apply stay.
    + exists (Nat.max n k). eapply join.
      * exact (lift _ _ (deeper _ _ (Nat.le_max_l n k)) _ _ _ _ P).
      * exact (lift _ _ (deeper _ _ (Nat.le_max_r n k)) _ _ _ _ Q).
  - intros [n Run]. eapply lift; [|exact Run]. intros log' g s xs m o t H. now exists n.
Qed.

Theorem unfold_link : forall log ge s xs m o t, linked log ge s xs m o t <-> extend linked log ge s xs m o t.
Proof.
  intros log ge s xs m o t. split.
  - intros [[|n] Run].
    + destruct Run as [No R]. unfold extend. now rewrite No.
    + refine (monotone (depth n) linked _ log ge s xs m o t Run).
      intros l g q vs a b z H. now exists n.
  - unfold extend. destruct (L ge (site_name s)) as [[dst f]|] eqn:Link.
    + intros (Name & Found & ys & words & fr & fuel & ir & raw & Conv & Frame & Neg & Steps & Done).
      apply finite_depth in Steps as [n P]. exists (S n). cbn [depth]. unfold extend. rewrite Link.
      split; [exact Name|]. split; [exact Found|]. exists ys,words,fr,fuel,ir,raw. auto 6.
    + intro R. exists O. now split.
Qed.

Theorem compiled_return log ge s xs m o t dst f :
  L ge (site_name s) = Some (dst,f) -> fn_name f = site_name s ->
  find_fn dst (site_name s) = Some (Defined f) ->
  crossing linked log dst f s xs m o t -> linked log ge s xs m o t.
Proof. intros Link Name Found Run. apply unfold_link. unfold extend. rewrite Link. auto. Qed.

Lemma project R ge c d : (exists log, edge R ge log c d) <->
  exists ev, OpaqueService.step extra (forget R) svc ge ev c d.
Proof.
  split.
  - intros [log Step]. destruct Step as [c d Core|c s xs o t e seq Site Args Run Bind|c x e Reply].
    + exists None. now apply open_core.
    + exists None. eapply open_return; [eassumption|eassumption|exists seq; exact Run|eassumption].
    + exists (Some x),e. now split.
  - intros [[x|] Step].
    + destruct Step as (e & Reply & ->). eexists. now apply service.
    + change (open_step (forget R) ge c d) in Step.
      destruct Step as [c d Move|c s xs o t e Site Args [log R0] Bind].
      * exists []. now apply core.
      * exists log. eapply call; eassumption.
Qed.
End Lane.

(** The prologue moves addresses and numbers before it has finished
    installing all the pointer bounds. These moves must preserve both
    the [[root]] under consideration and every argument still to come. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64AuditDecode Amd64AllocatedHome Amd64File Amd64Xmm
  SelectInstall SelectImageBank SelectSlotInputs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma append rc f names im a b : compute rc f names im (a ++ b) =
  match compute rc f names im a with Some mid => compute rc f names mid b | None => None end.
Proof.
  revert im. induction a; intro im; [reflexivity|]. cbn [app compute].
  destruct (transfer _ _ _ _ _); [apply IHa|reflexivity].
Qed.

Lemma store rc f names im out src off :
  transfer rc f names im (ins "mov" "q" [reg src;mem (-off) "rbp"]) = Some out ->
  exists r, sized_register S64 (reg src) = Some r /\ out = put_slot im off (source_reg im r).
Proof.
  intro Run. lazy -[sized_register fits_signed Z.opp move] in Run.
  destruct (fits_signed _ _); [|discriminate]. destruct (sized_register _ _) as [r|] eqn:R; [|discriminate].
  cbn [move store_source] in Run. rewrite Z.opp_involutive in Run.
  destruct (_ && _); [|discriminate]. destruct (slot_test rc off); [|discriminate].
  exists r. split; [reflexivity|now injection Run].
Qed.

Definition watched mode xs r := public r \/ (mode = Some true /\ needs xs r).

Lemma tail_live mode w l xs im : live mode ((w,l)::xs) im -> live mode xs im.
Proof.
  intros H r [P|[E [n [K [[A I]|[A I]]]]]]; apply H; [now left| |].
  all: right; split; [exact E|exists n; cbn [In]; tauto].
Qed.

Section Move.
Context (rc : rctx) (f : func) (names : list string) (d : Z) (mode : option bool)
  (xs : list (Plan.word * location)).

Local Definition keeps l := forall im out, transfer rc f names im l = Some out ->
  slots out d = slots im d /\ forall r, watched mode xs r -> registers out r = registers im r.

Local Lemma change_reg im r x : ~ watched mode xs r -> forall q, watched mode xs q ->
  registers (put_reg im r x) q = registers im q.
Proof.
  intros N q Q. cbn [put_reg registers]. rewrite gpr_eqb_neq; [reflexivity|congruence].
Qed.

Local Lemma home h : ~ watched mode xs (home_register h).
Proof. intros [P|[_ [n [_ [[E _]|[E _]]]]]]; unfold public in *; destruct h; intuition discriminate. Qed.

Local Lemma copy (half : bool) src dst r : ~ watched mode xs r ->
  sized_register (if half then S32 else S64) (reg dst) = Some r ->
  keeps (ins "mov" (class_suffix half) [reg src;reg dst]).
Proof.
  intros N D im out Run. unfold reg in D. destruct half;
    lazy -[sized_register sized_source move] in Run; rewrite D in Run;
    destruct (sized_source _ _) as [[]|]; try discriminate;
    cbn [move] in Run; destruct (_ && _ && _); try discriminate;
    injection Run as <-; split; try reflexivity; now apply change_reg.
Qed.

Local Lemma load (half : bool) off dst r : ~ watched mode xs r ->
  sized_register (if half then S32 else S64) (reg dst) = Some r ->
  keeps (ins "mov" (class_suffix half) [mem off "rbp";reg dst]).
Proof.
  intros N D im out Run. unfold reg in D. destruct half;
    lazy -[sized_register fits_signed sized_source move] in Run; rewrite D in Run;
    destruct (fits_signed _ _); try discriminate; cbn [move] in Run;
    destruct (_ && _); try discriminate; destruct (read_source _ _ _ _); try discriminate;
    injection Run as <-; split; try reflexivity; now apply change_reg.
Qed.

Local Lemma xmm k x : ~ watched mode xs RAX -> Forall keeps (from_xmm k x "a").
Proof.
  intro N. constructor; [|constructor]. intros im out Run. cbn [transfer ins0] in Run.
  destruct (_ || _); [|discriminate]. destruct (extra_decode _) as [op|]; [|discriminate].
  destruct op; try discriminate. match type of Run with context [match ?i with FromXmm _ _ _ => _ | _ => _ end] => destruct i end; try discriminate.
  match type of Run with context [match ?r with RAX => _ | _ => _ end] => destruct r end; try discriminate.
  destruct (transfer_size _); [|discriminate]. injection Run as <-. split; [reflexivity|now apply change_reg].
Qed.

Context (n : name).
Hypothesis Apart : slot (rc_cx rc) (KTmp n) <> Some d.

Local Lemma spill s : Forall keeps (slot_store (rc_cx rc) s (KTmp n)).
Proof.
  unfold slot_store,with_slot. destruct (slot _ _) as [off|] eqn:S; [|constructor; [intros im out; discriminate|constructor]].
  constructor; [|constructor]. intros im out Run. destruct (store _ _ _ _ _ _ _ Run) as (r & _ & ->).
  split; [|reflexivity]. cbn [put_slot slots]. destruct (Z.eqb_spec d off); congruence.
Qed.

Local Lemma receive s : Forall keeps (rstore_key rc s (KTmp n)).
Proof.
  cbn [rstore_key]. destruct (nm_find _ _) as [h|]; [|apply spill]. constructor; [|constructor].
  eapply copy; [exact (home h)|]. destruct (temp_is_w _ _),h; reflexivity.
Qed.

Local Lemma ordinary k l : mode <> Some true -> Forall keeps (rincoming_word rc l (Wf k (SrcSlot (KTmp n)))).
Proof.
  intro H. assert (N : ~ watched mode xs RAX) by (unfold watched,public; intuition discriminate).
  destruct l; cbn [rincoming_word].
  - apply receive.
  - apply Forall_app. split; [now apply xmm|apply receive].
  - destruct (class_half k) as [half|]; [|constructor; [intros im out; discriminate|constructor]].
    destruct (nm_find _ _) as [h|]; constructor; try apply Forall_nil; try apply spill.
    + eapply load; [exact (home h)|]. destruct (half || _),h; reflexivity.
    + eapply load; [exact N|destruct half; reflexivity].
Qed.

Lemma payload k l im out : ~ In l (map snd xs) ->
  live mode xs (registers im) -> compute rc f names im (one rc mode (Wf k (SrcSlot (KTmp n))) l) = Some out ->
  live mode xs (registers out) /\ slots out d = slots im d.
Proof.
  intro Fresh. assert (All : Forall keeps (one rc mode (Wf k (SrcSlot (KTmp n))) l)).
  { unfold one. destruct (private_reg _ _) as [s|] eqn:R,mode as [[|]|] eqn:B;
      try apply Forall_nil; try (apply ordinary; congruence).
    destruct k; try apply receive.
    all: constructor; [|apply receive].
    all: destruct l as [| |i]; try discriminate; cbn [private_reg word_class class_half] in R;
      destruct (Z.eqb_spec i 0) as [->|N]; [|destruct (Z.eqb_spec i 1) as [->|M]; [|discriminate]];
      injection R as <-.
    all: eapply (copy true); [|reflexivity].
    all: intros [P|[_ [m [_ [[E I]|[E I]]]]]]; try (unfold public in P; intuition discriminate);
      try discriminate; apply Fresh; apply in_map_iff; eexists; split; [|exact I]; reflexivity. }
  revert im. induction All as [|a ls Step All IH]; intros im Live Run; [injection Run as <-; now split|].
  cbn [compute] in Run. destruct (transfer _ _ _ _ _) as [mid|] eqn:T; [|discriminate].
  destruct (Step _ _ T) as [Slot Reg]. rewrite <- Slot. apply (IH mid); [|exact Run].
  intros r H. rewrite Reg by exact H. now apply Live.
Qed.
End Move.

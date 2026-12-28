(** The checker can recover more permissions from the
    preceding lines than a compiler needs to explain a
    particular instruction. The compiler can omit those
    extra claims. We prove that any step it can justify
    with the remaining claims also passes the ordinary
    checker at its actual position. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

(** ## Additional claims

    The origin of each register and stack word stays
    the same when the checker learns a claim. A header
    read or payload access that had a witness in the
    shorter list still has that witness in the longer one. *)

Definition extends_claims (small large : knowledge) :=
  words small = words large /\ incl (claims small) (claims large).

Lemma learned_extends a code pc cx k : extends_claims k (learn a code pc cx k).
Proof.
  destruct (learning_preserves a code pc cx k) as [Words Claims].
  now split.
Qed.

Lemma extends_weaker small large :
  extends_claims small large -> weaker large small = true.
Proof.
  intros [Words Claims]. apply knowledge_order. split; [|exact Claims].
  rewrite Words. apply facts_weaken_spec, facts_weaken_refl.
Qed.

Local Lemma keep_witness {X} (p : X -> bool) xs ys :
  incl xs ys -> existsb p xs = true -> existsb p ys = true.
Proof.
  intros Sub. rewrite !existsb_exists. intros (x & Here & Yes).
  exists x. split; [now apply Sub|exact Yes].
Qed.

Lemma allow_more a small large zone at_ n need al stack :
  extends_claims small large ->
  allow_origin a small zone at_ n need al = Some stack ->
  allow_origin a large zone at_ n need al = Some stack.
Proof.
  intros [_ More]. destruct at_ as [r d], zone; cbn [allow_origin]; try trivial.
  - destruct need; cbn [allow_header]; [|discriminate].
    destruct (known_root (claims small) r) eqn:Known; [|discriminate].
    unfold known_root in *. rewrite (keep_witness _ _ _ More Known). trivial.
  - destruct (spans_allow _ _ _ _ (claims small)) eqn:Found; [|discriminate].
    rewrite (spans_allow_more _ _ _ _ _ _ More Found). trivial.
Qed.

Lemma permit_more a small large op stack :
  extends_claims small large -> permission a small op = Some stack ->
  permission a large op = Some stack.
Proof.
  intro More. unfold permission.
  assert (Conv : convention small op = convention large op).
  { unfold convention, at_input. now rewrite (proj1 More). }
  rewrite Conv. destruct (convention large op); [|discriminate].
  destruct (touches op); try trivial. unfold check_operand. rewrite (proj1 More).
  destruct (address_origin _ _); [now apply allow_more|discriminate].
Qed.

(** ## Local transfer

    This version of the transfer takes the claims it
    needs as input. It never searches the listing.
    A proof that the real transfer learns those claims
    lets us use the result to build a certificate. *)

Definition local_transfer a (_ : nat) k op :=
  if check_saves k op then
    option_map (fun stack => recover_frame op k (propagate op stack k)) (permission a k op)
  else None.

Lemma local_transfer_sound a code pc cx k hint op out :
  extends_claims hint (learn a code pc cx k) ->
  local_transfer a pc hint op = Some out ->
  exists post,
    abi_transfer a code cx pc k op = Some post /\ extends_claims out post.
Proof.
  intros More.
  pose proof (proj1 (learning_preserves a code pc cx k)) as Words.
  assert (Same : words hint = words k) by (rewrite (proj1 More); assumption).
  assert (Saves : check_saves k op = check_saves hint op).
  { unfold check_saves, saves_restored, at_input. now rewrite Same. }
  unfold local_transfer, abi_transfer, with_saves, audit_transfer, check_permission.
  rewrite Saves. destruct (check_saves hint op); [|discriminate].
  destruct (permission a hint op) as [stack|] eqn:Ok; [|discriminate].
  intro Step. injection Step as <-. rewrite (permit_more _ _ _ _ _ More Ok).
  eexists. split; [reflexivity|]. split.
  - destruct op; cbn [recover_frame propagate words]; try now rewrite (proj1 More).
    unfold saved_frame. now rewrite (proj1 More), Words.
  - destruct op; exact (proj2 More).
Qed.

(** ## Comparing the outgoing edges

    The local calculation and the audit decode the same
    line. They agree on the list of successors. Each
    successor can require any subset of the facts proved
    by the local calculation. *)

Definition explains a code cx pc pre l post targets :=
  exists actual,
    line_transfer (abi_transfer a code cx) pc pre l = Some (actual,targets) /\
    weaker actual post = true.

Lemma weaken_again a b c :
  weaker a b = true -> weaker b c = true -> weaker a c = true.
Proof.
  rewrite !knowledge_order. intros [[R S] Claims] [[R' S'] Claims'].
  split; [split|]; eauto using incl_tran.
Qed.

Lemma explain_less a code cx pc pre l full post targets :
  explains a code cx pc pre l full targets ->
  weaker full post = true -> explains a code cx pc pre l post targets.
Proof.
  intros (actual & Step & Strong) Drop. exists actual. split; [exact Step|].
  exact (weaken_again _ _ _ Strong Drop).
Qed.

Lemma explain_instruction a code cx pc pre hint l op post :
  audit_decode l = Some op ->
  extends_claims hint (learn a code pc cx pre) ->
  local_transfer a pc hint op = Some post ->
  explains a code cx pc pre l post (successors op).
Proof.
  intros Decode Grant Transfer.
  destruct (local_transfer_sound _ _ _ _ _ _ _ _ Grant Transfer) as (actual & Ok & More).
  exists actual. split; [|now apply extends_weaker].
  destruct (decoded_instruction _ _ Decode) as (name & suffix & args & ->).
  cbn [line_transfer]. now rewrite Decode, Ok.
Qed.

Lemma explain_local a code cx pc pre l post targets :
  line_transfer (local_transfer a) pc pre l = Some (post,targets) ->
  explains a code cx pc pre l post targets.
Proof.
  destruct l as [|s|name suffix args|]; try discriminate.
  - destruct s; try discriminate. intro Step. injection Step as <- <-.
    exists pre. split; [reflexivity|apply self_edge].
  - cbn [line_transfer].
    destruct (audit_decode _) as [op|] eqn:Decode; [|discriminate].
    destruct (local_transfer _ _ _ _) as [out|] eqn:Ok; [|discriminate].
    intro Step. injection Step as <- <-.
    eapply explain_instruction; [exact Decode|apply learned_extends|exact Ok].
Qed.

(** The caller can send arguments in registers or in the thread buffer.
    A matching tag identifies storage classes but does not distinguish
    integer widths. The buffer instead supplies the words that the
    callee reads as its fixed parameters. *)
From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Plan Abi OpenIR LinkedIR LinkedExact.
From Backend Require SelectIndirectWords SelectPacket SelectGenericWords SelectGenericSend PacketRoot SelectImport.
Import ListNotations.
Local Open Scope Z_scope.

(** The tag reserves the low base-133 digit for the result. Two result
    words fit in that digit, but a third can change the argument code. *)
Lemma bounded ks ds : (length ks <= 2)%nat -> all_some class_digit ks = Some ds -> bijective_value ds < 133.
Proof.
  destruct ks as [|k [|j [|i ks]]]; cbn [length all_some]; intros Len E; try lia.
  - injection E as <-. cbn. lia.
  - destruct (class_digit k) eqn:A; try discriminate. injection E as <-. pose proof (digit _ _ A). cbn [bijective_value]. lia.
  - destruct (class_digit k) eqn:A,(class_digit j) eqn:B; try discriminate. injection E as <-.
    pose proof (digit _ _ A). pose proof (digit _ _ B). cbn [bijective_value]. lia.
Qed.

(** The caller compares its signature with the tag on the public object.
    A function with only a generic entry cannot match. *)
Definition matched s f := match Abi.call_signature (site_result s) (site_args s), Abi.public_object f with
  | Some sig,Some (Plan.FastAndGeneric tag _ _ _) => Z.eqb sig tag
  | _,_ => false end.
Lemma variadic_unmatched s f : variadic_func f = true -> matched s f = false.
Proof.
  intro V. unfold matched, Abi.public_object. destruct (Abi.call_signature _ _); [|reflexivity].
  destruct (Abi.adapter_return _); [|reflexivity]. cbn. now rewrite V.
Qed.
Lemma tags s f : matched s f = true -> (length (result_words (site_result s)) <= 2)%nat ->
  (length (return_words (fn_ret f)) <= 2)%nat ->
  same_words (map fst (fn_params f)) (map SelectPacket.arg_class (site_args s)) = true /\
  same_words (result_words (site_result s)) (return_words (fn_ret f)) = true.
Proof.
  unfold matched,public_object. destruct (call_signature _ _) eqn:A; try discriminate.
  destruct (adapter_return _); try discriminate. cbn beta iota zeta. destruct (variadic_func f); try discriminate.
  destruct (signature _ _) eqn:B; try discriminate. cbn beta iota zeta.
  destruct (_ =? never_signature) eqn:N; try discriminate. intros Eq R T. apply Z.eqb_eq in Eq. subst.
  apply Z.eqb_neq in N. unfold call_signature in A.
  destruct (codes _ _ _ A) as (rs & ds & X & Y & E), (codes _ _ _ B) as (rs' & ds' & X' & Y' & E').
  replace (return_words (result_ret (site_result s))) with (result_words (site_result s)) in X by (destruct (site_result s); reflexivity).
  specialize (E N). specialize (E' N). pose proof (bounded _ _ R X). pose proof (bounded _ _ T X').
  pose proof (encoding _ _ X). pose proof (encoding _ _ X'). split; apply same.
  - eapply digits; [exact Y'|exact Y|lia].
  - eapply digits; [exact X|exact X'|lia].
Qed.
Lemma tag_hit s f xs ys : matched s f = true -> (length (result_words (site_result s)) <= 2)%nat ->
  (length (return_words (fn_ret f)) <= 2)%nat ->
  SelectGenericWords.convert (fn_params f) (site_args s) xs = Some ys ->
  indirect_call_conv f (site_result s) (site_args s) xs = Some (Converted ys None).
Proof.
  intros Hit R T C. destruct (tags _ _ Hit R T) as [A B]. apply converted; [|exact B|exact C].
  pose proof (Forall2_length (SelectIndirectWords.kinds _ _ A)) as Len. rewrite !length_map in Len. lia.
Qed.

(** The buffer carries a double as an integer with the same bits. The
    conversion reads the original argument classes at the call site. *)
Lemma wire c R v ps : forall i args xs,
  map (@fst class name) ps = firstn (length ps) (map SelectPacket.arg_class (SelectImport.buffer_args args)) ->
  SelectGenericSend.packet_at c R v i (SelectImport.buffer_args args) xs ->
  SelectGenericWords.convert ps args xs = Some (firstn (length ps) xs).
Proof.
  induction ps as [|[j n] ps IH]; [reflexivity|]. intros i [|[k src] args] [|x xs] Eq H; try discriminate.
  - destruct k; contradiction.
  - destruct k; injection Eq as Head Eq; cbn in Head; subst j; destruct H as ((d & a & Cell & Desc) & Tail);
      destruct x; try contradiction; specialize (IH _ _ _ Eq Tail); unfold SelectGenericWords.convert in *;
      cbn [length firstn map combine map2_option fst snd SelectPacket.arg_class generic_word]; now rewrite IH.
Qed.

(** A buffer call with an unchanged fixed prefix has the same executions
    as a call that binds the original words directly. *)
Theorem buffer_prefix E dst f s xs m o t c R v tag :
  PacketRoot.prefix_ok f (SelectImport.buffer_args (site_args s)) ->
  SelectGenericSend.packet_at c R v 0 (SelectImport.buffer_args (site_args s)) xs ->
  fn_ret f = result_ret (site_result s) -> call_signature (site_result s) (site_args s) = Some tag ->
  (crossing E dst f s xs m o t <-> LinkedIR.runs E dst f xs m (site_result s) o t).
Proof.
  intros [[Len _] [Prefix _]] Cells Sig Code. apply identity_prefix; [exact Sig|].
  unfold SelectImport.buffer_args in Len. rewrite length_map in Len.
  apply converted; [exact Len|exact (equal_result _ _ _ Sig Code)|]. exact (wire _ _ _ _ _ _ _ Prefix Cells).
Qed.

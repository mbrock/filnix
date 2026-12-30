(** A linked call can change an argument or narrow a result. When both
    files agree on the signature, the original words already have the
    required widths. We prove this for the result by following the
    callee's frame through nested calls. *)
From Stdlib Require Import List Relations ZArith Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Machine Steps ExternalMachine.
From Backend Require Import OpenIR Amd64Word LinkedIR Plan Abi.
From Backend Require SelectPacket SelectGenericWords.
Import ListNotations.
Local Open Scope Z_scope.

(** The oldest suspended frame names the function that must return.
    When the stack is empty, the current frame names that function. *)
Definition root c := fold_left (fun _ p => fr_fn (fst p)) (c_callers c) (fr_fn (c_frame c)).
Lemma root_path E ge c d : open_reachable E ge c d -> root d = root c.
Proof.
  induction 1; [|reflexivity|congruence]. destruct H as [c d S|]; [|reflexivity].
  destruct S as [c d H|c q k base H Fresh];
    destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - unfold step in H. rewrite At in H. destruct xs; [injection H as <-; reflexivity|]. destruct (negb _); discriminate.
  - destruct (step_enter _ _ _ _ _ At H) as (blk & e & _ & _ & ->). reflexivity.
  - unfold step in H. rewrite At in H. unfold jump_step,edge_step in H. cases H; unstuck H; try solve [injection H as <-; reflexivity].
    all: try injection H as H.
    all: unfold return_step in H; apply or_stuck_next in H;
      destruct (invalidate_locals _ _); [|discriminate]; destruct (c_callers c) as [|[caller pd] cs] eqn:S; [discriminate|];
      cases H; injection H as <-; unfold root; rewrite S; reflexivity.
  - destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & I & D & N).
    destruct (inst_next_next _ _ _ _ _ _ _ N) as [(e & ls & t & Eq & ->)|(g & args & pd & fr & Eq & Frame & ->)]; reflexivity.
  - destruct (step_snapshot_fresh _ _ _ _ _ _ At H base) as (A & B & _). unfold root. now rewrite A,B.
  - exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At H)).
  - unfold step in H. rewrite At in H. exact (False_rect _ (jump_step_not_fresh _ _ _ _ _ _ H)).
  - destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & I & D & N).
    destruct (inst_next_fresh _ _ _ _ _ _ _ _ N) as (cont & Out & State).
    rewrite State. destruct (cont base) as [[e ls] t]. reflexivity.
Qed.

(** An instruction can stop execution, but only a jump can return a value. *)
Lemma no_inst_ret ge fr m i x : inst_step ge fr m i <> Some (IStop (Ret x)).
Proof.
  intro H. destruct i.
  1: destruct (special_let o) eqn:Es;
       [destruct o; try discriminate Es | rewrite (inst_step_let _ _ _ _ _ _ _ Es) in H].
  all: unfold inst_step, external_call, indirect_free, free_return, bind_res, store_out in H; cases H; discriminate.
Qed.
Lemma no_doom_ret ge fr m i out od x : doomed_result ge fr m i out = Some od ->
  fst od = IStop (Ret x) -> out = IStop (Ret x).
Proof.
  intros H. destruct (ahead_inst i) eqn:Ea.
  - destruct i; try discriminate Ea. destruct k; try discriminate Ea.
    destruct o; try discriminate Ea. destruct args as [|v [|v' args]]; try discriminate Ea.
    unfold doomed_result in H. cases H; inversion H; subst; simpl; congruence.
  - rewrite (doomed_result_other _ _ _ _ _ Ea) in H. cases H; inversion H; subst; simpl; congruence.
Qed.
Lemma done_eq s x o : or_stuck s x = Done o -> x = Some (Done o).
Proof. destruct x; cbn; congruence. Qed.

(** The return jump reads an integer at its declared width. Reading the
    low half again in the caller cannot change a 32-bit result. *)
Lemma final_w ge c n : fn_ret (fr_fn (c_frame c)) = RClass W -> c_callers c = [] ->
  final ge c (Ret (WInt n)) -> wrap S32 n = n.
Proof.
  intros R C H. unfold final,step in H. destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j].
  - destruct xs; [discriminate|]. destruct (negb _); discriminate.
  - cases H; apply done_eq in H; cases H.
  - unfold jump_step,edge_step in H. rewrite R in H. cases H; try (apply done_eq in H; cases H).
    all: try injection H as H.
    all: unfold return_step in H; rewrite C in H; apply done_eq in H; cases H; injection H as H; subst.
    match goal with V : value_x _ _ W _ = Some _ |- _ =>
      unfold value_x in V; cases V; cbn [modulus word_at_class] in V; cases V; injection V as <- end.
    all: try match goal with M : modulus W = Some _ |- _ => injection M as <- end.
    all: unfold wrap; apply Z.mod_mod; vm_compute; discriminate.
  - cases H; apply done_eq in H; cases H; injection H as H; unfold inst_next in H; cases H.
    all: injection H as H; subst; exfalso; eapply no_inst_ret; match goal with
      D : doomed_result _ _ _ _ _ = Some _, I : inst_step _ _ _ _ = Some _ |- _ =>
        rewrite (no_doom_ret _ _ _ _ _ _ _ D ltac:(eassumption)) in I; exact I end.
Qed.

Lemma same_delivery E dst f xs m r fr fuel ir raw : fn_ret f = Abi.result_ret r ->
  call_frame f xs = Some fr -> open_reachable E dst (mkConfig fr [] m fuel) ir ->
  c_callers ir = [] -> final dst ir raw -> delivery r None raw = LinkedIR.deliver r raw.
Proof.
  intros Sig Frame Path End Last. pose proof (root_path _ _ _ _ Path) as Root.
  unfold root in Root. rewrite End in Root. cbn in Root.
  assert (F : fr_fn fr = f) by (unfold call_frame in Frame; cases Frame; injection Frame as <-; reflexivity).
  destruct r as [|d k|],raw; try reflexivity; destruct k; try reflexivity; destruct x; try reflexivity.
  cbn [delivery observed LinkedIR.deliver]. now rewrite (final_w dst ir n ltac:(now rewrite Root,F) End Last).
Qed.

(** The callee binds only the fixed prefix. Its [[snapshot]] still holds
    the whole packet, so extra arguments do not change the entry frame. *)
Lemma identity_prefix E dst f s xs m o t : fn_ret f = Abi.result_ret (site_result s) ->
  indirect_call_conv f (site_result s) (site_args s) xs = Some (Converted (firstn (length (fn_params f)) xs) None) ->
  (crossing E dst f s xs m o t <-> LinkedIR.runs E dst f xs m (site_result s) o t).
Proof.
  intros Sig Conv. assert (FrameEq : packet_frame f (firstn (length (fn_params f)) xs,xs) = call_frame f xs).
  { unfold call_frame,packet_frame. rewrite length_firstn. destruct (length xs <? length (fn_params f))%nat eqn:H.
    - apply Nat.ltb_lt in H. rewrite Nat.min_r by lia. apply Nat.ltb_lt in H. now rewrite H.
    - apply Nat.ltb_ge in H. rewrite Nat.min_l by lia. now rewrite Nat.ltb_irrefl,firstn_firstn,Nat.min_id. }
  split.
  - intros (ys & w & fr & fuel & ir & raw & A & B & N & P & C & F & K & D).
    rewrite Conv in A. injection A as <- <-. rewrite FrameEq in B.
    rewrite (same_delivery _ _ _ _ _ _ _ _ _ _ Sig B P C F) in D. exists fr,fuel,ir,raw. auto 8.
  - intros (fr & fuel & ir & raw & B & N & P & C & F & K & D).
    rewrite <- (same_delivery _ _ _ _ _ _ _ _ _ _ Sig B P C F) in D.
    exists (firstn (length (fn_params f)) xs),None,fr,fuel,ir,raw. rewrite FrameEq. auto 9.
Qed.

(** ## Signature digits *)

(** The ABI assigns the same digit to both integer widths. We recover
    the storage class of each word before using the exact parameter
    classes to show that the conversion leaves the packet alone. *)

(** Two classes agree when the ABI stores them in the same kind of word. *)
Definition agrees a b := match a,b with
  | W,W | W,L | L,W | L,L | P,P | Single,Single | Double,Double => true
  | _,_ => false end.
Lemma digit k d : class_digit k = Some d -> 0 <= d <= 7.
Proof. destruct k; try discriminate; intros [= <-]; lia. Qed.
Lemma encoding ks ds : all_some class_digit ks = Some ds -> 0 <= bijective_value ds.
Proof.
  revert ds. induction ks as [|k ks IH]; intros ds Eq; [injection Eq as <-; reflexivity|].
  cbn [all_some] in Eq. destruct (class_digit k) eqn:C, (all_some class_digit ks) eqn:T; try discriminate.
  injection Eq as <-. cbn [bijective_value]. pose proof (digit _ _ C). specialize (IH _ eq_refl). lia.
Qed.
Lemma digits ks ds ts es : all_some class_digit ks = Some ds -> all_some class_digit ts = Some es ->
  bijective_value ds = bijective_value es -> Forall2 (fun a b => agrees a b = true) ks ts.
Proof.
  revert ds ts es. induction ks as [|k ks IH]; intros ds [|j ts] es A B Eq; [constructor|..]; cbn [all_some] in A,B.
  - injection A as <-. destruct (class_digit j) eqn:C,(all_some class_digit ts) eqn:T; try discriminate.
    injection B as <-. cbn [bijective_value] in Eq. pose proof (digit _ _ C). pose proof (encoding _ _ T). lia.
  - injection B as <-. destruct (class_digit k) eqn:C,(all_some class_digit ks) eqn:T; try discriminate.
    injection A as <-. cbn [bijective_value] in Eq. pose proof (digit _ _ C). pose proof (encoding _ _ T). lia.
  - destruct (class_digit k) as [x|] eqn:C,(all_some class_digit ks) eqn:T; try discriminate.
    destruct (class_digit j) as [y|] eqn:D,(all_some class_digit ts) eqn:U; try discriminate.
    injection A as <-. injection B as <-. cbn [bijective_value] in Eq.
    pose proof (digit _ _ C). pose proof (digit _ _ D). assert (x=y) by lia. subst y. constructor.
    + destruct k,j; cbn [class_digit] in C,D; congruence || reflexivity.
    + eapply IH; [reflexivity|exact U|lia].
Qed.

Lemma same ks ts : Forall2 (fun a b => agrees a b = true) ks ts -> same_words ks ts = true.
Proof.
  induction 1; [reflexivity|]. unfold same_words in *. cbn [map_option].
  destruct (map_option Semantics.word_class l), (map_option Semantics.word_class l'); try discriminate.
  destruct x,y; try discriminate; exact IHForall2.
Qed.
Lemma codes r ks t : signature r ks = Some t ->
  exists rs ds, all_some class_digit (return_words r) = Some rs /\ all_some class_digit ks = Some ds /\
    (t <> never_signature -> t = 1 + bijective_value rs + 133 * bijective_value ds).
Proof.
  unfold signature,word_codes. destruct (ret_kinds r) as [ret|] eqn:R; try discriminate.
  assert (Same : ret = return_words r) by (destruct r as [k| | |]; try destruct k; cbn in R; discriminate || now injection R).
  subst ret. destruct (all_some class_digit (return_words r)) as [rs|] eqn:A; try discriminate.
  destruct (all_some class_digit ks) as [ds|] eqn:B; try discriminate. cbn beta iota zeta.
  destruct (Zlength ks <=? 16); intros [= <-]; exists rs,ds.
  all: split; [reflexivity|]; split; [reflexivity|]; intro N; reflexivity || contradiction.
Qed.
Lemma converted f r args xs ys : (length (fn_params f) <= length args)%nat ->
  same_words (result_words r) (return_words (fn_ret f)) = true ->
  SelectGenericWords.convert (fn_params f) args xs = Some ys ->
  indirect_call_conv f r args xs = Some (Converted ys None).
Proof.
  intros Len R C. unfold indirect_call_conv. rewrite length_map, (proj2 (Nat.ltb_ge _ _) Len).
  unfold SelectGenericWords.convert,SelectPacket.arg_class in C. rewrite C. cbn beta iota zeta.
  destruct (fn_ret f); try rewrite R; reflexivity.
Qed.
Lemma exact_words ps args xs ds :
  map (@fst class name) ps = map SelectPacket.arg_class args ->
  all_some class_digit (map SelectPacket.arg_class args) = Some ds ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) ps xs ->
  SelectGenericWords.convert ps args xs = Some xs.
Proof.
  intros Eq Code Typed. revert args ds Eq Code. induction Typed as [|[k n] x ps xs T Rest IH]; [reflexivity|].
  intros [|[j v] args] ds Eq Code; [discriminate|]. injection Eq as <- Eq.
  cbn [map SelectPacket.arg_class all_some] in Code. destruct (class_digit _) eqn:D; try discriminate.
  destruct (all_some _ _) eqn:A; try discriminate.
  specialize (IH _ _ Eq A). unfold SelectGenericWords.convert in *.
  cbn [length firstn map combine map2_option fst snd SelectPacket.arg_class]. rewrite IH.
  cbn [fst] in T,D. destruct k; try discriminate; reflexivity || (cbn [generic_word]; now rewrite T).
Qed.
Lemma equal_result f s tag : fn_ret f = result_ret (site_result s) ->
  call_signature (site_result s) (site_args s) = Some tag ->
  same_words (result_words (site_result s)) (return_words (fn_ret f)) = true.
Proof.
  intros Sig Code. unfold call_signature in Code. destruct (codes _ _ _ Code) as (rs & ds & R & _).
  rewrite Sig. replace (result_words (site_result s)) with (return_words (result_ret (site_result s))) by (destruct (site_result s); reflexivity).
  apply same. eapply digits; [exact R|exact R|reflexivity].
Qed.
Lemma exact_conv f s xs tag : fn_ret f = result_ret (site_result s) ->
  map fst (fn_params f) = map SelectPacket.arg_class (site_args s) ->
  call_signature (site_result s) (site_args s) = Some tag ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params f) xs ->
  indirect_call_conv f (site_result s) (site_args s) xs = Some (Converted xs None).
Proof.
  intros Sig Args Code Typed. apply converted.
  - apply (f_equal (@length class)) in Args. rewrite !length_map in Args. lia.
  - exact (equal_result _ _ _ Sig Code).
  - unfold call_signature in Code. destruct (codes _ _ _ Code) as (rs & ds & _ & A & _).
    exact (exact_words _ _ _ _ Args A Typed).
Qed.

(** An exact call has the same executions with or without conversion.
    The signature rules out unsupported classes, and the entry proof
    supplies the width of every argument. *)
Theorem exact_abi E dst f s xs m o t tag : fn_ret f = result_ret (site_result s) ->
  map fst (fn_params f) = map SelectPacket.arg_class (site_args s) ->
  call_signature (site_result s) (site_args s) = Some tag ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params f) xs ->
  (crossing E dst f s xs m o t <-> LinkedIR.runs E dst f xs m (site_result s) o t).
Proof.
  intros Sig Args Code Typed. apply identity_prefix; [exact Sig|]. rewrite (Forall2_length Typed),firstn_all.
  exact (exact_conv _ _ _ _ Sig Args Code Typed).
Qed.

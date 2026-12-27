(** The IR binds a checked pointer before it loads or stores an
    integer. After [[fusion]] the machine keeps that pointer in
    registers, so the frame need only represent the live integers.
    We compare the two IR steps with the emitted code, including
    the [[trap]] that skips the access when a check fails. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Ops Validate.
From Backend Require Fuse.
From Backend Require Import Text Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Flight Amd64Access Amd64Flow
  Amd64RawLoad Amd64RawStore Amd64Fused Amd64IR Amd64Pair.
From Backend Require Export Amd64Covering.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The checked binding

    The [[check]] adds a pointer to the IR environment. The
    [[raw-access|raw access]] finds its address there. Every
    integer in the new environment keeps its old slot value. *)

Lemma represents_checked cx live e s q a c :
  represents cx live e s ->
  represents cx live (put q (WPtr (mkPtr a c)) e) s.
Proof.
  intros Rep n v off L V D. rewrite lookup_put_name in V.
  destruct (name_eqb n q); [discriminate|]. now apply (Rep n).
Qed.

Lemma load_integer_step ge cfg b rest j e m q a c d t k val :
  raw_address a 0 = a ->
  Ops.int_load_res t k m a c = Some (RVal (WInt val)) ->
  let e' := put q (WPtr (mkPtr a c)) e in
  step ge (at_code cfg b (Let d k (RawLoad t 0) [Tmp q] :: rest) j e' m) =
    Next (at_code cfg b rest j (put d (WInt val) e') m).
Proof.
  intros W Load e'. unfold e'.
  cbn [step at_code c_frame c_mem fr_at fr_doomed inst_step fr_env fr_locals
       op_arg_classes map2_option value_x].
  rewrite lookup_put_name, term_eqb_refl.
  cbn [word_at_class Ops.op_res Ops.op_res_int ptr_addr ptr_cap].
  rewrite W, Load. destruct k; reflexivity.
Qed.

Lemma store_integer_step ge cfg b rest j e m q a c w k v val m' :
  raw_address a 0 = a ->
  Semantics.width_value_class w = Some k ->
  Ops.store_res w m a c (WInt val) = Some (ok,m') ->
  let e' := put q (WPtr (mkPtr a c)) e in
  value_x ge e' k v = Some (WInt val) ->
  step ge (at_code cfg b (RawStore w 0 v (Tmp q) :: rest) j e' m) =
    Next (at_code cfg b rest j e' m').
Proof.
  intros W K Store e' V.
  cbn [step at_code c_frame c_mem fr_at fr_doomed inst_step fr_env fr_locals].
  rewrite K, V. unfold e'. cbn [value_x]. rewrite lookup_put_name, term_eqb_refl.
  cbn [word_at_class ptr_addr ptr_cap]. now rewrite W, Store.
Qed.

(** At the same address, a shorter access fits inside the checked
    span without any extra assumptions about address arithmetic. *)
Lemma integer_access_ok m a c n rights al size need :
  size <= n -> Validate.rights_allow rights need = true ->
  access_res m a c n rights al = Some ok ->
  access_res m a c size need 1 = Some ok.
Proof.
  intros Size Allow. apply (access_in_span _ _ _ _ _ _ _ _ _ Size Allow).
  - reflexivity.
  - apply Z.mod_1_r.
Qed.

(** ## Loading and storing integers

    A load writes a full word to its destination slot, even when
    it reads a single byte. A store can instead truncate a live
    integer or a constant to the width of the memory operand. *)

(** The [[class]] and signedness determine how the load extends
    the operand. The frame keeps every live integer whose slot the
    destination does not reuse. *)
Theorem integer_load_pair ge cfg b rest j e m p q earlier side d rt hs cx i s
    a base c live off t k z n rights al :
  let size := Z.of_nat (size_bytes z) in
  integer_load t k = Some z ->
  supported_check n al -> size <= n -> Validate.rights_allow rights Read = true ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a n base c side ->
  (access_res m a c n rights al = Some ok ->
    represents cx live e s /\ slot cx (KTmp d) = Some off) ->
  let e' := put q (WPtr (mkPtr a c)) e in
  let val := loaded_integer t k (load_bytes m a size) in
  pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (Let d k (RawLoad t 0) [Tmp q]) rt hs cx i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al)
    (put d (WInt val) e') m
    (fun u trace => trace = [] /\ scratch_only s u /\ regs u RAX = val /\
       bytes u = write_at S64 (bytes s) (slot_address off s) val /\
       represents cx (live_after cx live d) (put d (WInt val) e') u).
Proof.
  intros size Width N Size Allow Env L E F Ptr Obj Valid e' val.
  refine (covering_pair ge cfg b rest j e m p q earlier side _
            (ALoad d k t 0 (AtValue (Tmp p))) rt hs cx i s a base c z n rights al
            _ _ _ N Size Env L E F Ptr Obj _ eq_refl eq_refl _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. destruct k; reflexivity.
  - intro Access. destruct (Valid Access) as [Rep D].
    pose proof (integer_access_ok _ _ _ _ _ _ _ _ Size Allow Access) as Pass.
    split.
    + apply load_integer_step; [exact (slot_address_exact _ _ _ _ _ Ptr)|].
      exact (integer_load_ok _ _ _ _ _ _ Width Pass).
    + intros u S B A _ [Acc [_ Data]].
      destruct (prefix_frame cx live e s u L F Rep S B) as [Placed Frame].
      rewrite <- A in Acc.
      destruct (raw_load_correct cx live e' d off t k z u
                  (advance hs (prefix_lines_aligned cx p side n rights al)) Width L E D
                  Placed (represents_checked _ _ _ _ q a c Frame) Acc)
        as [v [Run [New [Bytes [Map [Reg Other]]]]]].
      rewrite A, Data in New, Bytes, Reg. rewrite B in Bytes.
      unfold slot_address in Bytes. rewrite (proj2 S RBP) in Bytes by discriminate.
      exists v, []. split; [now apply checked_flow|]. split; [reflexivity|]. split.
      * eapply scratch_after; [exact S|exact Map|]. intros. now apply Other.
      * exact (conj Reg (conj Bytes New)).
Qed.

(** The store reads its source after the IR binds q. The representation
    of live integers suffices to find that source even when the frame
    has no slot for q. Every byte that agreed with the IR before the
    write still agrees with it afterwards. *)
Theorem integer_store_pair ge cfg b rest j e m p q earlier side v rt hs cx i s
    a base c live w k z val n rights al :
  let size := Z.of_nat (size_bytes z) in
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  supported_check n al -> size <= n -> Validate.rights_allow rights Write = true ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a n base c side ->
  let e' := put q (WPtr (mkPtr a c)) e in
  (access_res m a c n rights al = Some ok ->
    represents cx live e s /\ operand_placed cx v /\ operand_live live v /\
    value_x ge e' k v = Some (WInt val)) ->
  let m' := store_bytes m a size val in
  pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (RawStore w 0 v (Tmp q)) rt hs cx i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al) e' m'
    (fun u trace => trace = [] /\ scratch_only s u /\ represents cx live e' u /\
       (forall x, bytes u x = write_at z (bytes s) a val x) /\
       (forall x, bytes s x = m_bytes m x -> bytes u x = m_bytes m' x)).
Proof.
  intros size Width K N Size Allow Env L E F Ptr Obj e' Valid m'.
  refine (covering_pair ge cfg b rest j e m p q earlier side _
            (AStore w 0 v (AtValue (Tmp p))) rt hs cx i s a base c z n rights al
            _ _ _ N Size Env L E F Ptr Obj _ eq_refl eq_refl _).
  - cbn [Fuse.proven_access]. unfold name_eqb. now rewrite term_eqb_refl.
  - intro Access. destruct (Valid Access) as [Rep [Slot [Live V]]].
    pose proof (integer_access_ok _ _ _ _ _ _ _ _ Size Allow Access) as Pass.
    split.
    + exact (store_integer_step ge cfg b rest j e m q a c w k v val m'
               (slot_address_exact _ _ _ _ _ Ptr) K
               (integer_store_result _ _ _ _ _ val _ Width Pass) V).
    + intros u S B A _ [Acc [Apart _]].
      destruct (prefix_frame cx live e s u L F Rep S B) as [Placed Frame].
      rewrite <- A in Acc, Apart. rewrite (integer_store_bytes _ _ Width) in Apart.
      destruct (raw_store_correct cx ge live e' w z k v val u
                  (advance hs (prefix_lines_aligned cx p side n rights al)) Width K L E
                  Slot Live V Placed (represents_checked _ _ _ _ q a c Frame) Acc Apart)
        as [t [Run [Bytes [Map [Other New]]]]].
      rewrite A, B in Bytes.
      exists t, []. split; [now apply checked_flow|]. split; [reflexivity|]. split.
      * eapply scratch_after; [exact S|exact Map|]. intros. now apply Other.
      * split; [exact New|]. split; [exact Bytes|]. now apply store_agreement.
Qed.

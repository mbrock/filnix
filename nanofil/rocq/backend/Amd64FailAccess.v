(** A failed heap [[check]] must skip the access and reach the
    runtime's error reporter. Pointer instructions can contain
    branches and labels of their own. We prove that none of those
    labels intercepts the jump, even when the code would otherwise
    call a helper to load or store a pointer.

    We start at the fused instruction in the stack backend. We
    assume that no later instruction or block defines the failure
    label before the shared failure blocks. The proof covers both
    full checks and [[half_check|half checks]]. *)

From Stdlib Require Import Ascii String ZArith List Bool.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Text Asm Plan Layout EmitOps EmitInst Emit
  Amd64Word Amd64Memory Amd64Machine Amd64Frame Amd64Checks Amd64Flight
  Amd64Access Amd64Flow Amd64PointerCheck Amd64Failure.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Skipping the access

    A failure label ends in the alignment of the access, a decimal
    digit. A local label in the pointer protocol ends in a letter.
    The rest of the access instructions have no labels. *)

Local Lemma avoids_both dst xs ys :
  avoids dst (xs ++ ys) = avoids dst xs && avoids dst ys.
Proof. unfold avoids. apply forallb_app. Qed.

Local Lemma avoids_save dst cx r k :
  avoids dst (slot_store cx r k) = true.
Proof.
  unfold slot_store, with_slot. destruct (slot cx k); reflexivity.
Qed.

Local Lemma avoids_value dst cx v k r :
  avoids dst (load cx v k r) = true.
Proof.
  unfold load, with_slot. destruct v as [x|n|g], (class_half k) as [[]|];
    try reflexivity; destruct (slot cx (KTmp x)); reflexivity.
Qed.

Local Lemma avoids_lower dst cx v r :
  avoids dst (lower_load cx v r) = true.
Proof. destruct v; [apply avoids_slot_load|reflexivity|reflexivity]. Qed.

Local Lemma avoids_operands dst cx v :
  avoids dst (flight_load cx v) = true.
Proof. unfold flight_load. now rewrite avoids_both, avoids_value, avoids_lower. Qed.

Local Lemma avoids_result dst cx d :
  avoids dst (flight_store cx d) = true.
Proof. unfold flight_store. now rewrite avoids_both, !avoids_save. Qed.

(** The local tags end in the letters e, r and x. *)
Local Lemma distinct_tag cx b i n w al tag c :
  supported_check n al -> last_char tag = Some c ->
  c = "e"%char \/ c = "r"%char \/ c = "x"%char ->
  String.eqb (local_label cx b i tag) (check_fail_label cx (mkKind n w al)) = false.
Proof.
  intros [_ Align] Tag Letter. apply String.eqb_neq. intro H.
  assert (End : last_char (local_label cx b i tag) = Some c).
  { unfold local_label. repeat apply last_char_append. exact Tag. }
  rewrite H in End.
  assert (Digit : last_char (check_fail_label cx (mkKind n w al)) =
                    Some (if al =? 1 then "1"%char else if al =? 2 then "2"%char
                          else if al =? 4 then "4"%char else "8"%char)).
  { unfold check_fail_label, kind_text. repeat apply last_char_append.
    destruct Align as [-> | [-> | [-> | ->]]]; reflexivity. }
  rewrite Digit in End. destruct Align as [-> | [-> | [-> | ->]]];
    destruct Letter as [-> | [-> | ->]]; discriminate.
Qed.

(** The load skips the branch that would supply a null lower and
    the label that follows the lookup in a box. *)
Local Lemma avoids_load_effect cx b i n w al e :
  supported_check n al ->
  let dst := check_fail_label cx (mkKind n w al) in
  avoids dst (pointer_load_effect cx b i e) = true.
Proof.
  intros N dst. destruct e; try reflexivity.
  pose proof (distinct_tag cx b i n w al "nolower" "r" N eq_refl (or_intror (or_introl eq_refl))) as R.
  pose proof (distinct_tag cx b i n w al "have" "e" N eq_refl (or_introl eq_refl)) as E.
  unfold dst. cbn [pointer_load_effect avoids label forallb ins ins0]. now rewrite R, E.
Qed.

(** A store skips the joins after auxiliary allocation and after the
    write barrier. In particular neither helper can run on a trap. *)
Local Lemma avoids_store_effect cx b i n w al v p e :
  supported_check n al ->
  let dst := check_fail_label cx (mkKind n w al) in
  avoids dst (pointer_store_effect cx b i v p e) = true.
Proof.
  intros N dst. destruct e; cbn [pointer_store_effect]; try reflexivity;
    rewrite !avoids_both, ?avoids_slot_load, ?avoids_save, ?avoids_lower,
            ?avoids_value, ?avoids_operands; try reflexivity.
  - pose proof (distinct_tag cx b i n w al "haveaux" "x" N eq_refl
                  (or_intror (or_intror eq_refl))) as X.
    unfold dst. cbn [avoids label forallb ins ins0]. now rewrite X.
  - pose proof (distinct_tag cx b i n w al "nobarrier" "r" N eq_refl
                  (or_intror (or_introl eq_refl))) as R.
    unfold dst. cbn [avoids label forallb ins ins0]. now rewrite R.
Qed.

(** Scalar loads and stores introduce no local labels. This also
    holds when the operand comes from a temporary in the frame. *)
Local Lemma avoids_load dst cx t k d :
  avoids dst (raw_load cx t k d) = true.
Proof.
  destruct t; cbn [raw_load].
  all: try (rewrite avoids_both, avoids_save; unfold load_insn;
            destruct (load_op _ _) as [[[op suf] r]|]; reflexivity).
  unfold x87_pop, with_slot. destruct (slot cx (KTmp d)); reflexivity.
Qed.

Local Lemma avoids_store dst cx w v :
  avoids dst (raw_store cx w v) = true.
Proof.
  destruct w; cbn [raw_store width_value_class]; try reflexivity;
    rewrite avoids_both; try (rewrite avoids_value; reflexivity).
  destruct v as [x| |]; try reflexivity.
  unfold x87_push, with_slot. destruct (slot cx (KTmp x)); reflexivity.
Qed.

(** A compare-and-exchange can contain a call or a sign extension.
    Neither alternative introduces a label. *)
Local Lemma avoids_cas dst cx t k d e n :
  avoids dst (raw_cas cx t k d e n) = true.
Proof.
  destruct t as [| |nt]; cbn [raw_cas cas_operand].
  - rewrite !avoids_both, !avoids_value, avoids_save. reflexivity.
  - destruct k; try reflexivity.
    rewrite !avoids_both, !avoids_value, !avoids_lower, avoids_slot_load, avoids_result.
    reflexivity.
  - destruct nt; cbn [cas_operand]; rewrite !avoids_both, !avoids_value, avoids_save;
      destruct k; reflexivity.
Qed.

(** A branch out of the check skips the entire access, including
    any instructions that would otherwise read unmapped memory. *)
Lemma avoids_raw_access cx b i n w al ac :
  supported_check n al ->
  avoids (check_fail_label cx (mkKind n w al)) (raw_access cx b i ac) = true.
Proof.
  intro N. destruct ac as [d k t off p|z off v p|d off es p|off v [p|x delta] es|
                           p|d k t off p e n']; cbn [raw_access]; try reflexivity.
  - apply avoids_load.
  - apply avoids_store.
  - rewrite avoids_both, avoids_result, andb_true_r.
    induction es as [|e es IH]; [reflexivity|]. cbn [flat_map].
    now rewrite avoids_both, (avoids_load_effect cx b i n w al e N), IH.
  - induction es as [|e es IH]; [reflexivity|]. cbn [flat_map].
    now rewrite avoids_both, (avoids_store_effect cx b i n w al v p e N), IH.
  - apply avoids_cas.
Qed.

(** ## From a failed IR access to the call

    The [[validator]] can replace a full check with a check of one
    bound. Either kind of check leaves the pointer in the same pair
    of registers on a trap. The failure block copies those registers
    before it loads the address of the [[origin]]. *)

Local Lemma avoids_prefix dst cx p side n rights al :
  supported_check n al ->
  avoids dst (prefix_lines_aligned cx p side n rights al) = true.
Proof.
  intros [_ Align]. unfold prefix_lines_aligned.
  rewrite avoids_both, avoids_operands.
  destruct Align as [-> | [-> | [-> | ->]]], side as [[]|], rights; reflexivity.
Qed.

(** The instruction reloads the pointer and checks it before any
    part of the access. *)
Local Lemma access_lines cx b i p side n rights al ac :
  access_place ac = AtValue (Tmp p) ->
  inst_lines cx b i (PInst (FFused (aligned_check side n rights al) ac)) =
  prefix_lines_aligned cx p side n rights al ++ raw_access cx b (decimal i) ac.
Proof.
  intro Place. unfold prefix_lines_aligned. rewrite <- app_assoc.
  destruct side; cbn [aligned_check inst_lines]; now rewrite Place.
Qed.

(** The intervening lines can contain other branches and calls.
    They need only avoid the check's failure label. The reporter
    receives the original pointer before any runtime call or write. *)
Theorem rejected_heap_access rt hs cx b i s m p a base c side z rights al why
    ac ks gap tail origin :
  let n := Z.of_nat (size_bytes z) in
  let k := mkKind n (rights_write rights) al in
  let pi := PInst (FFused (aligned_check side n rights al) ac) in
  supported_check n al -> access_place ac = AtValue (Tmp p) ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a n base c side ->
  access_res m a c n rights al = Some (RTrap why) ->
  In k ks -> avoids (check_fail_label cx k) gap = true ->
  failure_origin rt cx k origin ->
  exists call,
    reaches_reporter rt hs
      (inst_lines cx b i pi ++ gap ++ flat_map (check_fail_block cx) ks ++ tail)
      None s call /\ reporter_args s call a base origin.
Proof.
  intros n k pi N Place L E F Ptr Obj Trap K Gap Link.
  destruct (checked_prefix_aligned cx s m p a base c side z rights al hs N L E F Ptr Obj)
    as [t [[Map Keep] [B [A [C Exit]]]]].
  fold n in Exit. rewrite Trap in Exit.
  exists (reporter_state t origin). split.
  - unfold pi. rewrite (access_lines _ _ _ _ _ _ _ _ _ Place), <- app_assoc.
    eapply reporter_continue.
    + exact (checked_exit rt _ _ _ _ _ Exit (avoids_prefix _ _ _ _ _ _ _ N)).
    + eapply reporter_continue.
      * apply forward_avoids. now apply avoids_raw_access.
      * eapply reporter_continue; [apply forward_avoids; exact Gap|].
        now apply failure_blocks_report.
  - pose proof (reporter_state_args t origin (proj2 Link)) as H.
    unfold reporter_args in H. rewrite A, C, B, Map in H.
    rewrite (Keep RBP), (Keep RSP) in H by discriminate. exact H.
Qed.

(** ## Locating the instruction

    The stack backend emits blocks in plan order. We split its
    output at a chosen instruction and describe exactly the code
    that the failure branch must skip to reach the shared blocks. *)

(** The index advances once per planned instruction, regardless of
    the length of the emitted sequence. *)
Local Lemma split_instructions cx b i pre pi rest :
  let j := i + Z.of_nat (List.length pre) in
  insts_lines cx b i (pre ++ pi :: rest) =
    insts_lines cx b i pre ++ inst_lines cx b j pi ++ insts_lines cx b (j + 1) rest.
Proof.
  revert i. induction pre as [|x pre IH]; intros i j.
  - unfold j. rewrite Z.add_0_r. reflexivity.
  - cbn [List.app insts_lines]. rewrite IH, <- app_assoc.
    unfold j. cbn [List.length]. rewrite Nat2Z.inj_succ.
    replace (i + Z.succ (Z.of_nat (List.length pre)))
      with (i + 1 + Z.of_nat (List.length pre)) by ring. reflexivity.
Qed.

(** The gap includes the rest of the block, all subsequent blocks
    and the common exception exit. *)
Definition failure_gap cx b i rest next ret :=
  insts_lines cx (pb_label b) (i + 1) rest ++ jump_lines cx (pb_label b) (pb_jump b) ++
  flat_map (block_lines cx) next ++ [label (special_label cx "exc")] ++ exit_lines cx ret.

Lemma emitted_suffix f b before next pre pi rest :
  let cx := plan_ctx f in
  let i := Z.of_nat (List.length pre) in
  let gap := failure_gap cx b i rest next (pl_return f) in
  let ks := access_check_kinds (pl_blocks f) in
  pl_blocks f = before ++ b :: next -> pb_insts b = pre ++ pi :: rest ->
  exists start tail, function_lines f =
    start ++ inst_lines cx (pb_label b) i pi ++ gap ++ flat_map (check_fail_block cx) ks ++ tail.
Proof.
  intros cx i gap ks Blocks Inst.
  assert (Body : blocks_lines false cx (pl_blocks f) =
    flat_map (block_lines cx) before ++
    [label (block_label cx (pb_label b))] ++ insts_lines cx (pb_label b) 0 pre ++
    inst_lines cx (pb_label b) i pi ++
    insts_lines cx (pb_label b) (i + 1) rest ++ jump_lines cx (pb_label b) (pb_jump b) ++
    flat_map (block_lines cx) next).
  { unfold blocks_lines. rewrite Blocks, flat_map_app. cbn [flat_map].
    unfold block_lines at 2. rewrite Inst, split_instructions, Z.add_0_l.
    cbn [List.app]. rewrite <- !app_assoc. reflexivity. }
  unfold function_lines, function_code. fold cx ks. rewrite Body.
  match goal with
  | |- context [flat_map (check_fail_block cx) ks ++ ?tail] =>
    rewrite !app_assoc;
    match goal with
    | |- context [?prelude ++ inst_lines cx (pb_label b) i pi] => exists prelude, tail
    end
  end.
  unfold gap, failure_gap. rewrite !app_assoc. reflexivity.
Qed.

(** At the chosen position of the emitted function, an IR trap
    leads to the nonreturning reporter call. The hypothesis on the
    gap rules out a second definition of the failure label there.
    We need no assumptions about any helper the access could call. *)
Theorem planned_failure rt hs f b before next pre rest s m p a base c side z
    rights al why ac origin :
  let cx := plan_ctx f in
  let i := Z.of_nat (List.length pre) in
  let n := Z.of_nat (size_bytes z) in
  let k := mkKind n (rights_write rights) al in
  let pi := PInst (FFused (aligned_check side n rights al) ac) in
  let gap := failure_gap cx b i rest next (pl_return f) in
  pl_blocks f = before ++ b :: next -> pb_insts b = pre ++ pi :: rest ->
  supported_check n al -> access_place ac = AtValue (Tmp p) ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a n base c side ->
  access_res m a c n rights al = Some (RTrap why) ->
  avoids (check_fail_label cx k) gap = true -> failure_origin rt cx k origin ->
  exists start tail call,
    let code := inst_lines cx (pb_label b) i pi ++ gap ++
      flat_map (check_fail_block cx) (access_check_kinds (pl_blocks f)) ++ tail in
    function_lines f = start ++ code /\
    reaches_reporter rt hs code None s call /\ reporter_args s call a base origin.
Proof.
  intros cx i n k pi gap Blocks Inst N Place L E F Ptr Obj Trap Gap Link.
  destruct (emitted_suffix _ _ _ _ _ _ _ Blocks Inst) as [start [tail Code]].
  assert (K : In k (access_check_kinds (pl_blocks f))).
  { apply (check_kind_present _ b pi).
    - rewrite Blocks. apply in_or_app. right. now left.
    - rewrite Inst. apply in_or_app. right. now left.
    - unfold pi. destruct side; reflexivity. }
  destruct (rejected_heap_access rt hs cx (pb_label b) i s m p a base c side z rights al why
    ac _ gap tail origin N Place L E F Ptr Obj Trap K Gap Link) as [call Report].
  exists start, tail, call. split; [exact Code|exact Report].
Qed.

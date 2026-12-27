(** The register checker and the frame allocator track different
    sets of temporaries. We combine the register check at a selected
    instruction with the frame allocator's touches. Together they
    justify a write to either a register or a spill slot. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Plan Abi Layout Regs RegsProof Amd64Frame Amd64Layout
  Amd64AllocatedState Amd64AllocatedSpill Amd64AllocatedChoice Amd64Survives
  Amd64AllocatedCoverage Amd64AllocatedActive Amd64AllocatedCollision Amd64AllocatedSlice
  Amd64Word Amd64Memory Amd64Machine Amd64Checks Amd64Access Amd64Flow
  Amd64RawLoad Amd64IR Amd64Pair Amd64AllocatedHome Amd64AllocatedAgreement.
Import ListNotations.
Local Open Scope list_scope.

(** ## Locating the register check

    The register checker visits instructions in reverse order.
    We number the block and its instructions in forward order
    so that we can identify the suffix it visits first. *)

Local Definition number_instruction tm ei :=
  mkRInst (names_to_tids tm (einst_uses ei))
          (names_to_tids tm (einst_defs ei)) (einst_call ei).

Local Lemma number_list tm eis acc :
  einsts_to_r_acc tm eis acc = rev acc ++ map (number_instruction tm) eis.
Proof.
  revert acc. induction eis as [|ei eis IH]; intro acc.
  - cbn [einsts_to_r_acc map]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [einsts_to_r_acc map]. rewrite IH. cbn [rev]. now rewrite <- app_assoc.
Qed.

Local Lemma block_number plan tm pos eb :
  nth_error (allocated_blocks plan) pos = Some eb ->
  exists rb, nth_error (numbered_blocks plan tm) pos = Some rb /\
             rb_insts rb = map (number_instruction tm) (eb_insts eb).
Proof.
  unfold numbered_blocks. rewrite eblocks_to_r_acc_eq. cbn [rev app].
  set (bm := number_eblocks_labels _ _ _). generalize O.
  revert pos. generalize (allocated_blocks plan).
  intro l. induction l as [|b rest IH]; intros pos idx Here; destruct pos;
    try discriminate; cbn [eblocks_to_r_list nth_error].
  - injection Here as <-. eexists. split; [reflexivity|]. cbn [rb_insts]. now rewrite number_list.
  - now apply IH.
Qed.

Definition register_set plan tm rm pos tail :=
  let rbs := numbered_blocks plan tm in
  match nth_error rbs pos with
  | Some rb => register_live_after rm rbs rb (einsts_to_r_acc tm tail [])
  | None => []
  end.

Local Opaque register_live_after rblock_liveness.

Lemma selected_destination f plan tm cm rm pos eb pre ei tail n d slots after :
  accepted_map f plan tm cm rm ->
  nth_error (allocated_blocks plan) pos = Some eb ->
  eb_insts eb = pre ++ ei :: tail -> In n (einst_defs ei) -> nm_find n tm = Some d ->
  mapped_incl rm after (register_set plan tm rm pos tail) ->
  unmapped_slot_ok rm slots [d] after ->
  dest_no_collision rm slots d after.
Proof.
  intros [_ Valid] Block At Def Id Keep Spills.
  destruct (block_number _ tm _ _ Block) as [rb [Index Insts]].
  rewrite At, map_app in Insts. cbn [map] in Insts.
  unfold register_set in Keep. rewrite Index, number_list in Keep.
  apply nth_error_In in Index.
  eapply validated_destination; [exact Valid|exact Index|exact Insts| |exact Keep|exact Spills].
  exact (Amd64Survives.numbered_use _ _ _ _ Id Def).
Qed.

(** ## A proposed live set

    The live registers come from the checker at the given block
    position. For spills we require a common point in the frame
    allocator's numbering. The two numberings need not agree
    when instruction selection combines several operations. *)

Definition registers_cover (rm : ZMap.t hreg) live after :=
  forallb (fun i =>
    match zmap_find_nat i rm with
    | Some _ => existsb (Nat.eqb i) live
    | None => true
    end) after.

Local Lemma registers_cover_sound rm live after :
  registers_cover rm live after = true -> mapped_incl rm after live.
Proof.
  intros Test i Mapped Here. apply forallb_forall with (x := i) in Test; [|exact Here].
  destruct (zmap_find_nat i rm); [|contradiction].
  apply existsb_exists in Test as [j [Present Eq]]. apply Nat.eqb_eq in Eq. now subst j.
Qed.

Definition checked_after f plan rm pos tail d after x :=
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  point_test f (rev' ns) cm (d :: after) x &&
  registers_cover rm (register_set plan tm rm pos tail) after.

(** The same context supplies the emitted lines, the value
    locations, and the offsets for the spill test. *)
Theorem checked_instruction sy f plan code pos eb pre ei tail :
  lower_function sy f = Some plan -> function_code_allocated sy f plan = Some code ->
  locals_sized plan ->
  nth_error (allocated_blocks plan) pos = Some eb ->
  eb_insts eb = pre ++ ei :: tail ->
  at_selected f plan code eb ei (fun rc names cm rm _ =>
    slots_laid_out (rc_cx rc) /\ value_homes rc names cm rm /\
    forall n d after x,
      In n (einst_defs ei) -> nth_error names d = Some n ->
      checked_after f plan rm pos tail d after x = true ->
      dest_no_collision rm (computed_slot_of rc names) d after).
Proof.
  intros Lower Compiled Locals Block At.
  destruct (allocated_body_choice _ _ _ _ Compiled)
    as [rc [start [gap [post [Selected [Body [Layout _]]]]]]].
  pose proof (live_spills _ _ _ _ Lower Locals Selected) as Spills.
  pose proof (function_numbered f) as Numbered.
  assert (Member : In ei (eb_insts eb)) by (rewrite At; apply in_or_app; right; now left).
  destruct (emitted_instruction rc _ [] _ _ (nth_error_In _ _ Block) Member)
    as [before [rest Lines]].
  rewrite Lines in Body. rewrite <- !app_assoc in Body.
  unfold at_selected, checked_after.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Numbered as [_ [_ [Lookup _]]].
  destruct Spills as [rm [Map [Homes Safe]]].
  exists rc,rm,(start ++ rentry_lines rc (entry_plan f plan) ++ before).
  eexists. split; [rewrite <- !app_assoc; exact Body|]. split; [exact Map|].
  split; [exact (proj1 (Layout Locals))|]. split; [exact Homes|].
  intros n d after x Def Name Check. apply andb_true_iff in Check as [Test Cover].
  destruct (point_test_sound _ _ _ _ _ Test) as [Typed Active].
  exact (selected_destination _ _ _ _ _ _ _ _ _ _ _ _ _ _ Map Block At Def
    (proj1 (Lookup d n) Name) (registers_cover_sound _ _ _ Cover)
    (Safe [d] after x Typed Active)).
Qed.

(** The checked live set supplies the noninterference condition
    for an integer load. The caller can test it on the concrete
    assignment and the instructions following the load. *)
Theorem checked_integer_load sy f plan code pos eb pre tail i p side n rights al d t k z :
  let ac := ALoad d k t 0 (AtValue (Tmp p)) in
  let ei := EPlain i (PInst (FFused (aligned_check side n rights al) ac)) in
  lower_function sy f = Some plan -> function_code_allocated sy f plan = Some code ->
  locals_sized plan -> nth_error (allocated_blocks plan) pos = Some eb ->
  eb_insts eb = pre ++ ei :: tail ->
  integer_load t k = Some z -> supported_check n al -> Z.of_nat (size_bytes z) <= n ->
  Validate.rights_allow rights Read = true ->
  at_selected f plan code eb ei (fun rc names cm rm lines =>
    let cx := rc_cx rc in
    let offsets := computed_slot_of rc names in
    forall ge cfg rest j e m q earlier rt hs s a base c before after tenv index x,
    test_inputs e p earlier side a c ->
    frame_encodable cx -> frame_placed cx s ->
    live_state rc names cm rm before tenv e s ->
    live_pointer rc names before tenv s p a base -> heap_operand cx s m a n base c side ->
    value_index cm index -> nth_error names index = Some d ->
    incl (RegsProof.live_without index after) before ->
    checked_after f plan rm pos tail index after x = true ->
    let first := aligned_test p q earlier side n rights al in
    let raw := Let d k (RawLoad t 0) [Tmp q] in
    let val := loaded_integer t k (load_bytes m a (Z.of_nat (size_bytes z))) in
    let out := put d (WInt val) (put q (WPtr (mkPtr a c)) e) in
    agree (access_res m a c n rights al)
      (two_steps ge (at_code cfg (eb_label eb) (first :: raw :: rest) j e m))
      (run_flow rt hs lines s) s (failure_label_aligned cx n rights al)
      (at_code cfg (eb_label eb) rest j out m)
      (fun u trace => trace = [] /\ mapped u = mapped s /\
        home_written rc s u d (numbered_location rm offsets index) val /\
        live_state rc names cm rm after (RegsProof.tenv_set tenv index val) out u)).
Proof.
  intros ac ei Lower Compiled Locals Block Inst Width Span Size Allow.
  pose proof (checked_instruction _ _ _ _ _ _ _ _ _ Lower Compiled Locals Block Inst) as Chosen.
  unfold at_selected in *. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Chosen as [rc [rm [start [post [Lines [Map [Layout [Homes Safe]]]]]]]].
  exists rc,rm,start,post. split; [exact Lines|]. split; [exact Map|].
  intros ge cfg rest j e m q earlier rt hs s
    a base c before after tenv index x Env E F Initial Ptr Obj Typed Name Kept Test.
  pose proof (Safe d index after x (or_introl eq_refl) Name Test) as Apart.
  refine (Amd64AllocatedSlice.selected_access ge cfg (eb_label eb) rest j e m p q earlier side n rights al
      (Let d k (RawLoad t 0) [Tmp q]) ac rt hs rc i s _ _ _ _ _ Span _ eq_refl _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. destruct k; reflexivity.
  - exact (live_load_pair ge cfg (eb_label eb) rest j e m p q earlier side d rt hs rc i s
      a base c (rev' ns) cm rm before after tenv index t k z n rights al
      Width Span Size Allow Env Layout E F Homes Initial Ptr Obj Typed Name Kept Apart).
Qed.

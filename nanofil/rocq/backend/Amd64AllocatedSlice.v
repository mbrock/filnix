(** A compiled function contains a sequence of instructions for
    each selected check and access. We locate that sequence in the
    function and compare its execution with the two IR steps.
    The live registers and slots come from the same allocation
    the compiler used for these lines. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Layout Amd64Checks Amd64Access Amd64Flow
  Amd64RawLoad Amd64RawStore Amd64IR Amd64Pair Amd64Covering Amd64AllocatedHome
  Amd64AllocatedPair Amd64AllocatedState Amd64AllocatedSpill Amd64Survives
  Amd64AllocatedChoice Amd64AllocatedAgreement.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The lines in the function

    The selected lines and their context stay fixed when the
    caller supplies a machine state. The remaining lines of the
    function precede or follow the selected instruction. *)

Definition at_selected f plan code eb ei
    (spec : rctx -> list name -> ZMap.t class -> ZMap.t hreg -> list line -> Prop) :=
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  exists rc rm pre post,
    let lines := reinst_lines rc (eb_label eb) ei in
    code = pre ++ lines ++ post /\ accepted_map f plan tm cm rm /\
    spec rc (rev' ns) cm rm lines.

Lemma selected_slice sy f plan code eb ei spec :
  lower_function sy f = Some plan -> function_code_allocated sy f plan = Some code ->
  locals_sized plan -> In eb (allocated_blocks plan) -> In ei (eb_insts eb) ->
  (forall rc names cm rm, slots_laid_out (rc_cx rc) ->
    value_homes rc names cm rm -> spec rc names cm rm (reinst_lines rc (eb_label eb) ei)) ->
  at_selected f plan code eb ei spec.
Proof.
  intros Lower Compiled Locals Block Inst Prove.
  destruct (accepted_instruction _ _ _ _ _ _ Lower Compiled Block Inst)
    as [rc [pre [post [Lines [Homes [Layout _]]]]]].
  unfold accepted_homes in Homes. unfold at_selected.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Homes as [rm [Map Words]].
  exists rc,rm,pre,post. split; [exact Lines|]. split; [exact Map|].
  exact (Prove _ _ _ _ (proj1 (Layout Locals)) Words).
Qed.

(** The selector consumes the check and its access regardless
    of what other proofs are available in the block. *)
Local Lemma selected_access ge cfg b rest j e m p q earlier side n rights al raw ac
    rt hs rc i s verdict failure out m' post :
  supported_check n al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.access_offset ac = 0 ->
  let first := aligned_test p q earlier side n rights al in
  let ei := EPlain i (PInst (FFused (aligned_check side n rights al) ac)) in
  allocated_pair_agrees ge cfg b rest j e m first raw rt hs rc i s
    verdict failure out m' post ->
  agree verdict (two_steps ge (at_code cfg b (first :: raw :: rest) j e m))
    (run_flow rt hs (reinst_lines rc b ei) s) s failure (at_code cfg b rest j out m') post.
Proof.
  intros Span Select Zero first ei Pair.
  specialize (Pair nm_empty Fuse.proofs_empty).
  unfold emitted_allocated_pair, first in Pair.
  rewrite select_check, (fuse_check_access _ _ _ _ _ _ _ _ _ _ Span Select Zero) in Pair.
  exact Pair.
Qed.

(** ## Executing the selected lines

    The live set supplies the address in both cases. A load
    can reuse a home when the old temporary dies. A store can
    read a live source or use a constant. *)

Theorem compiled_integer_load sy f plan code eb i p side n rights al d t k z :
  let ac := ALoad d k t 0 (AtValue (Tmp p)) in
  let ei := EPlain i (PInst (FFused (aligned_check side n rights al) ac)) in
  lower_function sy f = Some plan -> function_code_allocated sy f plan = Some code ->
  locals_sized plan -> In eb (allocated_blocks plan) -> In ei (eb_insts eb) ->
  integer_load t k = Some z -> supported_check n al -> Z.of_nat (size_bytes z) <= n ->
  Validate.rights_allow rights Read = true ->
  at_selected f plan code eb ei (fun rc names cm rm lines =>
    let cx := rc_cx rc in
    let offsets := computed_slot_of rc names in
    forall ge cfg rest j e m q earlier rt hs s a base c before after tenv index,
    test_inputs e p earlier side a c ->
    frame_encodable cx -> frame_placed cx s ->
    live_state rc names cm rm before tenv e s ->
    live_pointer rc names before tenv s p a base -> heap_operand cx s m a n base c side ->
    value_index cm index -> nth_error names index = Some d ->
    incl (RegsProof.live_without index after) before ->
    RegsProof.dest_no_collision rm offsets index after ->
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
  apply (selected_slice _ _ _ _ _ _ _ Lower Compiled Locals Block Inst).
  intros rc names cm rm Layout Homes cx offsets ge cfg rest j e m q earlier rt hs s
    a base c before after tenv index Env E F Initial Ptr Obj Typed Name Kept Apart.
  refine (selected_access ge cfg (eb_label eb) rest j e m p q earlier side n rights al
      (Let d k (RawLoad t 0) [Tmp q]) ac rt hs rc i s _ _ _ _ _ Span _ eq_refl _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. destruct k; reflexivity.
  - exact (live_load_pair ge cfg (eb_label eb) rest j e m p q earlier side d rt hs rc i s
      a base c names cm rm before after tenv index t k z n rights al
      Width Span Size Allow Env Layout E F Homes Initial Ptr Obj Typed Name Kept Apart).
Qed.

Theorem compiled_integer_store sy f plan code eb i p side n rights al v w k z :
  let ac := AStore w 0 v (AtValue (Tmp p)) in
  let ei := EPlain i (PInst (FFused (aligned_check side n rights al) ac)) in
  lower_function sy f = Some plan -> function_code_allocated sy f plan = Some code ->
  locals_sized plan -> In eb (allocated_blocks plan) -> In ei (eb_insts eb) ->
  integer_store_size w = Some z -> width_value_class w = Some k ->
  supported_check n al -> Z.of_nat (size_bytes z) <= n ->
  Validate.rights_allow rights Write = true ->
  at_selected f plan code eb ei (fun rc names cm rm lines =>
    let cx := rc_cx rc in
    forall ge cfg rest j e m q earlier rt hs s a base c live tenv val,
    test_inputs e p earlier side a c ->
    frame_encodable cx -> frame_placed cx s ->
    live_state rc names cm rm live tenv e s ->
    live_pointer rc names live tenv s p a base -> heap_operand cx s m a n base c side ->
    let out := put q (WPtr (mkPtr a c)) e in
    (access_res m a c n rights al = Some ok ->
      operand_live (live_names names live) v /\ value_x ge out k v = Some (WInt val)) ->
    let first := aligned_test p q earlier side n rights al in
    let raw := RawStore w 0 v (Tmp q) in
    let m' := store_bytes m a (Z.of_nat (size_bytes z)) val in
    agree (access_res m a c n rights al)
      (two_steps ge (at_code cfg (eb_label eb) (first :: raw :: rest) j e m))
      (run_flow rt hs lines s) s (failure_label_aligned cx n rights al)
      (at_code cfg (eb_label eb) rest j out m')
      (fun u trace => trace = [] /\ scratch_only s u /\
        live_state rc names cm rm live tenv out u /\
        (forall x, bytes u x = write_at z (bytes s) a val x) /\
        (forall x, bytes s x = m_bytes m x -> bytes u x = m_bytes m' x))).
Proof.
  intros ac ei Lower Compiled Locals Block Inst Width K Span Size Allow.
  apply (selected_slice _ _ _ _ _ _ _ Lower Compiled Locals Block Inst).
  intros rc names cm rm Layout Homes cx ge cfg rest j e m q earlier rt hs s
    a base c live tenv val Env E F Initial Ptr Obj out Source.
  refine (selected_access ge cfg (eb_label eb) rest j e m p q earlier side n rights al
      (RawStore w 0 v (Tmp q)) ac rt hs rc i s _ _ _ _ _ Span _ eq_refl _).
  - cbn [Fuse.proven_access]. unfold name_eqb. now rewrite term_eqb_refl.
  - exact (live_store_pair ge cfg (eb_label eb) rest j e m p q earlier side v rt hs rc i s
      a base c names cm rm live tenv w k z val n rights al
      Width K Span Size Allow Env Layout E F Homes Initial Ptr Obj Source).
Qed.

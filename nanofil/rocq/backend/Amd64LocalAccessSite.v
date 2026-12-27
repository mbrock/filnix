(** We follow a local [[check]] and its [[raw-access|raw access]]
    from the final IR to the emitted procedure. The check names
    a declared stack object. We find that object's payload and
    shadow array in the selected frame and identify the actual
    memory instruction for each operand.

    The stack emitter also implements local checks. The
    compiler normally selects it for functions that use
    [setjmp_func], where the validator forbids named locals.
    We give a separate result for stack emission on its own. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate Evidence Walk Single Invariant.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Amd64Lowering
  Amd64ReusedCheck Amd64ProofMaps Amd64CheckedPlan Amd64ReusePosition
  Amd64SelectedAccess Amd64PairedLines Amd64Survives Amd64AllocatedChoice
  Amd64Flow Amd64LoopGuard Amd64NativeReuseSetup Amd64NativeReuseSites Amd64LocalAccess
  Amd64LocalAccessSource Amd64LocalAccessLayout Amd64LocalAccessGuard
  Amd64LocalAccessOperand Amd64LocalAccessPointer Amd64LocalAccessKinds.
From Backend Require Fuse Amd64ReusedStack.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The pair in the plan

    The local proof supplies the entire address. The paired
    instruction must use a zero offset from that address, and
    its width, rights and alignment must fit the proof. *)

Local Lemma checked_local_pair s q id off n r al raw rest live out x need :
  checked_inst_rest s (Let q A (CheckLocal id off n r al) []) (raw :: rest) live = Some out ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  covers_operand x need n r al.
Proof.
  cbn [checked_inst_rest]. intros Valid Raw. rewrite Raw in Valid.
  destruct (_ && _) eqn:Used in Valid; [|discriminate].
  apply andb_true_iff in Used as [Used _]. apply andb_true_iff in Used as [_ Covered].
  unfold covered_access in Covered. rewrite Raw in Covered.
  unfold covers_operand. destruct (access_size_align x) as [size align].
  repeat rewrite andb_true_iff in Covered.
  destruct Covered as [[[[[_ _] Size] Al] _] Right].
  apply Z.leb_le in Size. apply Z.eqb_eq in Al. cbn [fst snd]. auto.
Qed.

Local Lemma paired_local q id off n r al raw c ac :
  paired_access (Let q A (CheckLocal id off n r al) []) raw q c ac ->
  c = CheckLocal id off n r al /\
  Fuse.proven_access Fuse.Local raw q (AtLocal id off) = Some ac.
Proof.
  intros (storage & dst & Pair & Selected & Zero & Place).
  cbn [prepare_check] in Pair. inversion Pair; subst. split; [reflexivity|congruence].
Qed.

Definition local_plan f pl b raw q id off n r al :=
  setjmp_func f = false /\
  exists extent pb ac,
    In (id,extent) (local_objects f) /\ 0 <= extent < 2 ^ 31 /\
    local_planned pl id extent /\
    In pb (pl_blocks pl) /\ pb_label pb = b_label b /\
    In (PInst (FFused (CheckLocal id off n r al) ac)) (pb_insts pb) /\
    Fuse.proven_access Fuse.Local raw q (AtLocal id off) = Some ac.

Lemma validated_local_plan sy md f pl b k raw rest q id off n r al x delta need :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = Let q A (CheckLocal id off n r al) [] :: raw :: rest ->
  Validate.raw_access raw = Some (q,x,delta,need) ->
  lower_function sy f = Some pl ->
  delta = 0 /\ local_parameters off n al /\ covers_operand x need n r al /\
  valid_inst md (temp_defs f) raw = true /\ local_plan f pl b raw q id off n r al.
Proof.
  intros Valid Fn Block Position Raw Lower.
  set (test := Let q A (CheckLocal id off n r al) []) in *.
  destruct (skipn_cons _ _ _ _ _ Position) as (Head & Next & _).
  destruct (skipn_cons _ _ _ _ _ Next) as (At & _).
  pose proof (nth_error_In _ _ Head) as Here.
  pose proof (validated_inst _ _ _ _ Valid Fn Block (nth_error_In _ _ At)) as Well.
  pose proof (validated_inst _ _ _ _ Valid Fn Block Here) as Test.
  assert (Params : local_parameters off n al).
  { apply (local_parameters_valid id off n r al).
    unfold test in Test. cbn [valid_inst] in Test. repeat rewrite andb_true_iff in Test. tauto. }
  destruct (local_planned_check _ _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Lower)
    as (Stack & extent & Declared & Size & Planned).
  assert (Md : checked_module md).
  { split; [exact Valid|]. unfold module_checked. apply existsb_exists.
    exists (IFunc f). split; [exact Fn|]. apply existsb_exists. exists b.
    split; [exact Block|]. apply orb_true_iff. left. apply existsb_exists.
    exists test. now split. }
  assert (Pending : pending_check (b_insts b) (S k) = Some test)
    by (cbn [pending_check]; now rewrite Head).
  destruct (paired_prefix _ _ _ _ _ _ _ Md Fn Block Position eq_refl)
    as (entry & live & out & _ & _ & Use).
  destruct (paired_plan_from_position sy md f pl b (S k) raw rest q x delta need test
    Md Fn Block Next Pending Raw Lower) as (pb & c & ac & Plan & Label & Inst & Pair).
  pose proof (paired_access_zero _ _ _ _ _ _ _ _ Raw Pair) as Zero. subst delta.
  destruct (paired_local _ _ _ _ _ _ _ _ _ Pair) as (-> & Proven).
  split; [reflexivity|]. split; [exact Params|].
  split; [exact (checked_local_pair _ _ _ _ _ _ _ _ _ _ _ _ _ Use Raw)|].
  split; [exact Well|]. split; [exact Stack|]. exists extent,pb,ac.
  split; [exact Declared|]. split; [exact Size|]. split; [exact Planned|].
  split; [exact Plan|]. split; [exact Label|]. now split.
Qed.

(** ## The selected instructions

    Register allocation can combine a heap check with an
    earlier address calculation. A local check has a constant
    offset, so it remains a separate instruction in the
    selected block. We retain the context that supplies its
    actual frame offsets. *)

Lemma local_register_lines sy f pl code pb id off n r al ac :
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  In pb (pl_blocks pl) ->
  In (PInst (FFused (CheckLocal id off n r al) ac)) (pb_insts pb) ->
  exists rc pre i post,
    context_selection sy f pl rc /\ accepted_homes f pl rc /\
    code = pre ++ local_guard (rc_cx rc) (pb_label pb) (decimal i) id off n r al ++
      local_body (ReuseAllocated rc) (pb_label pb) i ac ++ post.
Proof.
  intros Lower Emit Block Inst.
  destruct (selected_choice (plan_reads pl) _ _ _ Inst)
    as (Name & ei & Choice & Member).
  destruct Choice as [i|i d o args lower size rights align before after Pair Full Ptr Call Once];
    [|discriminate].
  destruct (allocated_body_choice _ _ _ _ Emit)
    as (rc & pre & gap & post & Selected & Body & _).
  pose proof (selected_block_in _ _ Block) as InCode.
  destruct (emitted_instruction rc _ [] _ _ InCode Member) as (before & after & Lines).
  unfold plan_reads in Name. rewrite Name in Lines. rewrite Lines in Body.
  exists rc,(pre ++ rentry_lines rc (entry_plan f pl) ++ before),i. eexists.
  split; [exact Selected|]. split; [exact (selected_homes _ _ _ _ Lower Selected)|].
  cbn [reinst_lines rpinst_lines] in Body. rewrite <- !app_assoc in Body.
  rewrite <- !app_assoc. exact Body.
Qed.

Lemma local_stack_lines pl pb id off n r al ac :
  In pb (pl_blocks pl) ->
  In (PInst (FFused (CheckLocal id off n r al) ac)) (pb_insts pb) ->
  exists pre i post,
    let cx := plan_ctx pl in
    Emit.function_code false pl =
      pre ++ local_guard cx (pb_label pb) (decimal i) id off n r al ++
      local_body (ReuseStack cx) (pb_label pb) i ac ++ post.
Proof.
  intros Block Inst.
  destruct (Amd64ReusedStack.stack_instruction _ _ _ Block Inst)
    as (i & pre & post & Code).
  exists pre,i,post. intros cx. rewrite app_assoc with
    (l := local_guard cx (pb_label pb) (decimal i) id off n r al).
  exact Code.
Qed.

(** ## A visit to either implementation

    The site identifies a declared object and the instructions
    that use it. If the constants fail the check, execution
    from the beginning of the sequence cannot continue into the
    raw operation. We also cover visits from the surrounding
    procedure, including attempts at unmapped operands. *)

Local Open Scope nat_scope.

Definition local_site f code b raw q id off n r al x need em :=
  exists obj pre i ac post,
    let cx := reuse_context em in
    let pc := List.length pre in
    let guard := local_guard cx (b_label b) (decimal i) id off n r al in
    let first := pc + List.length guard in
    let body := local_body em (b_label b) i ac in
    In (id,ls_size obj) (local_objects f) /\ (0 <= ls_size obj < 2 ^ 31)%Z /\
    nm_find id (cx_locals cx) = Some obj /\ local_bounds obj (cx_size cx) /\
    Fuse.proven_access Fuse.Local raw q (AtLocal id off) = Some ac /\
    code = pre ++ guard ++ body ++ post /\
    (local_pass off (ls_size obj) n al = false ->
      forall rt hs s, run_flow rt hs (guard ++ body ++ post) s = None) /\
    (forall rt hs entry s, local_entry code entry pc obj off n al = true ->
      local_entries rt hs entry code s first obj off n al) /\
    local_operands code pc first em ac obj off n al x need.

Lemma local_site_at md f code b raw q id off n r al x need em extent pre i ac post :
  local_parameters off n al -> covers_operand x need n r al ->
  valid_inst md (temp_defs f) raw = true ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  In (id,extent) (local_objects f) -> (0 <= extent < 2 ^ 31)%Z ->
  local_layout (reuse_context em) id extent ->
  Fuse.proven_access Fuse.Local raw q (AtLocal id off) = Some ac ->
  code = pre ++ local_guard (reuse_context em) (b_label b) (decimal i) id off n r al ++
    local_body em (b_label b) i ac ++ post ->
  local_site f code b raw q id off n r al x need em.
Proof.
  intros Params Covers Valid Raw Declared Size (obj & Found & <- & Bounds) Selected Code.
  exists obj,pre,i,ac,post. intros cx pc guard first body.
  split; [exact Declared|]. split; [exact Size|]. split; [exact Found|].
  split; [exact Bounds|]. split; [exact Selected|]. split; [exact Code|].
  split.
  { intros Rejected rt hs s.
    exact (local_rejects _ _ _ _ _ _ _ _ _ _ _ _ _ Found Params Size Rejected). }
  assert (Guard : placed_at code pc guard).
  { rewrite Code. apply placed_in_piece. }
  assert (Body : placed_at code first body).
  { unfold first,pc. rewrite Code, app_assoc, <- List.length_app. apply placed_in_piece. }
  assert (Entry : forall rt hs entry s, local_entry code entry pc obj off n al = true ->
    local_entries rt hs entry code s first obj off n al).
  { intros rt hs entry s Single tick w Seen.
    exact (arrival_local_guard _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Found Params Size Guard Single Seen). }
  split; [exact Entry|].
  eapply emitted_local_operands; [exact Bounds|exact Params|exact Covers|exact Selected|
    exact Raw|exact Valid|exact Body|exact Entry].
Qed.

Theorem validated_local_stack sy md f pl b k raw rest q id off n r al x delta need :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = Let q A (CheckLocal id off n r al) [] :: raw :: rest ->
  Validate.raw_access raw = Some (q,x,delta,need) ->
  lower_function sy f = Some pl ->
  delta = 0%Z /\ local_parameters off n al /\ covers_operand x need n r al /\
  local_site f (Emit.function_code false pl) b raw q id off n r al x need (ReuseStack (plan_ctx pl)).
Proof.
  intros Valid Fn Block Position Raw Lower.
  destruct (validated_local_plan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Valid Fn Block Position Raw Lower)
    as (-> & Params & Covers & Well & _ & extent & pb & ac & Declared & Size &
        Planned & InPlan & Label & Pair & Selected).
  destruct (local_stack_lines _ _ _ _ _ _ _ _ InPlan Pair) as (pre & i & post & Code).
  rewrite Label in Code. split; [reflexivity|]. split; [exact Params|]. split; [exact Covers|].
  eapply local_site_at; [exact Params|exact Covers|exact Well|exact Raw|exact Declared|
    exact Size|exact (local_stack_layout _ _ _ Planned)|exact Selected|exact Code].
Qed.

(** The ordinary compiler chooses the allocated version for
    every function in which the validator accepted a local
    check. The selected register assignment passed validation. *)

Definition local_use f pl code b raw q id off n r al x need :=
  exists em, reuse_emission f pl em /\
    local_site f code b raw q id off n r al x need em.

Definition local_uses f pl code :=
  forall b k raw rest q id off n r al x delta need,
    In b (fn_blocks f) ->
    skipn k (b_insts b) = Let q A (CheckLocal id off n r al) [] :: raw :: rest ->
    Validate.raw_access raw = Some (q,x,delta,need) ->
    delta = 0%Z /\ local_parameters off n al /\ covers_operand x need n r al /\
    local_use f pl code b raw q id off n r al x need.

Theorem validated_local_uses sy md f pl code :
  valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl)
   else function_code_allocated sy f pl) = Some code ->
  local_uses f pl code.
Proof.
  intros Valid Fn Lower Emit b k raw rest q id off n r al x delta need Block Position Raw.
  destruct (validated_local_plan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Valid Fn Block Position Raw Lower)
    as (-> & Params & Covers & Well & Stack & extent & pb & ac & Declared & Size &
        Planned & InPlan & Label & Pair & Selected).
  rewrite Stack in Emit.
  destruct (local_register_lines _ _ _ _ _ _ _ _ _ _ _ Lower Emit InPlan Pair)
    as (rc & pre & i & post & Chosen & Homes & Code).
  rewrite Label in Code. split; [reflexivity|]. split; [exact Params|]. split; [exact Covers|].
  exists (ReuseAllocated rc). split; [exact (conj Stack Homes)|].
  eapply local_site_at; [exact Params|exact Covers|exact Well|exact Raw|exact Declared|
    exact Size|exact (local_selected_layout _ _ _ _ _ _ Chosen Planned)|exact Selected|exact Code].
Qed.

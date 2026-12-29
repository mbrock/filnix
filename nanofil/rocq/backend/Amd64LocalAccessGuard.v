(** The local [[check]] jumps over the failure handler to
    two instructions that compute the addresses. We ask what
    must hold whenever execution reaches the next instruction,
    even if that instruction faults.

    For a valid offset the two displacements alone establish
    the addresses. For an invalid offset we must rule out a
    jump into the middle of the check. We use [single_entry]
    to check this property on the actual emitted lines. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Nanofil Require Coverage.
From Backend Require Import Asm Plan Abi Layout EmitInst
  Amd64Word Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureFlow Amd64ProcedureLoop
  Amd64LoopPredecessor Amd64LoopGuard Amd64LoopAttempt Amd64LoopPointerEntry
  Amd64NativeReuseSetup Amd64LocalAccess Amd64LocalAccessLayout Amd64Checks
  Amd64Frame Amd64ReusedCheck Amd64Guarded.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The target of the successful branch

    Nine instructions load the constants and perform the
    comparisons. The next instruction jumps to the address
    calculation. The last line before that label is a trap. *)

Definition local_guard cx b i id off n r al :=
  local_check cx b i id off (mkKind n (rights_write r) al).

Definition local_entry code entry pc obj off n al :=
  local_pass off (ls_size obj) n al || single_entry code entry pc (pc+18).

Lemma local_guard_length cx b i id obj off n r al :
  nm_find id (cx_locals cx) = Some obj ->
  List.length (local_guard cx b i id off n r al) = 19.
Proof.
  intro Found. unfold local_guard. rewrite (local_check_parts _ _ _ _ _ _ _ _ _ Found).
  rewrite !length_app. unfold local_addresses, local_address.
  destruct (_ && _); reflexivity.
Qed.

Local Lemma local_branch cx b i id obj off n r al j l :
  nm_find id (cx_locals cx) = Some obj ->
  nth_error (local_guard cx b i id off n r al) j = Some l ->
  branch_target l = Some (local_label cx b i "localok") ->
  j = 9.
Proof.
  intros Found At Target. unfold local_guard in At.
  rewrite (local_check_parts _ _ _ _ _ _ _ _ _ Found) in At.
  assert (Different : local_label cx b i "localfail" <> local_label cx b i "localok").
  { apply String.eqb_neq. rewrite local_label_eqb. reflexivity. }
  do 17 (try (destruct j as [|j]; [injection At as <-|])).
  all: try reflexivity.
  all: try solve [discriminate Target].
  all: try solve [cbn [branch_target ins0 sym] in Target; congruence].
  unfold local_addresses, local_address in At.
  destruct (_ && _) in At; destruct j as [|[|j]];
    try (injection At as <-; discriminate Target); destruct j; discriminate At.
Qed.

Local Lemma local_branch_in_code code pc cx b i id obj off n r al j l :
  nm_find id (cx_locals cx) = Some obj ->
  placed_at code pc (local_guard cx b i id off n r al) ->
  pc <= j < pc+18 ->
  nth_error code j = Some l ->
  branch_target l = Some (local_label cx b i "localok") ->
  j = pc+9.
Proof.
  intros Found Here Range Line Target.
  destruct (nth_error (local_guard cx b i id off n r al) (j-pc)) as [m|] eqn:At.
  - specialize (Here _ _ At). replace (pc+(j-pc)) with j in Here by lia.
    rewrite Line in Here. injection Here as <-.
    pose proof (local_branch _ _ _ _ _ _ _ _ _ _ _ Found At Target). lia.
  - apply nth_error_None in At. rewrite (local_guard_length _ _ _ _ _ _ _ _ _ Found) in At. lia.
Qed.

Lemma local_jump_arrival rt hs entry code s pc cx b i id obj off n r al k v :
  nm_find id (cx_locals cx) = Some obj ->
  placed_at code pc (local_guard cx b i id off n r al) ->
  single_entry code entry pc (pc+18) = true ->
  arrives rt hs entry code s k (pc+17) v ->
  exists tick u, arrives rt hs entry code s tick (pc+9) u.
Proof.
  intros Found Here Single Seen.
  assert (Trap : nth_error code (pc+15) = Some (ins0 "ud2" [])).
  { apply Here. unfold local_guard. rewrite (local_check_parts _ _ _ _ _ _ _ _ _ Found).
    reflexivity. }
  assert (Good : nth_error code (pc+16) = Some (label (local_label cx b i "localok"))).
  { apply Here. unfold local_guard. rewrite (local_check_parts _ _ _ _ _ _ _ _ _ Found).
    reflexivity. }
  unfold single_entry in Single.
  destruct (nth_error code pc) as [[| | | ]|]; try discriminate.
  apply andb_true_iff in Single as [Start Edges].
  inversion Seen as [j Entry|tick j u name Prev LabelAt|
    tick j u instop suffix2 operands dst t next Prev Line Go Next]; subst.
  - unfold enters_inside in Start. rewrite Entry in Start. unfold interior in Start.
    rewrite negb_true_iff, andb_false_iff, !Nat.ltb_ge in Start. lia.
  - replace j with (S (pc+15)) in Prev by lia.
    destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Prev Trap)
      as (count & w & _ & _ & Step). discriminate Step.
  - pose proof (interior_predecessor _ _ _ _ _ _ _ _ _ _ _ Edges Line Go Next ltac:(lia))
      as Range.
    destruct dst as [target|].
    + destruct (label_pc_source _ _ _ Next) as (pos & Eq & At).
      replace pos with (pc+16) in At by lia. rewrite Good in At. injection At as <-.
      pose proof (procedure_target _ _ _ _ _ _ Go) as Target.
      pose proof (local_branch_in_code _ _ _ _ _ _ _ _ _ _ _ _ _ Found Here Range Line Target)
        as Index.
      rewrite <- Index. now exists tick,u.
    + injection Next as Eq. replace j with (pc+16) in Line by lia. rewrite Good in Line. discriminate.
Qed.

(** ## Recovering the comparisons

    We can now follow the successful branch back through the
    instructions that set its flags. Each of these instructions
    has a unique predecessor on this visit. *)

Lemma arrival_local_pass rt hs entry code s pc cx b i id obj off n r al k v :
  nm_find id (cx_locals cx) = Some obj ->
  local_parameters off n al -> (0 <= ls_size obj < 2 ^ 31)%Z ->
  placed_at code pc (local_guard cx b i id off n r al) ->
  local_entry code entry pc obj off n al = true ->
  arrives rt hs entry code s k (pc+17) v ->
  local_pass off (ls_size obj) n al = true.
Proof.
  intros Found Params Size Here Entry Seen.
  apply orb_true_iff in Entry as [Pass|Single]; [exact Pass|].
  destruct (local_jump_arrival _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Found Here Single Seen)
    as (tick & u & Jump).
  unfold local_guard in Here. rewrite (local_check_parts _ _ _ _ _ _ _ _ _ Found) in Here.
  pose proof (proj1 (placed_split _ _ _ _ Here)) as Prefix.
  set (fail := local_label cx b i "localfail") in *.
  set (pre := local_prefix cx off (ls_size obj) n al fail) in *.
  assert (Inst : Forall instruction_only pre) by repeat constructor.
  assert (Shared : Forall shared_line pre).
  { unfold pre, local_prefix, local_tests. cbn [load class_half app].
    repeat constructor; intros; reflexivity. }
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Prefix Inst Shared Jump)
    as (j & t & _ & _ & Flow).
  destruct (local_prefix_flow rt cx _ _ _ _ fail t (flags_from hs j pc) Params Size)
    as (out & Run & _).
  unfold pre in Flow. rewrite Run in Flow.
  destruct (local_pass _ _ _ _); [reflexivity|discriminate].
Qed.

Local Lemma address_instructions obj off n al :
  Forall instruction_only (local_addresses obj off n al) /\
  Forall shared_line (local_addresses obj off n al) /\
  List.length (local_addresses obj off n al) = 2.
Proof.
  unfold local_addresses, local_address.
  destruct (_ && _); repeat constructor; intros; reflexivity.
Qed.

Definition local_ready obj off n al v :=
  local_pass off (ls_size obj) n al = true /\
  get_reg S64 RAX v = local_target obj LocalPayload off v /\
  get_reg S64 RDX v = local_target obj LocalShadow off v.

Theorem arrival_local_guard rt hs entry code s pc cx b i id obj off n r al k v :
  let guard := local_guard cx b i id off n r al in
  nm_find id (cx_locals cx) = Some obj ->
  local_parameters off n al -> (0 <= ls_size obj < 2 ^ 31)%Z ->
  placed_at code pc guard ->
  local_entry code entry pc obj off n al = true ->
  arrives rt hs entry code s k (pc+List.length guard) v ->
  local_ready obj off n al v.
Proof.
  intros guard Found Params Size Here Entry Seen.
  assert (Addresses : placed_at code (pc+17) (local_addresses obj off n al)).
  { unfold guard, local_guard in Here.
    rewrite (local_check_parts _ _ _ _ _ _ _ _ _ Found) in Here.
    replace (pc+17) with (pc+9+8) by lia.
    exact (proj2 (placed_split _ _ _ _ (proj2 (placed_split _ _ _ _ Here)))). }
  destruct (address_instructions obj off n al) as (Inst & Shared & Count).
  unfold guard in Seen. rewrite (local_guard_length _ _ _ _ _ _ _ _ _ Found) in Seen.
  replace (pc+19) with (pc+17+List.length (local_addresses obj off n al)) in Seen by lia.
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Addresses Inst Shared Seen)
    as (j & u & _ & At & Flow).
  pose proof (arrival_local_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Found Params Size Here Entry At) as Pass.
  rewrite local_address_flow in Flow by exact Pass.
  destruct (local_encodable obj off); [|discriminate].
  injection Flow as <-. split; [exact Pass|].
  unfold set_local_addresses, local_target.
  rewrite (get_set_reg_other _ _ RAX RDX) by discriminate.
  rewrite !get_set_reg_same, !wrap_wrap by reflexivity. now split.
Qed.

(** ## Agreement with the IR

    The IR uses a [[capability]] whose lower bound is the
    start of the payload. Once we identify the corresponding
    region, the machine takes the branch that [access_res]
    predicts. A successful check also covers any narrower
    operand that the validator accepted. *)

Local Open Scope Z_scope.

Theorem local_access_decision m base region extent off n r al :
  local_parameters off n al -> addr base mod al = 0 ->
  object_region base (m_regions m) = Some region -> r_end region = addr base + extent ->
  access_decision (access_res m (addr base+off) (Obj base) n r al) =
    Some (local_pass off extent n al).
Proof.
  intros Params Base Region End.
  assert (Positive : 0 < al) by (destruct Params as (_ & _ & Align); lia).
  unfold access_res, cap_access_res. rewrite Region, End.
  unfold aligned_res. rewrite Z.add_mod, Base, Z.add_0_l, Z.mod_mod by lia.
  destruct ((addr base <=? addr base+off) && (addr base+off+n <=? addr base+extent)) eqn:Bounds;
    destruct (off mod al =? 0) eqn:Aligned;
    destruct (local_pass off extent n al) eqn:Pass; try reflexivity.
  all: first [apply andb_true_iff in Bounds; rewrite !Z.leb_le in Bounds
             |apply andb_false_iff in Bounds; rewrite !Z.leb_gt in Bounds].
  all: first [apply Z.eqb_eq in Aligned|apply Z.eqb_neq in Aligned].
  all: first [apply (local_pass_spec off extent n al Params) in Pass; lia
             |rewrite (proj2 (local_pass_spec off extent n al Params) ltac:(lia)) in Pass; discriminate].
Qed.

Theorem local_guard_agrees rt hs cx b i id obj off n r al x need rest s m key region :
  let base := local_start obj LocalPayload s in
  let guard := local_guard cx b i id off n r al in
  nm_find id (cx_locals cx) = Some obj ->
  local_bounds obj (cx_size cx) -> 0 <= ls_size obj < 2 ^ 31 ->
  local_parameters off n al -> covers_operand x need n r al ->
  frame_encodable cx -> local_frame cx s ->
  addr key = base -> object_region key (m_regions m) = Some region -> r_end region = base + ls_size obj ->
  match access_res m (base+off) (Obj key) n r al with
  | Some (RVal _) =>
      exists t, run_flow rt hs guard s = Some (None,t,[]) /\
        get_reg S64 RAX t = base + off /\
        get_reg S64 RDX t = local_start obj LocalShadow s + off /\
        authorized m (Obj key) x need t /\
        run_flow rt hs (guard ++ rest) s = run_flow rt (advance hs guard) rest t
  | Some (RTrap _) => run_flow rt hs (guard ++ rest) s = None
  | _ => False
  end.
Proof.
  intros base guard Found Bounds Size Params Covers Enc Frame Lower Region End.
  pose proof (local_aligned_start _ _ LocalPayload _ _ _ _ Params Bounds Frame) as Align.
  rewrite <- Lower in End. fold base in Align. rewrite <- Lower in Align.
  pose proof (local_access_decision m key region _ _ _ r _ Params Align Region End) as Agree. rewrite Lower in Agree.
  fold base in Agree.
  destruct (access_res _ _ _ _ _ _) as [[[]| |]|] eqn:Answer; try discriminate Agree.
  - injection Agree as Passed. symmetry in Passed.
    destruct (local_accepts rt hs _ b i _ _ _ _ r _ s Found Params Size Passed
      (local_encodable_frame _ _ _ _ _ Bounds Enc Params Passed))
      as (t & Run & Payload & Shadow & _).
    rewrite (proj1 (local_target_bounds _ _ LocalPayload _ _ _ _ Params Passed Bounds Frame))
      in Payload.
    rewrite (proj1 (local_target_bounds _ _ LocalShadow _ _ _ _ Params Passed Bounds Frame))
      in Shadow.
    exists t. split; [exact Run|]. split; [exact Payload|]. split; [exact Shadow|]. split.
    + eapply authorized_operand; [exact Covers|exact Payload|exact Answer].
    + unfold guard, local_guard. now rewrite run_flow_app, Run, record_empty.
  - injection Agree as Failed. symmetry in Failed.
    exact (local_rejects _ _ _ _ _ _ _ _ _ _ _ _ _ Found Params Size Failed).
Qed.

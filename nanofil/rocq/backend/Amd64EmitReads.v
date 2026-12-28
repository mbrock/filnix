(** We connect the register validator's backward
    scan to operands in the original IR. One selected
    instruction can stand for several source
    instructions. We require that it still defines
    their data results and that all its reads are
    available before the group. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate Dominance Sites Walk Single.
From Backend Require Import Plan Regs RegsProof RegsGenKill Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitEdges Amd64EmitScope.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition data_name f n :=
  forall k, In (n,k) (temp_defs f) -> proof_class k = false.

Definition defined_by (ins : list inst) n :=
  exists i, In i ins /\ In n (map fst (inst_temp_defs i)).

Definition phi_name b n :=
  exists k pairs, In (Phi n k pairs) (b_phis b).

Definition seen f b pre n :=
  data_name f n /\ (enters_block f b n \/ phi_name b n \/ defined_by pre n).

(** The emitter may have erased a definition that
    has no remaining uses. We carry a predicate
    on the names that the selected code can still
    read, including at a jump or on another block. *)
Definition available_id (used : name -> Prop) f b tm pre (t : nat) :=
  exists n, nm_find n tm = Some t /\ used n /\ seen f b pre n.

Definition available_set used f b tm pre xs :=
  forall t, In t xs -> available_id used f b tm pre t.

Lemma typed_data md f n k :
  valid md = Some true -> In (IFunc f) md ->
  In (n,k) (temp_defs f) -> proof_class k = false -> data_name f n.
Proof.
  intros Valid Fn Known Data c Def.
  rewrite (Amd64AllocatedClasses.unique_class _ _ _ _
    (Amd64AllocatedClasses.classes_ok _ _ Valid Fn) Known Def). exact Data.
Qed.

Lemma declared_here b n j :
  declared_at b n j ->
  phi_name b n \/
  exists k i, nth_error (b_insts b) k = Some i /\ j = Z.of_nat k /\
    In n (map fst (inst_temp_defs i)).
Proof.
  intros [d Here]. unfold block_positions in Here. apply in_app_or in Here as [Phi|Inst].
  - apply in_map_iff in Phi as ([x k pairs] & Eq & Member).
    injection Eq as <- _ _. left. now exists k,pairs.
  - destruct (inst_positions_in _ _ _ _ _ _ Inst) as (k & i & At & Eq & _ & Def).
    injection Eq as Eq. right. exists k,i. split; [exact At|]. split; [lia|exact Def].
Qed.

Lemma visible_prefix f b pre rest n :
  b_insts b = pre ++ rest -> data_name f n ->
  reaches_use f b (Zlength pre) n -> seen f b pre n.
Proof.
  intros Body Data [Prior|(j & Here & Earlier)]; split; try exact Data; [now left|].
  right. destruct (declared_here _ _ _ Here) as [Phi|(k & i & At & -> & Def)]; [now left|].
  right. exists i. split; [|exact Def].
  rewrite Body, nth_error_app1 in At by (rewrite Zlength_correct in Earlier; lia).
  exact (nth_error_In _ _ At).
Qed.

Lemma visible_exit f b n :
  data_name f n -> (exists j, declared_at b n j) \/ enters_block f b n ->
  seen f b (b_insts b) n.
Proof.
  intros Data Origin. split; [exact Data|].
  destruct Origin as [[j Here]|Prior]; [right|now left].
  destruct (declared_here _ _ _ Here) as [Phi|(k & i & At & _ & Def)]; [now left|].
  right. exists i. split; [exact (nth_error_In _ _ At)|exact Def].
Qed.

Lemma before_instruction md f b pre i tail n :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) -> reachable_block f b ->
  b_insts b = pre ++ i :: tail -> In n (inst_uses i) -> data_name f n -> seen f b pre n.
Proof.
  intros Valid Fn Member Reach Body Use Data.
  exact (visible_prefix _ _ _ _ _ Body Data
    (instruction_source _ _ _ _ _ _ _ Valid Fn Member Reach Body Use)).
Qed.

Lemma before_jump md f b n :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) -> reachable_block f b ->
  In n (jump_uses (b_jump b)) -> data_name f n -> seen f b (b_insts b) n.
Proof.
  intros Valid Fn Member Reach Use Data.
  apply (visible_prefix _ _ _ [] _ (eq_sym (app_nil_r _)) Data).
  exact (jump_source _ _ _ _ Valid Fn Member Reach Use).
Qed.


(** ## Scanning selected instructions

    A definition before a read supplies its value.
    When we move a read back across a group of
    instructions that did not supply it, the same
    name witnesses the earlier demand. *)

Lemma seen_earlier f b pre group n :
  seen f b (pre ++ group) n -> ~ defined_by group n -> seen f b pre n.
Proof.
  intros [Data Where] Miss. split; [exact Data|].
  destruct Where as [Prior|[Phi|(i & Member & Def)]]; [now left|right; now left|].
  apply in_app_or in Member as [Early|Late].
  - right. right. now exists i.
  - exfalso. apply Miss. now exists i.
Qed.

Definition reads_preserved used f b tm pre ins code :=
  forall live, available_set used f b tm (pre ++ ins) live ->
    available_set used f b tm pre (insts_need (map (number_site tm) code) live).

Definition maps_group (used : name -> Prop) f b pre group ei :=
  (forall n, In n (einst_uses ei) -> used n /\ seen f b pre n) /\
  (forall n, used n -> data_name f n -> defined_by group n -> In n (einst_defs ei)).

Lemma group_reads used f b tm pre group ei :
  maps_group used f b pre group ei -> reads_preserved used f b tm pre group [ei].
Proof.
  intros [Reads Definitions] live Later t Used.
  cbn [map insts_need number_site Amd64AllocatedAfter.number_instruction ri_uses ri_defs] in Used.
  apply in_app_or in Used as [Input|Through].
  - apply numbered_names in Input as (n & Here & Number).
    exists n. split; [exact Number|now apply Reads].
  - apply live_without_list_in in Through as [Live Missing].
    destruct (Later t Live) as (n & Number & Needed & Seen). exists n. split; [exact Number|]. split; [exact Needed|].
    apply (seen_earlier _ _ _ _ _ Seen). intro Def.
    apply Missing, numbered_names. exists n. split; [|exact Number].
    exact (Definitions _ Needed (proj1 Seen) Def).
Qed.

Lemma no_reads used f b tm pre : reads_preserved used f b tm pre [] [].
Proof. unfold reads_preserved. rewrite app_nil_r. now intros. Qed.

Lemma more_reads used f b tm pre group tail ei code :
  maps_group used f b pre group ei ->
  reads_preserved used f b tm (pre ++ group) tail code ->
  reads_preserved used f b tm pre (group ++ tail) (ei :: code).
Proof.
  intros Head More live Later. rewrite app_assoc in Later.
  exact (group_reads _ _ _ tm _ _ _ Head _ (More live Later)).
Qed.

Definition reads_block (used : name -> Prop) f b tm eb :=
  (forall n, In n (ejump_uses (eb_jump eb)) -> used n /\ seen f b (b_insts b) n) /\
  reads_preserved used f b tm [] (b_insts b) (eb_insts eb).

Definition incoming_id (used : name -> Prop) f b tm (t : nat) :=
  exists n, nm_find n tm = Some t /\ used n /\ data_name f n /\ enters_block f b n.

Lemma block_input used f b pl tm eb rb t extra :
  numbers_block pl tm eb rb -> b_phis b = [] -> reads_block used f b tm eb ->
  available_set used f b tm (b_insts b) extra ->
  In t (insts_need (rb_insts rb) (rb_jump_uses rb ++ extra)) ->
  incoming_id used f b tm t.
Proof.
  intros [_ _ Body _ Jump _] Empty [Uses Read] Extra Need.
  rewrite Body, Jump in Need.
  assert (Last : available_set used f b tm (b_insts b)
    (names_to_tids tm (ejump_uses (eb_jump eb)) ++ extra)).
  { intros u Here. apply in_app_or in Here as [End|More]; [|now apply Extra].
    apply numbered_names in End as (n & Here & Number).
    exists n. split; [exact Number|now apply Uses]. }
  destruct (Read _ Last _ Need) as (n & Number & Needed & Data & Prior).
  exists n. split; [exact Number|]. split; [exact Needed|]. split; [exact Data|].
  destruct Prior as [Known|[(k & pairs & Phi)|(i & [] & _)]]; [exact Known|].
  now rewrite Empty in Phi.
Qed.

(** The fast entry saves the caller's frame pointer and checks the
    stack limit before it writes the frame. The limit belongs to the
    thread record, so the first push must leave that record intact. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines
  Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64Compiled
  Amd64File Located LocatedAllocation Gimso SelectHeap SelectRep SelectFile SelectFragment
  SelectLayout SelectMoves Amd64Xmm.
From Backend Require Amd64EmitSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition pushed s := write_at S64 (bytes s) (stack s - 8) (get_reg S64 RBP s).

(** A private shim can fill argument registers before the stack check.
    The check still uses the caller's frame, thread and memory. *)
Definition same_base s v := bytes v = bytes s /\ mapped v = mapped s /\
  get_reg S64 RSP v = get_reg S64 RSP s /\ get_reg S64 RBP v = get_reg S64 RBP s /\
  get_reg S64 RDI v = get_reg S64 RDI s.

Record opened rc s u : Prop := {
  opened_bytes : bytes u = pushed s;
  opened_map : mapped u = mapped s;
  opened_bp : get_reg S64 RBP u = stack s - 8;
  opened_sp : stack u = at_slot s (depth rc);
  opened_regs : forall r, r <> RBP -> r <> RSP -> get_reg S64 r u = get_reg S64 r s;
  opened_xmm : xmm_bits u = xmm_bits s
}.

Local Ltac simplify w :=
  unfold effective_address; cbn [bytes mapped set_bytes set_flags set_reg address_base address_displacement];
  repeat first [rewrite get_set_reg_other by congruence | rewrite get_reg_set_flags |
    rewrite get_reg_set_bytes | rewrite get_set_reg_same by easy | rewrite wrap_wrap];
  repeat match goal with
    | H : ?x = ?y |- _ => lazymatch y with
      | bytes (initial w) => rewrite H | mapped (initial w) => rewrite H
      | get_reg S64 _ (initial w) => rewrite H end end;
  fold (sp w) (thread w); change (operand_size S64) with 8;
  repeat match goal with |- context [wrap S64 ?p] =>
    rewrite (wrap_small S64 p) by (first [apply get_reg_range | apply read_at_range | lia]) end.

Section Entry.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig).

Local Ltac run w op :=
  lazymatch goal with |- fragment _ _ _ _ _ _ (Ins ?name ?z ?args :: _) ?pc _ ?u =>
    split;
    [exists (Basic op); split; [reflexivity|]; intros addr n need Touch;
      rewrite file_attempted_basic in Touch;
      first [discriminate Touch | injection Touch as <- <- <-; left; unfold FileCall.owned,stack_slack;
        match goal with H : call_machine c = initial w |- _ => rewrite H end; unfold stack,tls; simplify w;
        first [left; intuition (try discriminate; lia) | right; left; intuition (try discriminate; lia)]]|
     let h := fresh "h" in intro h; unfold file_step; cbn [local_call extra_decode helper_form is_ret];
     rewrite (audit_decode_sound rt h (Ins name z args) op u eq_refl);
     cbn [audit_step Amd64Step.step source_value binary_writes binary_value compare_size compare_flags];
     try match goal with |- context [if accessible ?sz ?p ?v then _ else _] =>
       let M := fresh "Mapped" in assert (M : accessible sz p v = true) by
         (apply all_mapped_spec; intros i Hi; change (0 <= i < 8) in Hi; simplify w;
          match goal with H : forall p, _ -> mapped (initial w) p = true |- _ => apply H; lia end);
       rewrite M; clear M end;
     cbn [advance_file next_pc resume_pc option_map]]
  end.

Local Ltac stay := exists l; split; [apply rt_refl|]; left; split; [reflexivity|].

(** The caller leaves room for one more push after the argument
    packet and return address. The callee can still exhaust the stack,
    so only the fallthrough path gets space for the frame. *)
Lemma checked_setup {functions : FileCall.table} rc w post tail pc pre : call_machine c = initial w ->
  depth rc + 8 <= sp w -> limit (initial w) - stack_slack + 8 <= sp w ->
  sp w + 8 <= size_modulus S64 -> thread w + 24 <= size_modulus S64 ->
  backing (limit (initial w) - stack_slack) w -> 0 <= depth rc -> fits_signed S32 (depth rc) = true ->
  same_base (initial w) pre ->
  (forall u, limit (initial w) < sp w - 8 - depth rc -> opened rc pre u ->
    fragment (FileCall.result functions) a c ge lo post tail (5 + pc) l u) ->
  fragment (FileCall.result functions) a c ge lo post (Amd64EmitSetup.setup_lines rc ++ tail) pc l pre.
Proof.
  intros Initial Range Room High Top [_ [Apart Map]] Positive Fits (Bytes & M & SP & BP & DI) Rest.
  unfold stack_slack in Apart,Map,Room.
  assert (Thread : 0 <= thread w < size_modulus S64) by apply get_reg_range.
  unfold Amd64EmitSetup.setup_lines,ins,ins0. cbn [app]. fold (depth rc).
  run w Push. stay. simplify w.
  run w (Ordinary (IMov S64 (SReg RSP) RBP)). stay. simplify w.
  pose proof (Amd64EmitSetup.decode_reservation _ Fits) as Decode.
  assert (File : file_decode code (ins "sub" "q" [imm (depth rc);reg "rsp"]) =
    Some (Basic (Ordinary (IBinary BSub S64 (SImm (depth rc)) RSP)))).
  { change (file_decode code (ins "sub" "q" [imm (depth rc);reg "rsp"])) with
      (option_map Basic (audit_decode (ins "sub" "q" [imm (depth rc);reg "rsp"])) ).
    now rewrite Decode. }
  split; [eexists; split; [exact File|intros p n r T; rewrite file_attempted_basic in T; discriminate]|]. intro hsub.
  unfold file_step. cbn [local_call extra_decode helper_form is_ret].
  rewrite (audit_decode_sound rt hsub _ _ _ Decode). cbn [audit_step Amd64Step.step source_value
    binary_writes binary_value advance_file next_pc resume_pc option_map]. stay. simplify w.
  let op := eval vm_compute in (audit_decode (ins "cmp" "q" [reg "rsp";mem thread_stack_limit "rdi"])) in
  lazymatch op with Some ?base => run w base end. stay. simplify w.
  run w Overflow.
  match goal with |- context [if ?condition then _ else _] => destruct condition eqn:Safe end.
  { exact I. }
  stay. apply Rest.
  { unfold condition_holds in Safe. erewrite flags_set_flags_defined in Safe by reflexivity.
    rewrite Z.add_0_r, read_write_at_apart in Safe by (cbn; lia).
    apply Bool.negb_false_iff, Z.ltb_lt in Safe. exact Safe. }
  constructor; try reflexivity; unfold pushed,at_slot,stack; intros; simplify w; try reflexivity; lia.
Qed.

Lemma setup {functions : FileCall.table} rc bounds w post tail pc pre : call_machine c = initial w -> caller bounds w ->
  stack_depth bounds = depth rc + 8 + 16 -> 0 <= depth rc -> fits_signed S32 (depth rc) = true ->
  same_base (initial w) pre ->
  (forall u, opened rc pre u -> fragment (FileCall.result functions) a c ge lo post tail (5 + pc) l u) ->
  fragment (FileCall.result functions) a c ge lo post (Amd64EmitSetup.setup_lines rc ++ tail) pc l pre.
Proof.
  intros Initial (Layout & _ & Room & Map) Size Positive Fits Base Rest.
  pose proof (call_extent _ _ Layout). eapply checked_setup; try eassumption;
    [lia|unfold stack_slack; lia|exact (call_top _ _ Layout)|exact (call_thread_top _ _ Layout)|auto].
Qed.
End Entry.

(** ## The incoming words

    The allocator saves registers with stores, not pushes. It can
    then use those registers for arguments. We calculate the register
    and byte updates in order, so a later write to a shared slot
    supersedes the earlier one. *)

Definition area rc s p n := at_slot s (depth rc) <= p /\ p + n <= stack s.

Definition writable rc s p := area rc s p 8 \/ p = tls s + 16.

Definition readable rc c p n := let s := call_machine c in
  area rc s p n \/ (p = tls s + 16 /\ n = 8) \/
  exists i, In (LocStack i) (inputs (call_function c)) /\ p = stack s + 8 + 8*i /\ n <= 8.

(** The shape records only the updates that follow the stack test.
    The decoder checks each spelling. The proof below supplies all
    permissions, mapping checks and instruction steps. *)
Inductive installs (rt : linkage) (rc : rctx) (c : function_call) (done : machine -> Prop)
    : list line -> machine -> Prop :=
| installed u : done u -> installs rt rc c done [] u
| copy_in u suf args z src dst tail :
    audit_decode (ins "mov" suf args) = Some (Ordinary (IMov z (SReg src) dst)) ->
    installs rt rc c done tail (set_reg z dst (get_reg z src u) u) ->
    installs rt rc c done (ins "mov" suf args :: tail) u
| read_in u suf args z addr dst tail :
    audit_decode (ins "mov" suf args) = Some (Ordinary (ILoad z addr dst)) ->
    readable rc c (effective_address addr u) (operand_size z) ->
    installs rt rc c done tail (set_reg z dst (read_at z (bytes u) (effective_address addr u)) u) ->
    installs rt rc c done (ins "mov" suf args :: tail) u
| save_in u args src addr tail :
    audit_decode (ins "mov" "q" args) = Some (Ordinary (IStore S64 src addr)) ->
    writable rc (call_machine c) (effective_address addr u) ->
    installs rt rc c done tail (set_bytes (write_at S64 (bytes u) (effective_address addr u) (get_reg S64 src u)) u) ->
    installs rt rc c done (ins "mov" "q" args :: tail) u
| link_in u args addr tail :
    audit_decode (ins "lea" "q" args) = Some (Lea addr RAX) ->
    installs rt rc c done tail (set_reg S64 RAX (effective_address addr u) u) ->
    installs rt rc c done (ins "lea" "q" args :: tail) u
| origin_in u args name p tail :
    audit_decode (ins "lea" "q" args) = Some (Rip name RAX) -> symbol_address rt name = Some p ->
    installs rt rc c done tail (set_reg S64 RAX p u) ->
    installs rt rc c done (ins "lea" "q" args :: tail) u
| zero_in u tail :
    (forall h, installs rt rc c done tail (set_flags h (binary_flags BXor S32 (get_reg S32 RAX u)
      (get_reg S32 RAX u)) (set_reg S32 RAX 0 u))) ->
    installs rt rc c done (ins "xor" "l" [reg "eax";reg "eax"] :: tail) u
| lane_in u op args z src tail :
    (forall code, file_decode code (ins0 op args) = Some (Extra (Scalar (FromXmm z src RAX)))) ->
    installs rt rc c done tail (set_reg z RAX (xmm_bits u src) u) ->
    installs rt rc c done (ins0 op args :: tail) u.

(** A caller from outside the module supplies enough stack at entry.
    A local caller supplies the mapping, but only a successful limit
    check tells us that the callee can use the whole frame. *)
Definition frame_space T bound w := placed_call T bound w /\
  limit (initial w) < sp w - stack_depth bound + 16 /\
  backing (limit (initial w) - stack_slack) w.

Lemma caller_space {T} bound w : caller_for T (fun _ _ => True) bound w -> frame_space T bound w.
Proof. intros (Layout & _ & Space). now split. Qed.

(** The callee must be able to read the arguments that did not fit
    in registers. Each word occupies eight mapped bytes outside the
    callee's frame and the thread record. *)
Definition entry_inputs f s := forall i, In (LocStack i) (inputs f) ->
  let p := stack s + 8 + 8*i in 0 <= i /\ p+8 <= size_modulus S64 /\
  forall x, p <= x < p+8 -> mapped s x = true /\ ~ reserved s x.

Lemma outer_inputs f w : stack_inputs f w -> entry_inputs f (initial w).
Proof.
  intros All i At. destruct (All i At) as (Lo & Hi & Read).
  split; [exact Lo|]. split; [exact Hi|]. intros x Inside. now destruct (Read x Inside) as [? [? _]].
Qed.

Lemma admitted_inputs f w K : FileCall.stack_inputs_for f w K -> entry_inputs f (initial w).
Proof.
  intros All i At. destruct (All i At) as (Lo & Hi & Read).
  split; [exact Lo|]. split; [exact Hi|]. intros x Inside. now destruct (Read x Inside) as [? [? _]].
Qed.

Section Transfers.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig)
  (w : world) (rc : rctx) (bound : call_bounds).
Let s := call_machine c.
Hypothesis Initial : s = initial w.
Context {table : FileCall.table}.
Hypothesis Call : frame_space table bound w.
Hypothesis Size : stack_depth bound = depth rc + 8 + 16.
Hypothesis Inputs : entry_inputs (call_function c) (initial w).

Lemma transfer_access u z p r : mapped u = mapped s ->
  (match r with Read => readable rc c p (operand_size z) | Write => z = S64 /\ writable rc s p end) ->
  FileCall.owned c (lc_mem l) u p (operand_size z) r /\ accessible z p u = true.
Proof.
  intros Map Allowed. destruct Call as (_ & Room & _ & _ & Back). unfold stack_slack in Back.
  rewrite Size in Room. unfold accessible. rewrite Map,Initial.
  unfold FileCall.owned,stack_slack. fold s. unfold readable,writable,area,at_slot in Allowed. fold s in Allowed.
  rewrite Initial in Allowed |- *. unfold stack,tls in Allowed |- *. fold (sp w) (thread w) in Allowed |- *.
  destruct r.
  - destruct Allowed as [H|[[-> N]|(i & Inp & -> & N)]].
    + split; [left; intuition (try discriminate; lia)|]. apply all_mapped_spec. intros i R. apply Back.
      unfold operand_size in H. lia.
    + split; [right; left; intuition (try discriminate; lia)|]. apply all_mapped_spec. intros i R. apply Back.
      unfold operand_size in N. lia.
    + split; [right; right; left; split; [reflexivity|exists i; split; [exact Inp|lia]]|].
      apply all_mapped_spec. intros j R. destruct (Inputs i Inp) as (_ & _ & Word).
      apply Word. unfold operand_size in N. unfold stack,sp. lia.
  - destruct Allowed as [-> [H| ->]]; change (operand_size S64) with 8;
      split; [left; intuition lia| |right; left; intuition lia|]; apply all_mapped_spec; intros i R;
      change (0 <= i < 8) in R; apply Back; lia.
Qed.


Local Ltac stay := exists l; split; [apply rt_refl|]; left; split; [reflexivity|].

Lemma incoming_steps {functions : FileCall.table} done lines u (post : option target -> lconfig -> machine -> Prop) pc : installs rt rc c done lines u -> mapped u = mapped s ->
  (forall v, done v -> mapped v = mapped s -> post None l v) -> fragment (FileCall.result functions) a c ge lo post lines pc l u.
Proof.
  intros Steps. revert pc. induction Steps; intros pc Keep End.
  - now apply End.
  - destruct (decoded_move a c lo l u (set_reg z dst (get_reg z src u) u) "mov" suf args _ (or_introl eq_refl) H
      ltac:(intros; discriminate) (fun _ => eq_refl)) as (op & z' & xs & Eq & Safe & Step).
    injection Eq as <- <- <-. split; [exact Safe|]. intro h. rewrite Step. stay. apply IHSteps; [exact Keep|exact End].
  - destruct (transfer_access u z _ Read Keep H0) as [Own Mapped].
    destruct (decoded_move a c lo l u (set_reg z dst (read_at z (bytes u) (effective_address addr u)) u)
      "mov" suf args _ (or_introl eq_refl) H
      ltac:(intros p n r E; injection E as <- <- <-; exact Own)
      ltac:(intro h; cbn [Amd64Step.step]; now rewrite Mapped)) as (op & z' & xs & Eq & Safe & Step).
    injection Eq as <- <- <-. split; [exact Safe|]. intro h. rewrite Step. stay. apply IHSteps; [exact Keep|exact End].
  - destruct (transfer_access u S64 _ Write Keep (conj eq_refl H0)) as [Own Mapped].
    destruct (decoded_move a c lo l u (set_bytes (write_at S64 (bytes u) (effective_address addr u) (get_reg S64 src u)) u)
      "mov" "q" args _ (or_introl eq_refl) H
      ltac:(intros p n r E; injection E as <- <- <-; exact Own)
      ltac:(intro h; cbn [Amd64Step.step]; now rewrite Mapped)) as (op & z' & xs & Eq & Safe & Step).
    injection Eq as <- <- <-. split; [exact Safe|]. intro h. rewrite Step. stay.
    apply IHSteps; [exact Keep|exact End].
  - split.
    + exists (Basic (Lea addr RAX)). split.
      { unfold file_decode. rewrite (audited_lea_excludes_extra _ _ H). cbn [ins local_call helper_form]. now rewrite H. }
      intros p n r T. rewrite file_attempted_basic in T. discriminate.
    + intro h. unfold file_step. rewrite (audited_lea_excludes_extra _ _ H). cbn [ins local_call helper_form is_ret].
      rewrite (audit_decode_sound rt h _ _ _ H). cbn [audit_step advance_file next_pc resume_pc option_map].
      stay. apply IHSteps; [exact Keep|exact End].
  - split.
    + exists (Basic (Rip name RAX)). split.
      { unfold file_decode. rewrite (audited_lea_excludes_extra _ _ H). cbn [ins local_call helper_form]. now rewrite H. }
      intros q n r T. rewrite file_attempted_basic in T. discriminate.
    + intro h. unfold file_step. rewrite (audited_lea_excludes_extra _ _ H). cbn [ins local_call helper_form is_ret].
      rewrite (audit_decode_sound rt h _ _ _ H). cbn [audit_step]. rewrite H0.
      cbn [advance_file next_pc resume_pc option_map]. stay. apply IHSteps; [exact Keep|exact End].
  - split.
    + exists (Basic (Ordinary (IBinary BXor S32 (SReg RAX) RAX))). split; [reflexivity|].
      intros p n r T. rewrite file_attempted_basic in T. discriminate.
    + intro h. unfold file_step. cbn [ins local_call extra_decode helper_form is_ret].
      rewrite (audit_decode_sound rt h (ins "xor" "l" [reg "eax";reg "eax"])
        (Ordinary (IBinary BXor S32 (SReg RAX) RAX)) u eq_refl).
      cbn [audit_step Amd64Step.step source_value binary_writes binary_value advance_file next_pc resume_pc option_map].
      rewrite Z.lxor_nilpotent. stay. apply (H0 h); [exact Keep|exact End].
  - split.
    + exists (Extra (Scalar (FromXmm z src RAX))). split; [apply H|]. intros p n r T. discriminate.
    + intro h. rewrite (proj1 (scalar_progress a h pc _ _ u (H _))). stay.
      apply IHSteps; [exact Keep|exact End].
Qed.
End Transfers.

(** ## The first block

    A move to a W register clears the high half, but a direct spill
    saves all 64 bits. Both homes represent the same low 32 bits that
    the caller supplies in [arguments]. *)

(** This condition concerns the offsets of saved words alone. The
    frame link and the origin occupy separate eight-byte words. *)
Definition saved_layout rc s := forall p x, saved rc s p x ->
  (at_slot s (depth rc) <= p /\ p + 8 <= stack s + 8 \/ p = tls s + 16) /\
  (rc_framed rc = true -> p + 8 <= at_slot s (cx_base (rc_cx rc)) + 8 \/
    at_slot s (cx_base (rc_cx rc)) + 16 <= p).

Definition entry_state f st b cs m fuel :=
  mkLConfig (mkLFrame f st (map (fun xs => (fst xs,None)) (local_objects f)) None (Enter (b_label b) None)) cs m fuel.

(** A callee may write the thread link even when it has no stack
    arguments. All other writes stay below the return address. *)
Definition untouched s v := forall p, p < limit s - stack_slack \/ stack s <= p -> p < tls s + 16 \/ tls s + 24 <= p ->
  bytes v p = bytes s p.

Lemma preserve_caller rt rc c done lines u : installs rt rc c done lines u ->
  let s := call_machine c in limit s - stack_slack <= at_slot s (depth rc) -> untouched s u ->
  installs rt rc c (fun v => done v /\ untouched s v) lines u.
Proof.
  intros Steps. induction Steps; intros s Low Keep.
  - constructor; auto.
  - eapply copy_in; [exact H|now apply IHSteps].
  - eapply read_in; [exact H|exact H0|now apply IHSteps].
  - eapply save_in; [exact H|exact H0|]. apply IHSteps; [exact Low|]. intros p High Apart.
    transitivity (bytes u p); [apply write_bytes_outside|exact (Keep p High Apart)].
    unfold writable, area in *. unfold s in *. cbn. lia.
  - eapply link_in; [exact H|now apply IHSteps].
  - eapply origin_in; [exact H|exact H0|now apply IHSteps].
  - apply zero_in. intro h. now apply H0.
  - eapply lane_in; [exact H|now apply IHSteps].
Qed.

(** The shape proof checks the destinations of the actual emitted
    moves. It needs no permission, heap preservation or processor
    progress premise. The initial store must also load the parameters. *)
Definition origin_set rt f rc s v := rc_framed rc = true ->
  symbol_address rt (origin_label (name_text (fn_name f)) "c") =
    Some (read_at S64 (bytes v) (frame_link rc s + 8)).

Theorem prologue {functions : FileCall.table} md c {rt outputs} (a : addresses rt (output_lines outputs)) ge index f pl rc b bs
    st cs fuel pc tail bound pre w (installed : machine -> Prop) :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let s := call_machine c in
  let l := entry_state f st b cs (call_memory c) fuel in
  s = initial w -> entry_inputs (call_function c) (initial w) ->
  depth rc + 8 <= sp w -> limit (initial w) - stack_slack + 8 <= sp w ->
  sp w + 8 <= size_modulus S64 -> thread w + 24 <= size_modulus S64 ->
  backing (limit (initial w) - stack_slack) w ->
  (limit (initial w) < sp w - 8 - depth rc -> placed_call functions bound w) ->
  Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> listing outputs index f pl rc -> fn_blocks f = b :: bs ->
  stack_depth bound = depth rc + 8 + 16 -> 0 <= depth rc -> fits_signed S32 (depth rc) = true ->
  same_base s pre ->
  rentry_lines rc (entry_plan f pl) = Amd64EmitSetup.setup_lines rc ++ tail ->
  (forall u, placed_call functions bound w -> opened rc pre u ->
    installs rt rc c (fun v => origin_set rt f rc s v /\ frame rc s v /\ homes (lo_place lo f) rc s st v /\
      installed v) tail u) ->
  let end_pc := List.length (head outputs index f pl rc) in
  nth_error (output_lines outputs) end_pc = Some (label (target_name rc b)) /\
  position outputs index f pl rc (lf_at (lc_frame l)) (S end_pc) [] /\
  fragment (FileCall.result functions) a c ge lo (fun dst next v => dst = None /\ next = l /\ mapped v = mapped s /\ untouched s v /\
    origin_set rt f rc s v /\ active md s l v /\ installed v /\ frame_space functions bound w)
    (rentry_lines rc (entry_plan f pl)) pc l pre.
Proof.
  intros sy lo s l Machine Inputs Range PushRoom Top Thread Back Place
    Plan Context Listing Blocks Size Pos Fits Base Lines Moves end_pc.
  destruct (prologue_end outputs index f pl rc Listing (lower_aligned sy f pl Plan) b bs Blocks)
    as [Label Point]. split; [exact Label|]. split; [exact Point|].
  rewrite Lines, Machine.
  apply (checked_setup a c ge lo l rc w _ _ pc pre Machine Range PushRoom Top Thread Back Pos Fits ltac:(now rewrite <- Machine)).
  intros u Room Open. specialize (Place Room). specialize (Moves u Place Open).
  assert (Space : frame_space functions bound w) by (split; [exact Place|split; [lia|exact Back]]).
  destruct Base as (Bytes & MapPre & SP & BP & DI).
  assert (Push : bytes u = pushed s) by (rewrite (opened_bytes _ _ _ Open); unfold pushed,stack; now rewrite Bytes,SP,BP).
  assert (Mapped : mapped u = mapped s) by now rewrite (opened_map _ _ _ Open),MapPre.
  assert (Low : limit s - stack_slack <= at_slot s (depth rc)).
  { rewrite Machine. unfold at_slot,stack,stack_slack. fold (sp w). lia. }
  assert (Keep : untouched s u).
  { intros p High _. rewrite Push. unfold pushed. apply write_bytes_outside. cbn. unfold at_slot in Low. lia. }
  apply preserve_caller in Moves; [|exact Low|exact Keep].
  apply (incoming_steps a c ge lo l w rc bound Machine Space Size Inputs _ _ _ _ _ Moves).
  - exact Mapped.
  - intros v [[Origin [Frame [Homes Bits]]] Private] Map. split; [reflexivity|]. split; [reflexivity|]. split; [exact (eq_trans Map (f_equal mapped Machine))|].
    try rewrite <- Machine.
    split; [exact Private|]. split; [exact Origin|]. split; [|now split]. exists pl,rc. split; [exact Plan|]. split; [exact Context|].
    constructor; assumption.
Qed.

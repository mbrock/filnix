(** We explain a machine operand relative to the
    payload that the allocator returned. Its offset is
    independent of the register used to return the
    header. In particular, we make no claim about the
    value of [%rax] on entry to the procedure. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate Runtime.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64NativeHeap
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditCheck
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64AuditEffectProof
  Amd64AuditPermit Amd64AuditAlloc Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocCall Amd64AuditAllocStep Amd64CursorRules Amd64AllocCursor.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The statement on the report

    We count the program counter in the entire
    assembly file. The block and instruction indices
    refer to the final IR. All indices start at zero. *)

Record allocation_site := AllocationSite {
  site_item : nat;
  site_block : nat;
  site_instruction : nat;
  site_entry : string;
  site_pc : nat;
  site_operand : gpr;
  site_delta : Z;
  site_width : Z;
  site_need : rights;
  site_alignment : Z
}.

Definition site_address s := mkAddress (site_operand s) 0.

Definition site_opcode s op :=
  match touches op with
  | Operand addr n need =>
      match area_of addr with
      | Payload =>
          gpr_eqb (address_base addr) (site_operand s) && (address_displacement addr =? 0) &&
          (n =? site_width s) && rights_eqb need (site_need s) &&
          (alignment_of op =? site_alignment s)
      | _ => false
      end
  | _ => false
  end.

Definition site_claim s :=
  Span RAX (Origin RAX (site_delta s)) (site_width s) (site_need s) (site_alignment s).

Definition site_row s row :=
  let k := allocation_facts row in
  has_result row &&
  has_origin (Origin RAX (site_delta s)) (known_reg (words k) (site_operand s)) &&
  knows (claims k) (site_claim s).

Definition site_test code table pc s :=
  match nth_error code pc, nth_error table pc with
  | Some l,Some (Some row) =>
      match audit_decode l with
      | Some op => site_opcode s op && site_row s row
      | None => false
      end
  | _,_ => false
  end.

Lemma site_opcode_sound s op :
  site_opcode s op = true ->
  touches op = Operand (site_address s) (site_width s) (site_need s) /\
  area_of (site_address s) = Payload /\ alignment_of op = site_alignment s.
Proof.
  unfold site_opcode. destruct (touches op) as [|[r d] n need| | |]; try discriminate.
  unfold site_address. destruct (area_of _) eqn:Area; try discriminate.
  cbn [address_base address_displacement]. rewrite !andb_true_iff, gpr_eqb_eq, !Z.eqb_eq.
  intros [[[[-> ->] ->] Match] Align].
  assert (need = site_need s) by (destruct need, (site_need s); now auto).
  now subst need.
Qed.

(** ## The object behind the address

    A successful allocation maps every payload byte.
    The enlarged world retains this mapping on later
    visits. A saved range gives both the permission
    and the bounds within this particular object. *)

Definition site_event rt hs entry code a w tick v s :=
  let p := effective_address (site_address s) v in
  exists e, allocation_occurred rt hs entry code a w tick e /\
    p = raw_address (allocation_base e) (site_delta s) /\
    allocated_access w e p (site_width s) (site_need s) (site_alignment s) /\
    forall x, p <= x < p + site_width s -> mapped v x = true.

Lemma allocated_bounds w e p n need alignment :
  access_res (enlarged_heap w e) p (Obj (allocation_id w e)) n need alignment = Some ok ->
  allocated_access w e p n need alignment.
Proof.
  intro Grant. split; [|split; [|exact Grant]].
  all: unfold access_res, cap_access_res in Grant; rewrite enlarged_new in Grant;
    destruct ((_ <=? _) && (_ <=? _)) eqn:Inside; try discriminate;
    rewrite andb_true_iff, !Z.leb_le in Inside; tauto.
Qed.

Lemma site_row_sound rt hs entry code a w tick row v s :
  allocation_holds rt hs entry code a w tick row v ->
  site_row s row = true -> site_event rt hs entry code a w tick v s.
Proof.
  intros ([e|] & Used & Past & Holds) Test.
  all: unfold site_row in Test; cbv zeta in Test; rewrite Used in Test, Holds.
  2: discriminate.
  rewrite !andb_true_iff, has_origin_eq, knows_spec in Test.
  destruct Test as ((_ & Current) & Range).
  destruct Holds as (Safe & Reg & _ & All). rewrite Forall_forall in All.
  pose proof (proj1 (proj2 Past)) as Done.
  destruct (All _ Range) as (_ & _ & _ & _ & Grant).
  assert (Address : effective_address (site_address s) v =
    word_of (initial (enlarged_world w e)) (Origin RAX (site_delta s))).
  { unfold effective_address, site_address. cbn [address_base address_displacement].
    rewrite Z.add_0_r, (holds_reg _ _ _ Reg _ _ Current).
    apply wrap_small. apply word_of_range. }
  exists e. split; [exact Past|]. split.
  - rewrite Address. change (raw_address (root_word (enlarged_world w e) RAX) (site_delta s) =
      raw_address (allocation_base e) (site_delta s)).
    now rewrite (enlarged_result _ _ _ Done).
  - change (access_res (enlarged_heap w e)
      (word_of (initial (enlarged_world w e)) (Origin RAX (site_delta s)))
      (Obj (allocation_id w e)) (site_width s) (site_need s) (site_alignment s) = Some ok) in Grant.
    rewrite <- Address in Grant. apply allocated_bounds in Grant.
    split; [exact Grant|]. intros x Inside.
    destruct Grant as [Low [High _]].
    rewrite (proj1 (keep_headers _ _ _ _ Safe)).
    exact (proj1 (alloc_zero _ _ _ Done x ltac:(lia))).
Qed.

(** The instruction itself identifies the operand.
    The control table identifies its origin on every
    visit, independently of any choice of flags. *)

Definition site_shape code pc s :=
  exists l op, nth_error code pc = Some l /\ audit_decode l = Some op /\
    touches op = Operand (site_address s) (site_width s) (site_need s) /\
    area_of (site_address s) = Payload /\ alignment_of op = site_alignment s.

Definition site_visits a entry code pc s :=
  forall w rt hs, well_placed a w -> poll_contract a w rt -> allocation_contract a w rt ->
  forall tick v, arrives rt hs entry code (initial w) tick pc v ->
    site_event rt hs entry code a w tick v s.

Theorem site_test_sound rules a code entry cx table pc s :
  Forall rule_ok rules -> ~ In RAX (root_registers a) ->
  result_table rules a code entry cx table = true ->
  site_test code table pc s = true ->
  site_shape code pc s /\ site_visits a entry code pc s.
Proof.
  intros Rules Free Table. unfold site_test.
  destruct (nth_error code pc) as [l|] eqn:Here; [|discriminate].
  destruct (nth_error table pc) as [[row|]|] eqn:At; try discriminate.
  destruct (audit_decode l) as [op|] eqn:Decode; [|discriminate].
  rewrite andb_true_iff. intros [Shape Test]. split.
  - exists l,op. exact (conj Here (conj Decode (site_opcode_sound _ _ Shape))).
  - intros w rt hs Layout Poll Handler tick v Seen.
    destruct (result_reached _ _ _ _ _ _ _ _ _ Layout Poll Handler Free Rules Table _ _ _ Seen)
      as (k & Slot & Holds & _).
    rewrite At in Slot. injection Slot as ->. exact (site_row_sound _ _ _ _ _ _ _ _ _ _ Holds Test).
Qed.

Corollary site_effect code pc s rt h l v act t :
  site_shape code pc s -> nth_error code pc = Some l ->
  procedure_step rt h l v = Some (act,t) ->
  operand_effect v t (site_address s) (site_width s) (site_need s).
Proof.
  intros (line & op & Here & Decode & Touch & _) At Step.
  rewrite At in Here. injection Here as <-.
  rewrite (audit_decode_sound rt h _ _ _ Decode) in Step.
  pose proof (audit_effect _ _ _ _ _ _ Step) as Effect.
  unfold instruction_effect in Effect. now rewrite Touch in Effect.
Qed.

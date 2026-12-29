(** We prove that a register name cannot disguise an
    extra payload access. When the ABI checker calls an
    operand a stack, thread or header access, its actual
    address range lies inside that area. This lets a
    second checker reason just about the payload operations. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditDecode Amd64AuditRegisters Amd64AuditEffect
  Amd64AuditAccess Amd64AuditPermit Amd64AuditCheck Amd64AuditControl
  Amd64AuditGuard Amd64AuditSpans Amd64AuditDirect Amd64AuditFindGuard
  Amd64AuditRun Amd64AuditABI Amd64AuditABIRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition in_area a w zone p width need al :=
  match zone with
  | Frame =>
      sp w - stack_depth a <= p /\ p + width <= sp w + 8 /\
      (need = Write -> p + width <= sp w)
  | Thread =>
      thread w <= p /\ p + width <= thread w + 24 /\
      (need = Write -> p = thread w + 16 /\ width = 8)
  | Header =>
      need = Read /\ exists root reg,
        In root (root_registers a) /\
        object_region (root_id w root) (m_regions (objects w)) = Some reg /\
        root_word w root - 16 <= p /\ p + width <= root_word w root
  | Payload => admitted_payload a w p width need al
  end.

(** ## Recovering the physical region

    The origin of an address points back to an input
    register and a displacement. We check the displacement
    against that region before removing the machine's
    modular arithmetic. *)

Lemma frame_bounds a w d n need stack :
  well_placed a w -> allow_frame a d n need = Some stack ->
  in_area a w Frame (word_of (initial w) (Origin RSP d)) n need 1.
Proof.
  intros Layout Test. unfold allow_frame in Test.
  destruct ((_ <=? _) && (0 <? n)) eqn:OK; [|discriminate].
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in OK.
  pose proof (stack_extent _ _ Layout). pose proof (stack_top _ _ Layout).
  change (word_of _ _) with (wrap S64 (sp w + d)).
  destruct need; destruct (d+n <=? _) eqn:Limit; try discriminate.
  all: apply Z.leb_le in Limit; rewrite wrap_small by lia; cbn [in_area];
    repeat split; intros; try discriminate; lia.
Qed.

Lemma thread_bounds a w d n need :
  well_placed a w -> allow_thread d n need = true ->
  in_area a w Thread (word_of (initial w) (Origin RDI d)) n need 1.
Proof.
  intros Layout Test. pose proof (thread_top _ _ Layout).
  assert (0 <= thread w) by apply get_reg_range.
  change (word_of _ _) with (wrap S64 (thread w + d)).
  destruct need; cbn [allow_thread] in Test;
    rewrite !andb_true_iff, ?Z.leb_le, ?Z.ltb_lt, ?Z.eqb_eq in Test.
  all: rewrite wrap_small by lia; cbn [in_area]; repeat split; intros; try discriminate; lia.
Qed.

Lemma origin_area a w k zone start n need al stack :
  well_placed a w -> Forall (claim_holds a w) (claims k) ->
  allow_origin a k zone start n need al = Some stack ->
  in_area a w zone (word_of (initial w) start) n need al.
Proof.
  intros Layout Claims Test. destruct start as [r d], zone; cbn [allow_origin] in Test.
  - destruct (gpr_eqb r RSP) eqn:Base; [|discriminate].
    apply gpr_eqb_eq in Base as ->. exact (frame_bounds _ _ _ _ _ _ Layout Test).
  - destruct (gpr_eqb r RDI && _) eqn:Field; [|discriminate].
    rewrite andb_true_iff, gpr_eqb_eq in Field. destruct Field as [-> Field].
    exact (thread_bounds _ _ _ _ _ Layout Field).
  - destruct (allow_header k r d n need) eqn:Head; [|discriminate].
    destruct need; [|discriminate].
    cbn [allow_header] in Head. rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt in Head.
    destruct Head as (((Known & Lo) & Pos) & Hi).
    destruct (known_root_sound _ _ _ _ Layout Claims Known) as [Root [reg Obj]].
    pose proof (header_bounds _ _ _ _ Layout Obj) as Range.
    assert (size_modulus S64 = 2 ^ 64) by reflexivity.
    change (word_of _ _) with (wrap S64 (root_word w r + d)).
    pose proof (root_address _ _ _ Layout Root).
    rewrite wrap_small by lia. split; [reflexivity|]. exists r,reg.
    split; [exact Root|]. split; [exact Obj|]. lia.
  - exact (proj1 (proj2 (origin_permitted _ _ _ Payload (Origin r d) n need al stack
      Layout Claims Test)) eq_refl).
Qed.

(** ## Two ways to authorize an operand

    A table can supply an origin or use the guard just
    before an access. The second rule always takes the
    address through the payload register [%rax]. *)

Lemma direct_is_payload a code pc cx k op addr n need :
  touches op = Operand addr n need ->
  direct_check a code pc cx k op = true -> area_of addr = Payload.
Proof.
  intro Touch. unfold direct_check. rewrite Touch.
  destruct (known_reg _ _) as [[root delta]|]; [|discriminate].
  destruct (_ && _); [|discriminate].
  destruct (find_guard _ _ _) as [g|]; [|discriminate].
  unfold contains_operand. destruct (test_side g); [discriminate|].
  rewrite !andb_true_iff, gpr_eqb_eq.
  intros [[[[[[[Base _] _] _] _] _] _] _]. unfold area_of. now rewrite Base.
Qed.

Lemma permission_area a w rt hs entry code tick pc v cx k op stack addr n need :
  well_placed a w ->
  arrives rt hs entry code (initial w) tick pc v -> holds_all a w k v ->
  check_permission a code pc cx k op = Some stack ->
  touches op = Operand addr n need ->
  in_area a w (area_of addr) (effective_address addr v) n need (alignment_of op).
Proof.
  intros Layout Seen Known Checked Touch. unfold check_permission in Checked.
  destruct (permission a k op) as [slot|] eqn:Test.
  - unfold permission in Test. destruct (convention k op); [|discriminate].
    rewrite Touch in Test. unfold check_operand in Test.
    destruct (address_origin _ _) as [start|] eqn:At; [|discriminate].
    destruct Known as (_ & Origins & _ & Claims).
    rewrite (address_origin_sound _ _ _ _ _ Origins At).
    exact (origin_area _ _ _ _ _ _ _ _ _ Layout Claims Test).
  - destruct (immediate_permission _ _ _ _ _ _) eqn:Immediate; [|discriminate].
    unfold immediate_permission in Immediate.
    apply andb_true_iff in Immediate as [Convention Direct].
    pose proof (direct_is_payload _ _ _ _ _ _ _ _ _ Touch Direct) as Area.
    destruct (direct_permission _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen Known Convention Direct)
      as [_ Permit].
    rewrite Touch in Permit. rewrite Area.
    exact (proj1 (proj2 Permit) Area).
Qed.

Definition area_safe a code entry :=
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall tick pc v name suffix args op addr n need,
    arrives rt hs entry code (initial w) tick pc v ->
    nth_error code pc = Some (Ins name suffix args) ->
    audit_decode (Ins name suffix args) = Some op ->
    touches op = Operand addr n need ->
    in_area a w (area_of addr) (effective_address addr v) n need (alignment_of op).

Theorem abi_table_areas a code entry cx table :
  abi_table a code entry cx table = true -> area_safe a code entry.
Proof.
  intros Checked w rt hs Layout Poll tick pc v name suffix args op addr n need
    Seen At Decode Touch.
  pose proof (with_saves_preserves _ _ _ _ _ _ _ Layout
    (edge_safe a w rt hs entry code cx Layout Poll)) as Edges.
  destruct (control_instruction rt hs entry code (initial w) starts weaker
    (abi_transfer a code cx) table (holds_all a w) Checked
    (starts_sound a w) (weaker_sound a w) Edges tick pc v name suffix args Seen At)
    as (pre & found & post & _ & Known & Got & Step & _).
  rewrite Decode in Got. injection Got as <-.
  destruct (with_saves_inv _ _ _ _ _ Step) as (_ & next & Transfer & _).
  unfold audit_transfer in Transfer.
  destruct (check_permission _ _ _ _ _ _) as [slot|] eqn:Permit; [|discriminate].
  pose proof (learn_sound _ _ _ _ _ _ _ _ _ cx _ Layout Seen Known) as Learned.
  exact (permission_area _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen Learned Permit Touch).
Qed.

(** ## The converse for object bytes

    An operand that overlaps even one byte of any object
    must use the payload rule. That rule supplies a live
    capability for the entire operand. *)

Definition payload_cell w x :=
  exists b obj, object_region b (m_regions (objects w)) = Some obj /\
    Values.addr b <= x < r_end obj.

Lemma payload_area a w zone p width need al x :
  well_placed a w -> in_area a w zone p width need al ->
  payload_cell w x -> p <= x < p + width ->
  zone = Payload /\ admitted_payload a w p width need al.
Proof.
  intros Layout Placed (b & obj & Found & Bounds) Overlap.
  destruct zone.
  - destruct Placed as [Lo [Hi _]]. pose proof (frames_apart _ _ Layout b obj Found). lia.
  - destruct Placed as [Lo [Hi _]]. pose proof (threads_apart _ _ Layout b obj Found). lia.
  - destruct Placed as (_ & r & reg & Root & Obj & Lo & Hi).
    pose proof (root_address _ _ _ Layout Root).
    destruct (Values.oid_eqb b (root_id w r)) eqn:Eq.
    { apply Values.oid_eqb_eq in Eq. subst b. lia. }
    apply Values.oid_eqb_neq in Eq as Other.
    pose proof (objects_apart _ _ Layout b obj _ reg Found Obj Other). lia.
  - exact (conj eq_refl Placed).
Qed.

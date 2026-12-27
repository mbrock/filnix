(** Fil-C keeps an address and its [[capability]] in separate slots.
    The emitted code reloads the pair, checks it, then uses the address
    without an intervening call. A failed check must skip that last
    step, even when the address points to unmapped memory.

    We start with the IR's memory and a machine that holds the object's
    header and data. We derive which bytes the processor can touch
    from the check's verdict. The same argument applies when the
    [[validator]] lets the compiler omit one comparison. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Ops Runtime Identity Validate Semantics.
From Backend Require Fuse.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flight.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The object in machine memory

    The machine also holds a stack frame and object headers. We require
    agreement with the IR only on the data bytes of this object. *)

Definition payload (cx : ctx) (s : machine) (m : Memory.mem) (base : Z) (r : region) :=
  (r_end r <= regs s RBP - cx_size cx \/ regs s RBP <= base) /\
  forall x, base <= x < r_end r ->
    mapped s x = true /\ bytes s x = m_bytes m x /\ 0 <= m_bytes m x < 256.

(** The address can be far outside the object when a check fails.
    A successful check puts every byte of the operand inside it. *)
Lemma access_bounds m base ro r a n rights :
  object_region base (m_regions m) = Some r ->
  access_res m a (object_cap base ro) n rights 1 = Some ok ->
  base <= a /\ a + n <= r_end r.
Proof.
  intros R H. destruct ro; unfold access_res, cap_access_res, object_cap in H;
    rewrite R in H;
    destruct ((base <=? a) && (a + n <=? r_end r)) eqn:E; try discriminate.
  all: now rewrite andb_true_iff, !Z.leb_le in E.
Qed.

(** We can now read the operand, and a store cannot reach the frame.
    The read also gives the bit pattern that the IR would load. *)
Definition ready cx s m a z :=
  accessible z a s = true /\
  (a + Z.of_nat (size_bytes z) <= regs s RBP - cx_size cx \/ regs s RBP <= a) /\
  read_at z (bytes s) a = load_bytes m a (Z.of_nat (size_bytes z)).

Lemma payload_ready cx s m base r a z :
  payload cx s m base r ->
  base <= a /\ a + Z.of_nat (size_bytes z) <= r_end r ->
  ready cx s m a z.
Proof.
  intros [Apart Data] Bounds. split.
  - apply all_mapped_spec. intros i Hi. apply (proj1 (Data (a + i) ltac:(lia))).
  - split; [lia|].
    rewrite (read_at_agree z (bytes s) (m_bytes m)).
    + apply read_at_load_bytes. intros i Hi. apply (proj2 (proj2 (Data (a + i) ltac:(lia)))).
    + intros i Hi. apply (proj1 (proj2 (Data (a + i) ltac:(lia)))).
Qed.

(** ## Which checks the compiler may use

    An ordinary check needs no facts about earlier accesses.
    A [[half_check|half check]] uses the validator's distance test and
    a successful earlier access. The object can have died since then. *)

Definition scalar_check (side : option bound) n rights :=
  match side with
  | None => Check 0 n rights 1
  | Some b => HalfCheck b 0 n rights 1
  end.

Definition prior_access side m a c n : Prop :=
  match side with
  | None => True
  | Some b => exists before old span prior align delta,
      access_res before (raw_address old 0) c span prior align = Some ok /\
      Runtime.objects_fit (m_regions before) /\ Identity.persists before m /\
      Runtime.freed_empty (m_regions m) /\
      a mod 2 ^ 64 = (old + delta) mod 2 ^ 64 /\
      0 < span /\ Validate.half_known b 0 n delta 0 span = true
  end.

(** The lower bound comes from the pointer's root. The header agreement
    describes memory before the reload, with that bound in `%rcx`.
    A null capability has no header and needs no mapped object. *)
Inductive heap_operand cx s m a n : Z -> cap -> option bound -> Prop :=
| NullOperand : heap_operand cx s m a n 0 CNone None
| ObjectOperand base r ro side :
    header_at (set_reg S64 RCX base s) base r ro ->
    object_region base (m_regions m) = Some r ->
    payload cx s m base r ->
    prior_access side m a (object_cap base ro) n ->
    heap_operand cx s m a n base (object_cap base ro) side.

(** Loading the address and its lower bound leaves the header intact. *)
Lemma header_reloaded s u base r ro :
  bytes u = bytes s -> mapped u = mapped s -> get_reg S64 RCX u = base ->
  header_at (set_reg S64 RCX base s) base r ro -> header_at u base r ro.
Proof.
  intros B M L H. destruct H. constructor; try assumption.
  - unfold accessible. rewrite M. assumption.
  - rewrite B. assumption.
  - unfold accessible. rewrite M. assumption.
  - rewrite B. assumption.
  - rewrite B. assumption.
Qed.

(** We choose the bound test only after fixing the size and rights
    of the following memory instruction. *)
Lemma scalar_decides cx u m a base r ro side n rights :
  get_reg S64 RAX u = a -> header_at u base r ro ->
  object_region base (m_regions m) = Some r ->
  supported_check n 1 -> prior_access side m a (object_cap base ro) n ->
  let k := mkKind n (rights_write rights) 1 in
  exists pass,
    access_decision (access_res m a (object_cap base ro) n rights 1) = Some pass /\
    decides (heap_check cx (scalar_check side n rights) k) u (check_fail_label cx k) pass.
Proof.
  intros <- H R N P k. destruct side as [b|].
  - destruct P as [before [old [span [prior [align [delta [A [F [S [E [D [L K]]]]]]]]]]]].
    eapply half_check_matches_access; eassumption.
  - eapply access_check_correct; eassumption.
Qed.

(** ## Reloading and checking the pointer

    These lines may overwrite the address, lower bound and scratch
    register. All other registers and the entire frame survive both
    paths. Only the successful path needs a mapped operand. *)

Definition scratch_only (s t : machine) :=
  mapped t = mapped s /\
  forall g, g <> RAX -> g <> RCX -> g <> RDX -> regs t g = regs s g.

Definition prefix_lines cx p side n rights :=
  flight_load cx (Tmp p) ++
  heap_check cx (scalar_check side n rights) (mkKind n (rights_write rights) 1).

Definition failure_label cx n rights :=
  check_fail_label cx (mkKind n (rights_write rights) 1).

(** When a check traps, the jump leaves the data and the destination
    slot untouched. The failure block determines the diagnostic later. *)
Theorem checked_prefix cx s m p a base c side z rights hs :
  let n := Z.of_nat (size_bytes z) in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a n base c side ->
  exists t, scratch_only s t /\ bytes t = bytes s /\ get_reg S64 RAX t = a /\
    match access_res m a c n rights 1 with
    | Some (RVal _) =>
        run_check hs (prefix_lines cx p side n rights) s = Some (None, t) /\
        ready cx t m a z
    | Some (RTrap _) =>
        run_check hs (prefix_lines cx p side n rights) s =
          Some (Some (failure_label cx n rights), t)
    | _ => False
    end.
Proof.
  intros n L E F P O.
  destruct (flight_load_correct cx s p a base hs L E F P)
    as [u [Run [A [B [D [M G]]]]]].
  unfold prefix_lines. rewrite !run_check_app, Run.
  set (next := fun i => hs (List.length (flight_load cx (Tmp p)) + i)%nat).
  assert (Kept : forall t, check_keeps u t ->
      scratch_only s t /\ bytes t = bytes s /\ get_reg S64 RAX t = a).
  { intros t [T [U V]]. split.
    - split; [now rewrite U|]. intros g X Y Z. now rewrite V, G by assumption.
    - split; [now rewrite T|]. unfold get_reg. rewrite V by discriminate. exact A. }
  destruct O as [|base r ro side H R Payload Prior].
  - destruct (null_check_fails cx (mkKind n (rights_write rights) 1) u B next)
      as [t [J K]].
    destruct (Kept t K) as [S [T V]]. exists t. exact (conj S (conj T (conj V J))).
  - assert (N : supported_check n 1) by (split; [destruct z; cbv; easy|auto]).
    destruct (scalar_decides cx u m a base r ro side n rights A
      (header_reloaded _ _ _ _ _ D M B H) R N Prior) as [pass [C Dec]].
    destruct (Dec next) as [t [J K]].
    destruct (Kept t K) as [S [T V]]. exists t. split; [exact S|].
    split; [exact T|]. split; [exact V|].
    destruct (access_res m a (object_cap base ro) n rights 1)
      as [[[]|why|why]|] eqn:Acc; try discriminate C;
      injection C as <-.
    + split; [exact J|]. apply (payload_ready cx t m base r).
      * unfold payload. rewrite T, (proj1 S), (proj2 S RBP) by discriminate. exact Payload.
      * exact (access_bounds _ _ _ _ _ _ _ R Acc).
    + exact J.
Qed.

(** ## Finding the pair in the IR

    The backend recognizes a check followed by a raw instruction
    that names its proof. For a half check an extra argument names
    the earlier proof that justified dropping a comparison. *)

Definition scalar_test p q earlier side n rights :=
  Let q A (scalar_check side n rights)
    (match side with
     | None => Tmp p :: nil
     | Some _ => Tmp earlier :: Tmp p :: nil
     end).

(** For either kind of check, the fusion pass consumes the load
    and records the pointer that supplied its address. *)
Lemma fuse_scalar_load p q earlier side z d k t rest :
  let n := Z.of_nat (size_bytes z) in
  Fuse.fused_inst (scalar_test p q earlier side n Read)
    (Let d k (RawLoad t 0) (Tmp q :: nil) :: rest) =
  Some (FFused (scalar_check side n Read) (ALoad d k t 0 (AtValue (Tmp p))), true).
Proof.
  intro n. destruct side;
    cbn [Fuse.fused_inst scalar_test scalar_check Fuse.proven_access];
    unfold name_eqb; rewrite term_eqb_refl; destruct k, z; reflexivity.
Qed.

(** A store keeps its source operand and takes its address from
    the check. The plan consumes both instructions together. *)
Lemma fuse_scalar_store p q earlier side z w v rest :
  let n := Z.of_nat (size_bytes z) in
  Fuse.fused_inst (scalar_test p q earlier side n Write)
    (RawStore w 0 v (Tmp q) :: rest) =
  Some (FFused (scalar_check side n Write) (AStore w 0 v (AtValue (Tmp p))), true).
Proof.
  intro n. destruct side;
    cbn [Fuse.fused_inst scalar_test scalar_check Fuse.proven_access];
    unfold name_eqb; rewrite term_eqb_refl; destruct z; reflexivity.
Qed.

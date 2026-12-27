(** The machine copies single and double precision values with
    integer moves. We recover the memory operand of each move,
    including the source width of an extending load. These
    results apply to heap objects and named stack objects.

    The proof only needs the transferred bytes. It makes no
    assumption about how floating-point arithmetic interprets
    a bit pattern. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Memory.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Layout EmitOps EmitInst Emit Regs
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Procedure
  Amd64RawLoad Amd64RawStore Amd64LoopGuard Amd64LoopOperand Amd64LoopAccess
  Amd64LoopOperandStep Amd64LoopAttempt Amd64LoopAttemptOperand Amd64StackOperand
  Amd64NativePolicy Amd64NativeOperand Amd64NativeTransfer Amd64NativeTransferStack
  Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeCompilation Amd64Reused
  Amd64NativeReusePolicy Amd64NativeReuseTransfer.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The number of bytes at the operand

    The IR type determines the size of the memory operation.
    Single precision uses the same four-byte move as a word,
    and double precision uses the same eight-byte move as a long. *)

Definition scalar_payload ac :=
  match ac with
  | ALoad _ Single LdS _ _ | AStore Ws _ _ _ => Some S32
  | ALoad _ Double LdD _ _ | AStore Wd _ _ _ => Some S64
  | _ => integer_payload ac
  end.

Inductive floating_move : access -> size -> Prop :=
| SingleRead d off p : floating_move (ALoad d Single LdS off p) S32
| DoubleRead d off p : floating_move (ALoad d Double LdD off p) S64
| SingleWrite off v p : floating_move (AStore Ws off v p) S32
| DoubleWrite off v p : floating_move (AStore Wd off v p) S64.

Local Lemma scalar_cases ac z :
  scalar_payload ac = Some z -> integer_payload ac = Some z \/ floating_move ac z.
Proof.
  destruct ac as [d k t off p|w off v p| | | |]; try (intro H; left; exact H).
  - destruct k,t; first [intro H; left; exact H|discriminate|intro H; injection H as <-; right; constructor].
  - destruct w; first [intro H; left; exact H|intro H; injection H as <-; right; constructor].
Qed.

Lemma scalar_selected storage raw q dst ac x off need z :
  Fuse.proven_access storage raw q dst = Some ac ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  scalar_payload ac = Some z -> integer_kind ac = Some (x,need).
Proof.
  unfold Fuse.proven_access.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t; try discriminate
  end; intros Found Raw Width; injection Found as <-; try discriminate;
    injection Raw as _ <- _ <-; reflexivity.
Qed.

Lemma scalar_width ac x need z :
  integer_kind ac = Some (x,need) -> scalar_payload ac = Some z ->
  fst (Validate.access_size_align x) = Z.of_nat (size_bytes z).
Proof.
  intros Kind Width. destruct (scalar_cases _ _ Width) as [Integer|Float].
  - exact (payload_width _ _ _ _ Kind Integer).
  - destruct Float; injection Kind as <- <-; reflexivity.
Qed.

(** ## Following the address through register moves

    Register allocation can move a store source straight to
    memory or stage it in a scratch register. A floating-point
    constant always takes the second route. The stack emitter
    stages every store. *)

Local Lemma real_store_route rc w off v p z :
  floating_move (AStore w off v p) z ->
  let lines := rraw_store rc w v in
  payload_route_memory z (Nat.pred (List.length lines)) RAX lines.
Proof.
  intro Float. inversion Float; subst; destruct v as [x|k|name]; intro lines.
  all: unfold lines, rraw_store; cbn [width_value_class width_suffix].
  all: try destruct (nm_find x (rc_reg rc)) as [[]|].
  all: try solve [apply Amd64LoopOperand.direct_store_route; reflexivity].
  all: match goal with
    | |- context [rload _ ?v Single _] =>
      exact (staged_store_route rc Ww W v S32 eq_refl (or_introl eq_refl))
    | |- context [rload _ ?v Double _] =>
      exact (staged_store_route rc Wl L v S64 eq_refl (or_intror eq_refl))
    end.
Qed.

Lemma scalar_layout em b i ac z :
  scalar_payload ac = Some z ->
  payload_route_memory z (reuse_moves em ac) (payload_register ac) (reuse_body em b i ac).
Proof.
  intro Width. destruct (scalar_cases _ _ Width) as [Integer|Float].
  - exact (reuse_payload_layout _ _ _ _ _ Integer).
  - destruct Float; destruct em as [rc|cx].
    + exact (payload_layout_memory rc b (decimal i) (ALoad d W (LdNarrow Uw) off p) S32 eq_refl).
    + exact (stack_payload_layout cx b (decimal i) (ALoad d W (LdNarrow Uw) off p) S32 eq_refl).
    + exact (payload_layout_memory rc b (decimal i) (ALoad d L LdL off p) S64 eq_refl).
    + exact (stack_payload_layout cx b (decimal i) (ALoad d L LdL off p) S64 eq_refl).
    + exact (real_store_route rc _ _ _ _ _ (SingleWrite off v p)).
    + exact (stack_payload_layout cx b (decimal i) (AStore Ww off v p) S32 eq_refl).
    + exact (real_store_route rc _ _ _ _ _ (DoubleWrite off v p)).
    + exact (stack_payload_layout cx b (decimal i) (AStore Wl off v p) S64 eq_refl).
Qed.

Lemma scalar_read_operand em b i ac x z :
  integer_kind ac = Some (x,Read) -> scalar_payload ac = Some z ->
  reads_operand (reuse_body em b i ac) (reuse_moves em ac).
Proof.
  intros Kind Width. destruct (scalar_cases _ _ Width) as [Integer|Float].
  - destruct em; [eapply allocated_read_operand|eapply stack_read_operand]; eauto.
  - destruct Float; try discriminate Kind; destruct em as [rc|cx].
    all: unfold reads_operand; cbn [reuse_body rraw_access rraw_load load_op];
      try destruct (nm_find d (rc_reg rc)) as [[]|]; eexists; split; reflexivity.
Qed.

(** ## A heap operand after a check

    The machine may reach a memory instruction that faults.
    We recover the tested address before asking whether that
    step succeeds. When the evidence includes both bounds,
    we also bound the changes that a successful store can make. *)

Definition scalar_attempts rt hs entry code s first side x need em ac :=
  let offset := reuse_moves em ac in
  let pc := first + offset in
  let addr := mkAddress (payload_register ac) 0 in
  forall z n v,
    scalar_payload ac = Some z ->
    arrives rt hs entry code s n pc v ->
    offset <= n /\ exists u l,
      arrives rt hs entry code s (n-offset) first u /\
      nth_error code pc = Some l /\ decoded_payload l = Some (z,addr) /\
      effective_address addr v = get_reg S64 RAX u /\
      bytes v = bytes u /\ mapped v = mapped u /\
      native_policy u side (Z.of_nat (size_bytes z)) need (snd (Validate.access_size_align x)) /\
      (accessible z (effective_address addr v) v = false ->
        procedure_step rt (hs n pc) l v = None) /\
      (side = None ->
        full_transfer rt (hs n pc) l u v z addr need (snd (Validate.access_size_align x))).

Definition scalar_full_attempts rt hs entry code s first x need em ac :=
  scalar_attempts rt hs entry code s first None x need em ac.

Theorem scalar_route rt hs entry code s first side x need em b i ac raw q v :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  placed_at code first (reuse_body em b i ac) ->
  tested_entry rt hs entry code s first side x need ->
  scalar_attempts rt hs entry code s first side x need em ac.
Proof.
  intros Selected Raw Body Entry z n t Width Seen.
  destruct (arrival_route_memory _ _ _ _ _ _ _ _ _ _ _ _
    (scalar_layout em b i ac z Width) Body Seen)
    as (Count & (op & suffix & args & Line & Decoded) & u & Start & Address & Bytes & Map).
  pose proof (scalar_selected _ _ _ _ _ _ _ _ _ Selected Raw Width) as Kind.
  pose proof (Entry _ _ Start) as Tests. unfold operand_tests in Tests.
  rewrite (scalar_width _ _ _ _ Kind Width) in Tests.
  split; [exact Count|]. exists u,(Ins op suffix args).
  split; [exact Start|]. split; [exact Line|]. split; [exact Decoded|].
  split; [exact Address|]. split; [exact Bytes|]. split; [exact Map|].
  split; [exact Tests|]. split.
  - intro Fault. destruct (procedure_step _ _ _ _) as [[action w]|] eqn:Step; [|reflexivity].
    pose proof (decoded_payload_accessible _ _ _ _ _ _ _ _ Step Decoded). congruence.
  - intros ->. apply full_transfer_decoded;
      [exact Decoded| |exact Address|exact Bytes|exact Map|exact Tests].
    intros ->. destruct (scalar_read_operand em b i _ _ _ Kind Width) as (l & At & Read).
    pose proof (Body _ _ At) as Same. rewrite Line in Same. now injection Same as <-.
Qed.

(** ## Reusing an earlier heap check

    A later access can use the address from an earlier
    [[check]]. We follow the moves that recover that address
    and apply the same bound on the transfer. This step needs
    the earlier guard and the preservation of its header. *)

Lemma scalar_reuse_lines em b i ac p z :
  access_place ac = AtValue p -> scalar_payload ac = Some z ->
  reuse_lines em b i ac =
    reuse_setup em p (Fuse.access_offset ac) ++ reuse_body em b i ac.
Proof.
  intros Place Width. destruct (scalar_cases _ _ Width) as [Integer|Float].
  - exact (reuse_integer_lines _ _ _ _ _ _ Place Integer).
  - destruct Float; cbn [access_place] in Place; subst; destruct em as [rc|cx].
    all: try solve [cbn [reuse_lines inst_lines access_place]; now rewrite app_assoc].
    all: destruct p as [x|k|name]; try reflexivity.
    all: cbn [reuse_lines reinst_lines rpinst_lines access_place reuse_setup reuse_reg].
    all: destruct (nm_find x (rc_reg rc)); reflexivity.
Qed.

Theorem scalar_attempted_reuse rt hs entry code s first em b i ac p z n t :
  access_place ac = AtValue p -> scalar_payload ac = Some z ->
  placed_at code first (reuse_lines em b i ac) ->
  arrives rt hs entry code s n (first + reuse_offset em p ac) t ->
  reuse_attempt rt hs entry code s first em ac p z n t.
Proof.
  intros Place Width. apply (attempt_from_layout _ _ _ _ _ _ _ b i).
  - exact (scalar_reuse_lines em b i _ _ _ Place Width).
  - exact (scalar_layout em b i ac z Width).
Qed.

(** The earlier checks can establish a single range or several
    ranges. The memory instruction needs the same permission in
    either case. We leave its source open here. *)
Lemma scalar_from_tests rt hs entry code s first em b i ac p x need raw q z n t :
  access_place ac = AtValue p ->
  Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac ->
  Validate.raw_access raw = Some (q,x,Fuse.access_offset ac,need) ->
  scalar_payload ac = Some z ->
  placed_at code first (reuse_lines em b i ac) ->
  reuse_attempt rt hs entry code s first em ac p z n t ->
  let off := reuse_offset em p ac in
  let pc := first + off in
  let addr := mkAddress (payload_register ac) 0 in
  exists u a l,
    arrives rt hs entry code s (n-off) first u /\
    reuse_word rt em p u = Some a /\
    nth_error code pc = Some l /\
    effective_address addr t = raw_address a (Fuse.access_offset ac) /\
    forall old,
      let pair := reloaded_pair old u (raw_address a (Fuse.access_offset ac)) in
      operand_tests pair None x need ->
      full_transfer rt (hs n pc) l pair t z addr need (snd (Validate.access_size_align x)).
Proof.
  intros Place Selected Raw Width Lines
    (_ & (op & suffix & args & Line & Decoded & _) & u & a & At & Word & Address & Bytes & Map).
  pose proof (scalar_selected _ _ _ _ _ _ _ _ _ Selected Raw Width) as Kind.
  exists u,a,(Ins op suffix args). split; [exact At|]. split; [exact Word|].
  split; [exact Line|]. split; [exact Address|]. intros old pair Tests.
  apply full_transfer_decoded; [exact Decoded| | |exact Bytes|exact Map|].
  - intros ->. destruct (scalar_read_operand em b i _ _ _ Kind Width) as (l & AtLine & Read).
    rewrite (scalar_reuse_lines _ _ _ _ _ _ Place Width) in Lines.
    destruct (placed_split _ _ _ _ Lines) as [_ Body].
    pose proof (Body _ _ AtLine) as Here.
    unfold reuse_offset in Line. rewrite Nat.add_assoc in Line.
    rewrite Line in Here. now injection Here as <-.
  - unfold pair. rewrite Address, reloaded_address.
    unfold raw_address. symmetry. apply Z.mod_mod. lia.
  - rewrite <- (scalar_width _ _ _ _ Kind Width). exact Tests.
Qed.

Theorem scalar_reused_transfer rt hs entry code s first em b i ac p x need raw q z n t :
  access_place ac = AtValue p ->
  Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac ->
  Validate.raw_access raw = Some (q,x,Fuse.access_offset ac,need) ->
  scalar_payload ac = Some z ->
  placed_at code first (reuse_lines em b i ac) ->
  arrives rt hs entry code s n (first + reuse_offset em p ac) t ->
  authorized_reuse rt hs entry code s first em ac p x need raw q z n t.
Proof.
  intros Place Selected Raw Width Here Seen.
  pose proof (scalar_attempted_reuse _ _ _ _ _ _ _ _ _ _ _ _ _ _ Place Width Here Seen) as Attempt.
  destruct (scalar_from_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Place Selected Raw Width Here Attempt)
    as (u & a & l & At & Word & Line & Address & Transfer).
  exists u,a,l. split; [exact At|]. split; [exact Word|].
  split; [exact Line|]. split; [exact Address|]. intros old Prior.
  exact (Transfer old (earlier_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prior Raw)).
Qed.

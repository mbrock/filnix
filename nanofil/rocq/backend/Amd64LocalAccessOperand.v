(** A local [[check]] can cover more bytes than a single
    instruction transfers. We follow the address from the
    check through the moves that precede the memory operand.
    The decoded instruction must use the requested width, and
    a successful store can change only those bytes. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Memory.
From Nanofil Require Validate Coverage.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Flow Amd64Procedure
  Amd64ReusedCheck Amd64LoopGuard Amd64LoopOperand Amd64LoopOperandStep
  Amd64LoopAttempt Amd64LoopAttemptOperand Amd64LoopAccess Amd64NativeReuseSetup
  Amd64NativeReuse Amd64NativeTransfer Amd64ScalarMove Amd64LocalAccess
  Amd64LocalAccessLayout Amd64LocalAccessGuard.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address and the bytes it can change

    We compare the effective address with the start of the
    object in the frame that supplied the address. The same
    argument works for a pointer's shadow word, whose array
    has a different starting address. *)

Definition local_transfer rt h l cx obj area off n al x need w v z addr :=
  let p := effective_address addr v in
  let width := Z.of_nat (size_bytes z) in
  let base := local_start obj area w in
  let alignment := snd (Validate.access_size_align x) in
  decoded_payload l = Some (z,addr) /\
  p = local_target obj area off w /\
  width = fst (Validate.access_size_align x) /\ width <= n /\
  local_ready obj off n al w /\ mapped v = mapped w /\
  (local_frame cx w ->
    local_in_bounds cx obj area off n al w /\
    accessible z p v = true /\ p mod alignment = 0 /\
    forall j, 0 <= j < width ->
      wrap S64 (p+j) = p+j /\ base <= p+j < base + ls_size obj) /\
  (accessible z p v = false -> procedure_step rt h l v = None) /\
  forall action t, procedure_step rt h l v = Some (action,t) ->
    accessible z p v = true /\ action = Continue None /\
    transfer_effect v t z p need /\
    (forall a, a < p \/ p + width <= a -> bytes t a = bytes v a).

Lemma local_transfer_decoded rt h l cx obj area off n r al x need w v z addr :
  local_bounds obj (cx_size cx) -> local_parameters off n al ->
  covers_operand x need n r al -> local_ready obj off n al w ->
  decoded_payload l = Some (z,addr) -> (need = Read -> read_line l) ->
  fst (Validate.access_size_align x) = Z.of_nat (size_bytes z) ->
  effective_address addr v = local_target obj area off w -> mapped v = mapped w ->
  local_transfer rt h l cx obj area off n al x need w v z addr.
Proof.
  intros Bounds Params (Width & Allow & Div) Ready Decoded Mode Size Address Map.
  rewrite Size in Width. unfold local_transfer.
  split; [exact Decoded|]. split; [exact Address|]. split; [symmetry; exact Size|].
  split; [exact Width|]. split; [exact Ready|]. split; [exact Map|].
  split.
  { intros Frame.
    pose proof (local_target_bounds _ _ area _ _ _ _ Params (proj1 Ready) Bounds Frame) as Inside.
    split; [exact Inside|]. rewrite Address.
    unfold local_in_bounds in Inside.
    destruct Inside as (_ & Start & End & Lo & Hi & Align & Mapped).
    split.
    - unfold accessible. rewrite Map. apply all_mapped_spec.
      intros j Range. apply Mapped. lia.
    - split.
      + eapply Coverage.aligned_divisor; [|exact Align|exact Div].
        destruct x as [[]|[]| |[| |[]]]; reflexivity.
      + intros j Range. destruct Frame as ((Base & _) & _).
        split; [apply wrap_small|]; lia. }
  split.
  { intro Missing. destruct (procedure_step rt h l v) as [[act t]|] eqn:Step; [|reflexivity].
    pose proof (decoded_payload_accessible _ _ _ _ _ _ _ _ Step Decoded). congruence. }
  intros action t Step.
  destruct (decoded_payload_frame _ _ _ _ _ _ _ _ Step Decoded)
    as (Mapped & Action & Mapping & Changes).
  split; [exact Mapped|]. split; [exact Action|].
  assert (Effect : transfer_effect v t z (effective_address addr v) need).
  { split; [exact Mapping|]. destruct Changes as [Same|[WriteLine Changed]].
    - now left.
    - right. split; [|exact Changed]. destruct need; [|reflexivity].
      specialize (Mode eq_refl). unfold read_line in Mode.
      destruct (decode_line l); [congruence|contradiction]. }
  split; [exact Effect|]. exact (transfer_outside _ _ _ _ _ Effect).
Qed.

(** ## A scalar load or store

    Some stores first move the value into a scratch register.
    We count those instructions to recover the state at the
    start of this visit. A move can read a spill slot but
    cannot change the contents of the frame. *)

Local Open Scope nat_scope.

Definition local_body em b i ac :=
  match em with
  | ReuseAllocated rc => rlocal_raw_access rc b (decimal i) ac
  | ReuseStack cx => local_raw_access cx b (decimal i) ac
  end.

Definition local_entries rt hs entry code s first obj off n al :=
  forall k w, arrives rt hs entry code s k first w -> local_ready obj off n al w.

Definition local_scalar_attempts rt hs entry code s first em ac obj off n al x need :=
  let moves := reuse_moves em ac in
  let pc := first + moves in
  let addr := mkAddress (payload_register ac) 0 in
  forall z k v,
    scalar_payload ac = Some z ->
    arrives rt hs entry code s k pc v ->
    moves <= k /\ exists w l,
      arrives rt hs entry code s (k-moves) first w /\
      nth_error code pc = Some l /\ bytes v = bytes w /\
      local_transfer rt (hs k pc) l (reuse_context em) obj LocalPayload
        off n al x need w v z addr.

Theorem local_scalar_operands rt hs entry code s first em b i ac obj off n r al x need raw q id :
  local_bounds obj (cx_size (reuse_context em)) -> local_parameters off n al ->
  covers_operand x need n r al ->
  Fuse.proven_access Fuse.Local raw q (AtLocal id off) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  placed_at code first (local_body em b i ac) ->
  local_entries rt hs entry code s first obj off n al ->
  local_scalar_attempts rt hs entry code s first em ac obj off n al x need.
Proof.
  intros Bounds Params Covers Selected Raw Body Entry z k v Width Seen.
  assert (Same : local_body em b i ac = reuse_body em b i ac).
  { destruct ac; try discriminate Width; destruct em; reflexivity. }
  rewrite Same in Body.
  destruct (arrival_route_memory _ _ _ _ _ _ _ _ _ _ _ _
    (scalar_layout em b i ac z Width) Body Seen)
    as (Count & (op & suffix & args & Line & Decoded) & w & Start & Address & Bytes & Map).
  pose proof (scalar_selected _ _ _ _ _ _ _ _ _ Selected Raw Width) as Kind.
  pose proof (Entry _ _ Start) as Ready.
  split; [exact Count|]. exists w,(Ins op suffix args).
  split; [exact Start|]. split; [exact Line|]. split; [exact Bytes|].
  eapply local_transfer_decoded; [exact Bounds|exact Params|exact Covers|exact Ready|
    exact Decoded| |exact (scalar_width _ _ _ _ Kind Width)| |exact Map].
  - intros ->. destruct (scalar_read_operand em b i _ _ _ Kind Width) as (l & At & Read).
    pose proof (Body _ _ At) as SameLine. rewrite Line in SameLine. now injection SameLine as <-.
  - rewrite Address. exact (proj1 (proj2 Ready)).
Qed.

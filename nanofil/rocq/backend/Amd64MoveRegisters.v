(** The allocator can put the address and temporary
    in any two distinct integer homes. This proof follows
    the emitted loads and stores for all those choices.
    The sequence keeps the other registers, apart from
    the scratch register RAX.

    The address trace is independent of the bytes.
    A separate hypothesis relates those bytes to IR
    memory when the caller can establish that relation. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Regs Amd64AllocatedHome Amd64AuditWorld Amd64AuditArea
  Amd64AuditEffect Amd64AuditAccess Amd64ReadbackCheck Amd64LocationEntry
  Amd64CursorProgress Amd64EmitReuse Amd64EmitLinear Amd64EmitWalk Amd64PatchCode
  Amd64WordMoves Amd64MovesFuse Amd64MovesIR
  Amd64BufferCaller Amd64BufferImage.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition move_event w m := Access (move_address w m) 8 (direction m).
Definition move_mapped w m := accessible S64 (move_address w m) (initial w) = true.

Definition home_lines base tmp m :=
  [address_line base (displacement m); data_line (direction m) tmp].

Definition home_state (track : Prop) w base tmp st v :=
  mapped v = mapped (initial w) /\
  get_reg S64 (home_register base) v = buffer_base w /\
  (track ->
    get_reg S64 (home_register tmp) v = wrap S64 (buffer_word st) /\
    payload_image w (buffer_mem st) v).

Definition other_regs tmp v t :=
  forall r, r <> RAX -> r <> home_register tmp ->
    get_reg S64 r t = get_reg S64 r v.

Lemma home_distinct base tmp : base <> tmp -> home_register base <> home_register tmp.
Proof. exact (fun Apart Eq => Apart (home_register_injective _ _ Eq)). Qed.

Lemma home_not_rax base : home_register base <> RAX.
Proof. destruct base; discriminate. Qed.

Lemma home_offset rt (hs : nat -> nat -> havoc) code tick pc addr v base d :
  nth_error code pc = Some (address_line base d) ->
  -2147483648 <= d <= 2147483647 ->
  0 <= addr + d < size_modulus S64 ->
  get_reg S64 (home_register base) v = addr ->
  walk rt hs code tick pc v [] (S tick) (S pc) (set_reg S64 RAX (addr + d) v).
Proof.
  intros At Signed Range Base.
  assert (Fits : fits_signed S32 d = true).
  { change ((-2147483648 <=? d) && (d <? 2147483648) = true).
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia. }
  eapply walk_silent; [exact At|exact (decode_home _ _ Fits)| |reflexivity].
  change (Some (Continue None,set_reg S64 RAX (wrap S64 (get_reg S64 (home_register base) v + d)) v) =
          Some (Continue None,set_reg S64 RAX (addr + d) v)).
  now rewrite Base, wrap_small.
Qed.

Lemma home_lea rt (hs : nat -> nat -> havoc) code tick pc w v base d :
  nth_error code pc = Some (address_line base d) ->
  -2147483648 <= d <= 2147483647 ->
  0 <= buffer_base w + d < size_modulus S64 ->
  get_reg S64 (home_register base) v = buffer_base w ->
  walk rt hs code tick pc v [] (S tick) (S pc) (set_reg S64 RAX (buffer_base w + d) v).
Proof. exact (home_offset rt hs code tick pc (buffer_base w) v base d). Qed.

Lemma home_prepare rt hs code tick pc n track w base tmp st v m :
  nth_error code pc = Some (address_line base (displacement m)) ->
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  n <= 2147483647 -> fits_move n m -> home_state track w base tmp st v ->
  exists u, walk rt hs code tick pc v [] (S tick) (S pc) u /\
    home_state track w base tmp st u /\ get_reg S64 RAX u = move_address w m /\
    other_regs tmp v u.
Proof.
  intros At Layout Grant Size Fits (Map & Base & Data).
  pose proof (move_address_range _ _ _ Layout Grant Fits) as Bounds.
  assert (Range : 0 <= move_address w m < size_modulus S64) by lia.
  exists (set_reg S64 RAX (move_address w m) v).
  split; [exact (home_lea _ _ _ _ _ _ _ _ _ At (move_disp _ _ Size Fits) Range Base)|].
  split.
  - split; [exact Map|]. split.
    + now rewrite get_set_reg_other by apply home_not_rax.
    + intro Track. rewrite get_set_reg_other by apply home_not_rax. exact (Data Track).
  - split.
    + rewrite get_set_reg_same by reflexivity. now apply wrap_small.
    + intros r Other _. now apply get_set_reg_other.
Qed.

Lemma home_observe tmp w u m :
  get_reg S64 RAX u = move_address w m ->
  payload_events (data_op (direction m) tmp) u = [move_event w m].
Proof.
  intro Addr. unfold move_event.
  destruct (direction m); cbn [data_op payload_events touches ordinary_footprint];
    now rewrite base_operand, Addr.
Qed.

(** A guard or an address calculation can put the
    address in RAX. The payload instruction only
    needs that address and its data register. We
    use the image of the read interval to identify
    the word that a load produced. *)
Definition word_state (track : Prop) w tmp st v :=
  mapped v = mapped (initial w) /\
  (track ->
    get_reg S64 (home_register tmp) v = wrap S64 (buffer_word st) /\
    payload_image w (buffer_mem st) v).

Definition load_cells w m :=
  direction m = Read -> forall i, 0 <= i < 8 -> payload_cell w (move_address w m + i).

Lemma word_at_rax rt h track w tmp st u m :
  word_state track w tmp st u -> get_reg S64 RAX u = move_address w m ->
  move_mapped w m -> load_cells w m ->
  exists v, audit_step rt h (data_op (direction m) tmp) u = Some (Continue None,v) /\
    word_state track w tmp (move_at (buffer_base w) st m) v /\
    other_regs tmp u v /\ (direction m = Read -> bytes v = bytes u).
Proof.
  intros [Map Data] Addr Present Cells.
  assert (Mapped : accessible S64 (move_address w m) u = true).
  { unfold accessible. rewrite Map. exact Present. }
  unfold move_at. fold (move_address w m). unfold load_cells in Cells.
  destruct (direction m);
    cbn [data_op audit_step step]; rewrite base_operand, Addr, Mapped.
  - eexists. split; [reflexivity|]. split.
    + split; [exact Map|]. intro Track. destruct (Data Track) as [_ Image].
      split; [|exact Image]. rewrite get_set_reg_same by reflexivity.
      rewrite (image_read _ _ _ S64 (move_address w m) Image (Cells eq_refl)). reflexivity.
    + split; [intros r _ Other; now apply get_set_reg_other|now intros _].
  - eexists. split; [reflexivity|]. split; [|split; [now intros r _ _|discriminate]].
    split; [exact Map|]. intro Track. destruct (Data Track) as [Word Image].
    split; [exact Word|]. rewrite Word.
    refine (image_write w (buffer_mem st) u _ S64 (move_address w m)
      (wrap S64 (buffer_word st)) Image _). reflexivity.
Qed.

Lemma walk_data rt hs code tick pc track w tmp st u m :
  nth_error code pc = Some (data_line (direction m) tmp) ->
  word_state track w tmp st u -> get_reg S64 RAX u = move_address w m ->
  move_mapped w m -> load_cells w m ->
  exists v, walk rt hs code tick pc u [move_event w m] (S tick) (S pc) v /\
    word_state track w tmp (move_at (buffer_base w) st m) v /\
    other_regs tmp u v /\ (direction m = Read -> bytes v = bytes u).
Proof.
  intros At State Addr Mapped Cells.
  destruct (word_at_rax rt (hs tick pc) _ _ _ _ _ _ State Addr Mapped Cells)
    as (v & Step & After).
  exists v. split; [|exact After]. rewrite <- (home_observe tmp _ _ _ Addr).
  exact (walk_instruction rt hs code tick pc u _ _ _ _ _ At (decode_data _ _) Step eq_refl).
Qed.

Lemma home_transfer rt h n track w base tmp st u m :
  base <> tmp -> well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  fits_move n m -> home_state track w base tmp st u -> get_reg S64 RAX u = move_address w m ->
  move_mapped w m ->
  exists v, audit_step rt h (data_op (direction m) tmp) u = Some (Continue None,v) /\
    home_state track w base tmp (move_at (buffer_base w) st m) v /\ other_regs tmp u v.
Proof.
  intros Apart Layout Grant Fits (Map & Base & Data) Addr Present.
  assert (Cells : load_cells w m) by (intro; exact (move_cells _ _ _ Layout Grant Fits)).
  destruct (word_at_rax rt h track w tmp st u m (conj Map Data) Addr Present Cells)
    as (v & Step & [Same After] & Regs & _).
  exists v. split; [exact Step|]. split; [|exact Regs].
  split; [exact Same|]. split; [|exact After].
  rewrite (Regs _ (home_not_rax base) (home_distinct _ _ Apart)). exact Base.
Qed.

(** ## The whole sequence

    Each load establishes what the temporary contains.
    A store uses that value and leaves it available for
    later stores. A load that follows a store can read
    some or all of the bytes it wrote. *)

Lemma other_regs_then tmp u v t :
  other_regs tmp u v -> other_regs tmp v t -> other_regs tmp u t.
Proof.
  intros First End r A B. now rewrite (End r A B), (First r A B).
Qed.

Lemma walk_home_move rt hs code tick pc n track w base tmp st v m :
  placed code pc (home_lines base tmp m) -> base <> tmp ->
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  n <= 2147483647 -> fits_move n m -> move_mapped w m ->
  home_state track w base tmp st v ->
  exists t, walk rt hs code tick pc v [move_event w m] (S (S tick)) (S (S pc)) t /\
    home_state track w base tmp (move_at (buffer_base w) st m) t /\ other_regs tmp v t.
Proof.
  intros (Lea & Data & _) Apart Layout Grant Size Fits Mapped Before.
  destruct (home_prepare rt hs code tick pc n track w base tmp st v m
    Lea Layout Grant Size Fits Before) as (u & Start & Ready & Addr & Kept).
  destruct (home_transfer rt (hs (S tick) (S pc)) _ _ _ _ _ _ _ _
    Apart Layout Grant Fits Ready Addr Mapped) as (t & Step & After & More).
  exists t. split; [|exact (conj After (other_regs_then _ _ _ _ Kept More))].
  rewrite <- (home_observe tmp _ _ _ Addr).
  exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start
    (walk_instruction rt hs code (S tick) (S pc) u _ _ _ _ _ Data
      (decode_data _ _) Step eq_refl)).
Qed.

Theorem walk_home_moves rt hs code tick pc n track w base tmp st v ms :
  placed code pc (flat_map (home_lines base tmp) ms) -> base <> tmp ->
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  n <= 2147483647 -> Forall (fits_move n) ms -> Forall (move_mapped w) ms ->
  home_state track w base tmp st v ->
  exists k t, walk rt hs code tick pc v (map (move_event w) ms) k
    (pc + List.length (flat_map (home_lines base tmp) ms)) t /\
    home_state track w base tmp (move_all (buffer_base w) st ms) t /\ other_regs tmp v t.
Proof.
  intros At Apart Layout Grant Size Good. revert tick pc st v At.
  induction Good as [|m ms Fits Rest IH]; intros tick pc st v At Mapped Before.
  - exists tick,v. cbn [map flat_map List.length].
    rewrite Nat.add_0_r. split; [constructor|]. split; [exact Before|now intros r _ _].
  - apply Forall_cons_iff in Mapped as (Mapped & More).
    cbn [flat_map] in At. apply placed_append in At as (First & Later).
    destruct (walk_home_move rt hs _ tick _ _ _ _ _ _ _ _ _
      First Apart Layout Grant Size Fits Mapped Before) as (u & Start & Ready & Kept).
    rewrite Nat.add_comm in Later.
    destruct (IH (S (S tick)) _ _ _ Later More Ready) as (k & t & Path & After & Last).
    exists k,t. split; [|exact (conj After (other_regs_then _ _ _ _ Kept Last))].
    cbn [flat_map]. rewrite length_app, Nat.add_assoc, (Nat.add_comm pc).
    exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path).
Qed.

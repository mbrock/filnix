(** A store of a long double starts by pushing its value onto
    the x87 stack. A temporary comes from its own frame slot.
    A constant travels through ten bytes below the stack pointer.

    We show that this preparation preserves the address and
    [[capability]] registers. We identify the bytes that it
    can change before the actual store. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitOps EmitInst Regs Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure
  Amd64Reload Amd64ProcedureFlow Amd64LoopGuard Amd64LoopAttempt Amd64X87
  Amd64NativeReuseSetup Amd64LocalAccessKinds Amd64StaticUsesMappedX87.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Putting an immediate into memory

    The emitter splits a constant into a low quadword and a high
    word. The processor reads the pieces back as a single value
    from the red zone. *)

Definition low_piece n := Z.land n mask64.
Definition high_piece n := Z.land (Z.shiftr n sixty_four) mask16.

Lemma extended_parts n :
  wrap S64 (low_piece n) + 2 ^ 64 * wrap S16 (high_piece n) = n mod 2 ^ 80.
Proof.
  unfold low_piece, high_piece, sixty_four.
  change mask64 with (Z.ones 64). change mask16 with (Z.ones 16).
  rewrite !Z.land_ones, Z.shiftr_div_pow2 by lia.
  unfold wrap, size_modulus. change (size_bits S64) with 64. change (size_bits S16) with 16.
  rewrite !Z.mod_mod by lia.
  apply (Z.mod_unique _ _ (n / 2 ^ 64 / 2 ^ 16)).
  - left. pose proof (Z.mod_pos_bound n (2 ^ 64) ltac:(lia)).
    pose proof (Z.mod_pos_bound (n / 2 ^ 64) (2 ^ 16) ltac:(lia)). lia.
  - pose proof (Z.div_mod n (2 ^ 64) ltac:(lia)).
    pose proof (Z.div_mod (n / 2 ^ 64) (2 ^ 16) ltac:(lia)). lia.
Qed.

Definition scratch_bytes b p q n :=
  write_at S16 (write_at S64 b p (wrap S64 (low_piece n))) q (high_piece n).

Lemma scratch_read b p n :
  read_bytes 10 (scratch_bytes b p (p + 8) n) p = n mod 2 ^ 80.
Proof.
  rewrite (read_bytes_split 8 2).
  set (bs := scratch_bytes b p (p+8) n).
  change (read_at S64 bs p + 2 ^ 64 * read_at S16 bs (p + 8) = n mod 2 ^ 80).
  unfold bs, scratch_bytes.
  rewrite read_write_at_apart by (left; apply Z.le_refl).
  rewrite !read_write_at_same, wrap_wrap. apply extended_parts.
Qed.

(** ## The temporary stores

    Both displacements use the same stack pointer. The model
    wraps each address separately, so we keep both until we
    know that the red zone lies below the stack pointer. *)

Definition below s d := wrap S64 (get_reg S64 RSP s + d).

Local Lemma store_low rt h s :
  flow_step rt h (ins "mov" "q" [reg "rdx"; mem (-16) "rsp"]) s =
  if accessible S64 (below s (-16)) s then
    Some (None, set_bytes (write_at S64 (bytes s) (below s (-16))
      (get_reg S64 RDX s)) s, []) else None.
Proof.
  unfold flow_step. cbn [check_step ins].
  change (decode_line _) with (Some (IStore S64 RDX (mkAddress RSP (-16)))).
  cbn [step]. change (effective_address (mkAddress RSP (-16)) s) with (below s (-16)).
  destruct (accessible S64 (below s (-16)) s); reflexivity.
Qed.

Local Lemma store_high rt h w s :
  flow_step rt h (ins "mov" "w" [imm w; mem (-8) "rsp"]) s =
  if immediate_fits S16 w && accessible S16 (below s (-8)) s then
    Some (None, set_bytes (write_at S16 (bytes s) (below s (-8)) w) s, [])
  else None.
Proof. reflexivity. Qed.

Local Lemma push_flow rt hs d b a s t :
  memory_operand (mem d b) = Some a ->
  run_flow rt hs [ins "fld" "t" [mem d b]] s = Some (None,t,[]) ->
  let p := effective_address a s in
  x87_mapped p s = true /\ x87_room (x87 s) = true /\
  t = set_x87 (read_bytes 10 (bytes s) p :: x87 s) s.
Proof.
  intros Decode Flow p.
  assert (Go : procedure_step rt (hs O) (ins "fld" "t" [mem d b]) s =
      Some (Continue None,t)).
  { assert (Share : shared_line (ins "fld" "t" [mem d b])) by (intros rt' h' s'; reflexivity).
    rewrite Share. unfold run_flow in Flow. cbn [forward] in Flow.
    destruct (flow_step rt (hs O) (ins "fld" "t" [mem d b]) s)
      as [[[dst u] [|c rest]]|]; try discriminate.
    injection Flow as -> ->. reflexivity. }
  apply (fldt_ok _ _ _ _ _ _ _ _ Decode) in Go.
  destruct Go as (Map & Room & _ & Result). exact (conj Map (conj Room Result)).
Qed.

Definition red_zone n s :=
  let p := below s (-16) in
  let q := below s (-8) in
  set_bytes (scratch_bytes (bytes s) p q n)
    (set_reg S64 RDX (wrap S64 (low_piece n)) s).

Lemma constant_push rt hs cx n s t :
  run_flow rt hs (x87_push cx (Const n)) s = Some (None,t,[]) ->
  let p := below s (-16) in
  let prepared := red_zone n s in
  x87_mapped p s = true /\ x87_room (x87 s) = true /\
  t = set_x87 (read_bytes 10 (bytes prepared) p :: x87 s) prepared.
Proof.
  intros Run p prepared. cbn [x87_push] in Run.
  rewrite run_flow_app, (checked_flow _ _ _ _ _
    (constant_address cx _ _ _ "d" RDX eq_refl)), record_empty in Run.
  cbn [forward] in Run.
  rewrite store_low in Run.
  set (u := set_reg S64 RDX (wrap S64 (low_piece n)) s).
  fold (low_piece n) u in Run.
  destruct (accessible S64 (below u (-16)) u) eqn:Low; [|discriminate].
  rewrite record_empty, store_high in Run.
  assert (P : below u (-16) = p) by
    (unfold below, u, p; now rewrite get_set_reg_other by discriminate).
  assert (D : get_reg S64 RDX u = wrap S64 (low_piece n)).
  { unfold u. rewrite get_set_reg_same by apply Z.le_refl. apply wrap_wrap. }
  rewrite P, D in Run.
  set (w := set_bytes (write_at S64 (bytes u) p (wrap S64 (low_piece n))) u).
  fold (high_piece n) w in Run.
  destruct (immediate_fits S16 (high_piece n) && accessible S16 (below w (-8)) w);
    [|discriminate].
  rewrite record_empty in Run.
  exact (push_flow rt (fun _ => advance hs (load cx (Const (low_piece n)) L "d") 2)
    (-16) "rsp" (mkAddress RSP (-16)) prepared t eq_refl Run).
Qed.

Lemma red_zone_addresses s :
  16 <= get_reg S64 RSP s ->
  below s (-16) = get_reg S64 RSP s - 16 /\ below s (-8) = below s (-16) + 8.
Proof.
  intro Enough. pose proof (get_reg_range S64 RSP s) as Range.
  unfold below, wrap. rewrite !Z.mod_small by lia. split; lia.
Qed.

Lemma scratch_outside s n :
  16 <= get_reg S64 RSP s ->
  forall a, a < get_reg S64 RSP s - 16 \/ get_reg S64 RSP s - 6 <= a ->
    bytes (red_zone n s) a = bytes s a.
Proof.
  intros Enough a Away. destruct (red_zone_addresses _ Enough) as [P Q].
  unfold red_zone. rewrite Q, P. cbn [bytes set_bytes].
  unfold scratch_bytes, write_at.
  rewrite !write_bytes_outside by (change (Z.of_nat (size_bytes S16)) with 2;
    change (Z.of_nat (size_bytes S64)) with 8; lia). reflexivity.
Qed.

(** ## The value ready for the transfer

    A missing slot or an invalid displacement stops execution
    before the transfer. When it reaches the transfer, execution
    has put the right bits on top of the original stack. *)

Definition pushed_word cx v s :=
  match v with
  | Tmp d =>
      match slot cx (KTmp d) with
      | Some off =>
          match memory_operand (mem (-off) "rbp") with
          | Some a => Some (read_bytes 10 (bytes s) (effective_address a s))
          | None => None
          end
      | None => None
      end
  | Const n => Some (n mod 2 ^ 80)
  | Global _ => None
  end.

Definition extended_value em ac u v :=
  match ac with
  | AStore Wx _ src _ =>
      x87_room (x87 u) = true /\
      exists w, pushed_word (reuse_context em) src u = Some w /\ x87 v = w :: x87 u
  | _ => u = v
  end.

Record extended_ready em ac u v : Prop := {
  extended_register : forall r, r <> RDX -> get_reg S64 r v = get_reg S64 r u;
  extended_mapping : mapped v = mapped u;
  extended_scratch : 16 <= get_reg S64 RSP u ->
    forall a, a < get_reg S64 RSP u - 16 \/ get_reg S64 RSP u - 6 <= a ->
      bytes v a = bytes u a;
  extended_bits : 16 <= get_reg S64 RSP u -> extended_value em ac u v
}.

Local Lemma tmp_flow rt hs d b s t :
  run_flow rt hs [ins "fld" "t" [mem d b]] s = Some (None,t,[]) ->
  exists a, memory_operand (mem d b) = Some a /\ x87_room (x87 s) = true /\
    t = set_x87 (read_bytes 10 (bytes s) (effective_address a s) :: x87 s) s.
Proof.
  intro Flow. destruct (memory_operand (mem d b)) as [a|] eqn:Dec.
  - destruct (push_flow _ _ _ _ _ _ _ Dec Flow) as (_ & Room & State). now exists a.
  - assert (No : flow_step rt (hs O) (ins "fld" "t" [mem d b]) s = None).
    { unfold flow_step. cbn [check_step ins]. change (decode_line _) with (@None instr).
      cbn [extra_step ins mem]. unfold x87_move. unfold mem in Dec. rewrite Dec. reflexivity. }
    unfold run_flow in Flow. cbn [forward] in Flow. rewrite No in Flow. discriminate.
Qed.

Lemma extended_prepare rt hs em ac x need u v :
  extended_payload ac x need ->
  run_flow rt hs (local_extended_setup em ac) u = Some (None,v,[]) ->
  extended_ready em ac u v.
Proof.
  intros Extended Run. destruct Extended as [d delta dst|delta src dst].
  - injection Run as <-. constructor; intros; reflexivity.
  - cbn [local_extended_setup] in Run. destruct src as [d|n|g].
    + unfold x87_push, with_slot in Run.
      destruct (slot (reuse_context em) (KTmp d)) as [off|] eqn:Slot; [|discriminate].
      destruct (tmp_flow _ _ _ _ _ _ Run) as (a & Decode & Room & ->).
      constructor; try solve [intros; reflexivity].
      intro Enough. split; [exact Room|]. cbn [pushed_word]. rewrite Slot, Decode.
      eexists. now split.
    + destruct (constant_push _ _ _ _ _ _ Run) as (_ & Room & ->).
      constructor.
      * intros r Other. apply get_set_reg_other. exact Other.
      * reflexivity.
      * exact (scratch_outside u n).
      * intro Enough. split; [exact Room|]. exists (n mod 2 ^ 80).
        split; [reflexivity|]. cbn [x87 set_x87].
        destruct (red_zone_addresses _ Enough) as [_ Q].
        unfold red_zone. cbn [bytes set_bytes]. now rewrite Q, scratch_read.
    + discriminate.
Qed.

Lemma extended_arrival rt hs entry code s first em ac x need n v :
  extended_payload ac x need ->
  extended_at code first em ac x need ->
  arrives rt hs entry code s n (first + List.length (local_extended_setup em ac)) v ->
  exists k u, n = (k + List.length (local_extended_setup em ac))%nat /\
    arrives rt hs entry code s k first u /\ extended_ready em ac u v.
Proof.
  intros Extended (_ & Here & _) Seen.
  destruct (placed_split _ _ _ _ Here) as [Moves _].
  assert (Shape : Forall instruction_only (local_extended_setup em ac) /\
    Forall shared_line (local_extended_setup em ac)).
  { destruct Extended as [ |delta [d|word|g] dst]; cbn [local_extended_setup x87_push].
    all: try (unfold with_slot; destruct (slot _ _)).
    all: cbn [load class_half]; split;
      repeat first [apply Forall_nil | apply Forall_cons]; try exact I;
      intros rt' h' s'; reflexivity. }
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Moves (proj1 Shape) (proj2 Shape) Seen)
    as (k & u & Count & At & Flow).
  exists k,u. split; [exact Count|]. split; [exact At|].
  exact (extended_prepare _ _ _ _ _ _ _ _ Extended Flow).
Qed.

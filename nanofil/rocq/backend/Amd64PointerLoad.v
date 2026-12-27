(** A checked pointer load must return the address from the object
    and the [[capability]] from its [[aux]] slot. We follow the
    instructions that assemble this pair and save it in the frame.
    A failed [[check]] must skip even the first shadow read. *)

From Stdlib Require Import Ascii String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Ops Semantics.
From Backend Require Import Text Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flight Amd64Access
  Amd64Flow Amd64PointerCheck Amd64Shadow Amd64ShadowRead.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address word

    The lookup leaves the address in the accumulator and the lower
    bound in the source index register. The last effect reads the
    primary word and moves the lower to its usual register. *)

Lemma address_read rt hs cx b index s a :
  get_reg S64 RAX s = a -> accessible S64 a s = true ->
  let u := set_reg S64 RAX (read_at S64 (bytes s) a) s in
  run_flow rt hs (pointer_load_effect cx b index AddressRead) s =
    Some (None,set_reg S64 RCX (get_reg S64 RSI s) u,[]).
Proof.
  intros A M u. apply checked_flow.
  assert (W : effective_address (mkAddress RAX 0) s = a).
  { unfold effective_address. cbn [address_base address_displacement].
    rewrite Z.add_0_r, wrap_small by apply get_reg_range. exact A. }
  assert (Load : check_step (hs O) (ins "mov" "q" [mem 0 "rax"; reg "rax"]) s =
      Some (None,u)).
  { change (match step (hs O) (ILoad S64 (mkAddress RAX 0) RAX) s with
            | Next t => Some (@None string,t) | _ => None end = Some (None,u)).
    cbn [step]. now rewrite W, M. }
  cbn [pointer_load_effect run_check]. now rewrite Load.
Qed.

(** The raw protocol never calls a helper. It leaves all bytes
    unchanged, including the two slots it will use for the result. *)
Theorem load_effects_correct rt hs cx b index s m a base lower :
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  ready cx s m a S64 -> shadow_at s base a lower ->
  exists t,
    run_flow rt hs (flat_map (pointer_load_effect cx b index) load_effects) s =
      Some (None,t,[]) /\
    get_reg S64 RAX t = load_bytes m a 8 /\ get_reg S64 RCX t = lower /\
    bytes t = bytes s /\ mapped t = mapped s /\
    forall g, g <> RAX -> g <> RCX -> g <> RDX -> g <> RSI -> regs t g = regs s g.
Proof.
  intros A C Range [M [_ Word]] S.
  destruct (shadow_read_correct rt hs cx b index s a base lower A C Range S)
    as [u [Read [I [B [Map G]]]]].
  assert (At : get_reg S64 RAX u = a).
  { unfold get_reg. rewrite G by discriminate. exact A. }
  assert (Mt : accessible S64 a u = true).
  { unfold accessible. now rewrite Map. }
  set (v := set_reg S64 RAX (read_at S64 (bytes u) a) u).
  exists (set_reg S64 RCX (get_reg S64 RSI u) v).
  split.
  - cbn [load_effects flat_map]. rewrite app_nil_r, app_assoc.
    exact (flow_continue rt hs _ _ _ _ _ [] [] None Read
      (address_read rt _ cx b index u a At Mt)).
  - unfold v. rewrite get_set_reg_other by discriminate.
    rewrite !get_set_reg_same by reflexivity.
    rewrite wrap_small by apply read_at_range. rewrite wrap_small by apply get_reg_range.
    rewrite !bytes_set_reg, !mapped_set_reg, B, Map. split; [exact Word|].
    split; [exact I|]. split; [reflexivity|]. split; [reflexivity|].
    intros g X C' D J. now rewrite !regs_set_reg_other, G by assumption.
Qed.

(** ## Saving the result

    The destination has one slot for its address and another for
    its root. We describe every byte after these writes so the next
    instruction can still use any other live slots. *)

Definition loaded_ptr (m : Memory.mem) a := mkPtr (load_bytes m a 8) (aux_at m a).

Record load_result cx s t d off root (x : ptr) symbols : Prop := {
  result_pair : pointer_slot cx t d (ptr_addr x) (native_lower symbols (ptr_cap x));
  result_address : get_reg S64 RAX t = ptr_addr x;
  result_lower : get_reg S64 RCX t = native_lower symbols (ptr_cap x);
  result_bytes : bytes t = flight_bytes s off root (ptr_addr x) (native_lower symbols (ptr_cap x));
  result_map : mapped t = mapped s;
  result_keeps : forall g, g <> RAX -> g <> RCX -> g <> RDX -> g <> RSI -> regs t g = regs s g
}.

Theorem raw_pointer_load_correct rt hs cx b index s m a base p d off root symbols :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root -> off <> root ->
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base -> 16 <= base < 2 ^ 48 ->
  ready cx s m a S64 -> shadow_at s base a (native_lower symbols (aux_at m a)) ->
  exists t, run_flow rt hs (raw_access cx b index
              (ALoadPointer d 0 load_effects (AtValue (Tmp p)))) s = Some (None,t,[]) /\
            load_result cx s t d off root (loaded_ptr m a) symbols.
Proof.
  intros L E F P Q N A C Range Ready Shadow.
  destruct (load_effects_correct rt hs cx b index s m a base _ A C Range Ready Shadow)
    as [u [Load [X [Y [B [M G]]]]]].
  assert (R : regs u RBP = regs s RBP) by (apply G; discriminate).
  pose proof (frame_placed_preserved cx s u F R M) as Placed.
  set (code := flat_map (pointer_load_effect cx b index) load_effects).
  destruct (flight_store_correct cx u d off root (advance hs code) L E Placed P Q N)
    as [t [Save [Pair [Bytes [Map Reg]]]]].
  exists t. split.
  - exact (flow_continue rt hs code (flight_store cx d) s u t [] [] None
      Load (checked_flow _ _ _ _ _ Save)).
  - rewrite X, Y in Pair, Bytes. constructor.
    + exact Pair.
    + unfold get_reg. rewrite Reg. exact X.
    + unfold get_reg. rewrite Reg. exact Y.
    + unfold flight_bytes, slot_address in Bytes. now rewrite B, R in Bytes.
    + now rewrite Map.
    + intros g J K D I. rewrite Reg. now apply G.
Qed.

(** Updating the IR environment leaves every live integer outside
    the two destination slots available for the next instruction. *)
Lemma load_result_represents cx s t d off root x symbols live e :
  slots_laid_out cx ->
  slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root ->
  load_result cx s t d off root x symbols -> represents cx live e s ->
  represents cx (live_after_flight cx live d) (put d (Values.WPtr x) e) t.
Proof.
  intros L P Q [_ _ _ B _ G].
  eapply represents_after_flight; [exact L|exact P|exact Q| |exact B].
  apply G; discriminate.
Qed.

(** ## The fused instruction

    The check branches past the entire protocol on failure. Neither
    of the two local branches in the shadow lookup can intercept a
    jump to the failure block. *)

Lemma avoids_pointer_load cx b index p d :
  avoids (failure_label_aligned cx 8 Read 8) (raw_access cx b index
    (ALoadPointer d 0 load_effects (AtValue (Tmp p)))) = true.
Proof.
  cbn [raw_access load_effects flat_map pointer_load_effect].
  unfold flight_store, slot_store, with_slot, avoids, failure_label_aligned.
  cbn [aux_of_lower app forallb label ins ins0 rights_write andb].
  rewrite (local_not_failure cx b index "nolower" false "r"%char)
    by (reflexivity || discriminate).
  rewrite (local_not_failure cx b index "have" false "e"%char)
    by (reflexivity || discriminate).
  destruct (slot cx (KTmp d)), (slot cx (KLower (KTmp d))); reflexivity.
Qed.

Definition fused_pointer_load cx b i p side d :=
  inst_lines cx b i (PInst (FFused (aligned_check side 8 Read 8)
    (ALoadPointer d 0 load_effects (AtValue (Tmp p))))).

(** The shadow relation and destination slots are needed only if
    the IR accepts the access. In particular a null capability can
    fail without a mapped header or even a mapped address. *)
Theorem fused_pointer_load_correct rt hs cx b i s m p a base c side d off root symbols :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a 8 base c side ->
  (access_res m a c 8 Read 8 = Some ok ->
    slot cx (KTmp d) = Some off /\ slot cx (KLower (KTmp d)) = Some root /\
    off <> root /\ shadow_at s base a (native_lower symbols (aux_at m a))) ->
  exists t, let run := run_flow rt hs (fused_pointer_load cx b i p side d) s in
    match access_res m a c 8 Read 8 with
    | Some (RVal _) =>
        run = Some (None,t,[]) /\
        Ops.pointer_load_effects m a load_effects = Some (loaded_ptr m a) /\
        load_result cx s t d off root (loaded_ptr m a) symbols
    | Some (RTrap _) =>
        run = Some (Some (failure_label_aligned cx 8 Read 8),t,[]) /\
        bytes t = bytes s /\ scratch_only s t /\
        get_reg S64 RAX t = a /\ get_reg S64 RCX t = base
    | _ => False
    end.
Proof.
  intros L E F Ptr Obj Valid.
  set (xs := prefix_lines_aligned cx p side 8 Read 8).
  set (ys := raw_access cx b (decimal i) (ALoadPointer d 0 load_effects (AtValue (Tmp p)))).
  assert (Code : fused_pointer_load cx b i p side d = xs ++ ys).
  { unfold fused_pointer_load, xs, ys, prefix_lines_aligned. destruct side;
      cbn [aligned_check inst_lines access_place]; now rewrite app_assoc. }
  rewrite Code.
  destruct (pointer_prefix rt hs cx s m p a base c side Read L E F Ptr Obj)
    as [u [Keep [B [A [C H]]]]].
  destruct (access_res m a c 8 Read 8) as [[[]|why|why]|] eqn:Access; try contradiction.
  - destruct (Valid eq_refl) as [P [Q [N S]]]. destruct Keep as [M G].
    destruct H as [Run [Ready [Range _]]].
    assert (R : regs u RBP = regs s RBP) by (apply G; discriminate).
    pose proof (frame_placed_preserved cx s u F R M) as Placed.
    pose proof (shadow_kept s u _ _ _ B M S) as Shadow.
    destruct (raw_pointer_load_correct rt (advance hs xs) cx b (decimal i) u m
      a base p d off root symbols L E Placed P Q N A C Range Ready Shadow)
      as [t [Load [Pair X Y Bytes Map Reg]]].
    exists t. split; [exact (flow_continue rt hs xs ys s u t [] [] None Run Load)|].
    split; [reflexivity|]. constructor; try assumption.
    + unfold flight_bytes, slot_address in Bytes. now rewrite B, R in Bytes.
    + now rewrite Map.
    + intros g J K D I. now rewrite Reg, G by assumption.
  - exists u. split; [|auto]. apply flow_exit with (t := u); [exact H|].
    apply avoids_pointer_load.
Qed.

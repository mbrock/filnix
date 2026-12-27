(** A pointer load looks up the [[lower]] bound before reading
    the address word. The lookup can skip a missing array or
    follow a tagged entry to a box. None of those instructions
    changes the address in the accumulator.

    We locate the instruction that reads through that address
    and carry the permission from the start of the access to
    this instruction in the loop trace. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Access Amd64Guarded Amd64Gimso
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopPointerEntry
  Amd64LoopPointerPath Amd64LoopPointerVisit Amd64AllocatedHome Amd64AllocatedPointerLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The instructions before the address read

    The lookup uses two scratch registers. We keep track of
    the checked pointer and the entire byte map while executing
    this prefix. *)

Definition shadow_prefix cx b index :=
  pointer_load_effect cx b index AuxRead ++ pointer_load_effect cx b index LowerResolve.

Definition load_input s :=
  (get_reg S64 RAX s, get_reg S64 RCX s, bytes s, mapped s).

Lemma lookup_keeps cx b index : Forall (preserves load_input) (shadow_prefix cx b index).
Proof.
  unfold shadow_prefix, pointer_load_effect, aux_of_lower.
  repeat first [apply Forall_nil | apply Forall_cons].
  all: intros rt h s action t Step; try (injection Step as _ <-; reflexivity).
  all: cbn [procedure_step ins] in Step.
  - unfold flow_step in Step. cbn [check_step extra_step ins mem reg] in Step.
    change (Amd64Asm.decode_line _) with (Some (ILoad S64 (mkAddress RCX (-8)) RDX)) in Step.
    cbn [step] in Step.
    destruct (accessible _ _ _) in Step; [injection Step as _ <-; reflexivity|discriminate].
  - change (match indexed_move false (LInt 0) "rdx" "rsi" "rsi" s with
            | Some (dst,v,[]) => Some (Continue dst,v)
            | _ => None end = Some (action,t)) in Step.
    unfold indexed_move in Step.
    destruct (indexed_address _ _ _ _) in Step; [|discriminate].
    change (Amd64Asm.sized_register _ _) with (Some RSI) in Step.
    destruct (accessible _ _ _) in Step; [injection Step as _ <-; reflexivity|discriminate].
  - unfold flow_step in Step. cbn [check_step extra_step ins mem reg] in Step.
    change (Amd64Asm.decode_line _) with (Some (ILoad S64 (mkAddress RSI 8) RSI)) in Step.
    cbn [step] in Step.
    destruct (accessible _ _ _) in Step; [injection Step as _ <-; reflexivity|discriminate].
Qed.

Definition load_tail rc b index d :=
  pointer_load_effect (rc_cx rc) b index AddressRead ++ rflight_store rc d.

Lemma pointer_load_lines rc b index p d :
  rraw_access rc b index (ALoadPointer d 0 load_effects (AtValue (Tmp p))) =
    shadow_prefix (rc_cx rc) b index ++ load_tail rc b index d.
Proof. reflexivity. Qed.

Lemma finish_straight rc b index d l root :
  pointer_destination rc d l root -> Forall straight (load_tail rc b index d).
Proof.
  intros [Loc [Slot _]]. pose proof (home_cases _ _ _ Loc) as Home.
  unfold load_tail, rflight_store, rstore_key, slot_store, with_slot. rewrite Slot.
  destruct l as [r|off|]; [| |contradiction].
  - rewrite Home. repeat constructor.
  - destruct Home as [Reg Key]. rewrite Reg, Key. repeat constructor.
Qed.

Lemma payload_read rt h s action t :
  procedure_step rt h (ins "mov" "q" [mem 0 "rax"; reg "rax"]) s = Some (action,t) ->
  let a := get_reg S64 RAX s in
  accessible S64 a s = true /\ get_reg S64 RAX t = read_at S64 (bytes s) a.
Proof.
  intro Step. cbn [procedure_step ins] in Step. unfold flow_step in Step.
  cbn [check_step extra_step ins mem reg] in Step.
  change (Amd64Asm.decode_line _) with (Some (ILoad S64 (mkAddress RAX 0) RAX)) in Step.
  cbn [step] in Step. unfold effective_address in Step.
  cbn [address_base address_displacement] in Step.
  rewrite Z.add_0_r, wrap_small in Step by apply get_reg_range.
  destruct (accessible _ _ _) eqn:Acc in Step; [|discriminate].
  injection Step as _ <-. split; [exact Acc|].
  rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range.
Qed.

(** ## The address word in the trace

    We identify the read by its position after the shadow lookup.
    The whole sequence may execute many times. Once we find its
    latest entry, every event before this read preserves the address
    and the bytes at that entry. *)

Theorem load_visit fuel rt hs entry code s why t tr n out lo rc b index d l root p :
  let cx := rc_cx rc in
  let raw := rraw_access rc b index (ALoadPointer d 0 load_effects (AtValue (Tmp p))) in
  let hi := lo + List.length raw in
  let pos := lo + List.length (shadow_prefix cx b index) in
  pointer_destination rc d l root ->
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  placed_at code lo raw -> single_entry code entry lo hi = true ->
  nth_error tr n = Some (Z.of_nat pos,out) ->
  exists k first,
    k <= n /\ nth_error tr k = Some (Z.of_nat lo,first) /\
    stays_inside lo hi tr (S k) n /\
    load_input (at_event s tr n) = load_input (at_event s tr k) /\
    accessible S64 (get_reg S64 RAX (at_event s tr k)) (at_event s tr k) = true /\
    get_reg S64 RAX out = read_at S64 (bytes (at_event s tr k)) (get_reg S64 RAX (at_event s tr k)).
Proof.
  intros cx raw hi pos Dest Run Placed Safe Seen.
  assert (Body : raw = shadow_prefix cx b index ++ load_tail rc b index d)
    by apply pointer_load_lines.
  assert (Size : hi = pos + List.length (load_tail rc b index d)).
  { unfold hi, pos. now rewrite Body, length_app, Nat.add_assoc. }
  assert (Inside : lo <= pos < hi).
  { rewrite Size. change (lo <= pos < pos + S (S (List.length (rflight_store rc d)))).
    unfold pos. lia. }
  destruct (loop_visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Safe Inside Seen)
    as (k & first & Before & At & Stay).
  exists k,first. split; [exact Before|]. split; [exact At|]. split; [exact Stay|].
  rewrite Body in Placed. rewrite Size in Stay.
  pose proof (through_prefix load_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Run Placed (lookup_keeps _ _ _) (finish_straight _ _ _ _ _ _ Dest)
    Before At Stay (Nat.le_refl pos) Seen) as Same.
  split; [exact Same|].
  assert (Line : nth_error code pos = Some (ins "mov" "q" [mem 0 "rax"; reg "rax"])).
  { apply Placed. rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag. }
  destruct (Amd64LoopPredecessor.loop_event_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Seen Line) as [action Step].
  pose proof (payload_read _ _ _ _ _ Step) as Read.
  unfold load_input in Same. injection Same as Address _ Bytes Map.
  unfold at_event, accessible in *. now rewrite Address, Bytes, Map in Read.
Qed.

(** We now trace the address back to the [[check]] that covers
    this operand. The permission applies to the actual address
    at the read, and the result comes from the bytes that were
    present at the check. *)
Theorem load_authorized fuel rt hs entry pre rc b index p d l root side size rights al
    post s why t tr n out :
  let cx := rc_cx rc in
  let raw := rraw_access rc b index (ALoadPointer d 0 load_effects (AtValue (Tmp p))) in
  let prefix := guard_lines cx side size rights al in
  let code := pre ++ prefix ++ raw ++ post in
  let lo := List.length pre + List.length prefix in
  let hi := lo + List.length raw in
  let pos := lo + List.length (shadow_prefix cx b index) in
  pointer_destination rc d l root ->
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  single_entry code entry lo hi = true ->
  nth_error tr n = Some (Z.of_nat pos,out) ->
  exists k first,
    k <= n /\ nth_error tr k = Some (Z.of_nat lo,first) /\
    stays_inside lo hi tr (S k) n /\
    forall failure m a base c,
      let j := guard_start k prefix in
      let u := at_event s tr j in
      let v := at_event s tr n in
      guarded rt (flags_from hs j (List.length pre)) u prefix raw failure
        m a base c size rights al Validate.XPtr Read ->
      access_res m a c size rights al = Some ok /\
      authorized m c Validate.XPtr Read v /\
      get_reg S64 RAX v = a /\ get_reg S64 RCX v = base /\
      bytes v = bytes u /\ accessible S64 a v = true /\
      get_reg S64 RAX out = read_at S64 (bytes u) a.
Proof.
  intros cx raw prefix code lo hi pos Dest Run Safe Seen.
  assert (Placed : placed_at code lo raw).
  { unfold code, lo. rewrite (app_assoc pre prefix (raw ++ post)), <- length_app.
    apply placed_in_piece. }
  destruct (load_visit fuel rt hs entry code s why t tr n out lo rc b index d l root p
    Dest Run Placed Safe Seen) as (k & first & Before & At & Stay & Same & Acc & Result).
  exists k,first. split; [exact Before|]. split; [exact At|]. split; [exact Stay|].
  intros failure m a base c j u v Guard.
  destruct (visit_authorized fuel rt hs entry pre cx side size rights al raw post
    s why t tr k first failure m a base c Validate.XPtr Read Run At Guard)
    as (_ & _ & Pass & A & B & Bytes & Auth).
  fold prefix j u in Bytes. fold v in Same.
  unfold load_input in Same. injection Same as R C D M.
  unfold authorized, accessible in *.
  rewrite R, C, D, M, <- A, <- Bytes. rewrite <- A in Pass. auto 8.
Qed.

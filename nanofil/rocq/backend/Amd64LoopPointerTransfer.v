(** An ordinary pointer access moves two words between memory
    and registers. A shadow entry can also point to a box.
    An atomic access hands the operation to a runtime helper.

    We locate each such instruction in the output of the
    register allocator. When a loop reaches that position,
    we recover the guard from the same visit and describe
    what the instruction did at its actual operands. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Access Amd64Guarded Amd64Gimso
  Amd64Procedure Amd64ProcedureLoop Amd64LoopPredecessor Amd64LoopGuard
  Amd64LoopPointerEntry Amd64LoopPointerVisit Amd64LoopPointerLoad
  Amd64Atomic Amd64AllocatedAtomicStore Amd64PointerCas.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Positions in the emitted code

    We count the lines in each setup because a register, a
    spill and a constant can need different instructions.
    The offsets include any labels that the runner skips. *)

Inductive transfer :=
  | ReadShadow | ReadBox | ReadAddress | WriteShadow | WriteAddress
  | CallLoad | CallStore | CallExchange.

Definition transfer_line tr :=
  match tr with
  | ReadShadow => ins "mov" "q" [mem_index 0 "rdx" "rsi"; reg "rsi"]
  | ReadBox => ins "mov" "q" [mem 8 "rsi"; reg "rsi"]
  | ReadAddress => ins "mov" "q" [mem 0 "rax"; reg "rax"]
  | WriteShadow => ins "mov" "q" [reg "rsi"; mem_index 0 "rdx" "r8"]
  | WriteAddress => ins "mov" "q" [reg "r9"; mem 0 "rax"]
  | CallLoad => ins0 "call" [plt atomic_load_symbol]
  | CallStore => ins0 "call" [plt atomic_store_symbol]
  | CallExchange => ins0 "call" [plt cas_symbol]
  end.

Definition before_writes rc b index v p :=
  flat_map (rpointer_store_effect rc b index v (Tmp p))
    [AuxEnsure; LowerBarrier; RootedReload].

Inductive transfer_at (rc : rctx) (b : name) (index : string) : access -> nat -> transfer -> Prop :=
| ShadowAt d p : transfer_at rc b index
    (ALoadPointer d 0 load_effects (AtValue (Tmp p))) 6 ReadShadow
| BoxAt d p : transfer_at rc b index
    (ALoadPointer d 0 load_effects (AtValue (Tmp p))) 10 ReadBox
| AddressAt d p : transfer_at rc b index
    (ALoadPointer d 0 load_effects (AtValue (Tmp p))) 15 ReadAddress
| LowerWriteAt v p : transfer_at rc b index
    (AStorePointer 0 v (AtValue (Tmp p)) Validate.store_effects)
    (List.length (before_writes rc b index v p)) WriteShadow
| AddressWriteAt v p : transfer_at rc b index
    (AStorePointer 0 v (AtValue (Tmp p)) Validate.store_effects)
    (S (List.length (before_writes rc b index v p))) WriteAddress
| LoadCallAt d p : transfer_at rc b index
    (ALoadPointer d 0 Validate.atomic_load_effects (AtValue (Tmp p)))
    (List.length (atomic_load_setup_lines (rc_cx rc))) CallLoad
| StoreCallAt v p : transfer_at rc b index
    (AStorePointer 0 v (AtValue (Tmp p)) Validate.atomic_store_effects)
    (List.length (atomic_moves rc v)) CallStore
| ExchangeCallAt d p e v : transfer_at rc b index
    (ACas d P CasP 0 (AtValue (Tmp p)) e v)
    (List.length (cas_setup_lines rc e v)) CallExchange.

Lemma write_lines rc b index v p :
  rraw_access rc b index (AStorePointer 0 v (AtValue (Tmp p)) Validate.store_effects) =
    before_writes rc b index v p ++ [transfer_line WriteShadow; transfer_line WriteAddress].
Proof.
  unfold before_writes. cbn [rraw_access Validate.store_effects flat_map].
  now rewrite <- !app_assoc.
Qed.

Lemma store_call_lines rc b index v p :
  rraw_access rc b index (AStorePointer 0 v (AtValue (Tmp p)) Validate.atomic_store_effects) =
    atomic_moves rc v ++ [transfer_line CallStore].
Proof.
  cbn [rraw_access Validate.atomic_store_effects flat_map]. rewrite app_nil_r.
  unfold atomic_moves, rpointer_store_effect. now rewrite <- !app_assoc.
Qed.

Lemma exchange_call_lines rc b index d p e v :
  rraw_access rc b index (ACas d P CasP 0 (AtValue (Tmp p)) e v) =
    cas_setup_lines rc e v ++ transfer_line CallExchange :: cas_return_lines rc d.
Proof.
  unfold rraw_access, rraw_cas, cas_setup_lines, cas_moves, cas_operands.
  now rewrite <- !app_assoc.
Qed.

Lemma transfer_position rc b index ac off op :
  transfer_at rc b index ac off op ->
  nth_error (rraw_access rc b index ac) off = Some (transfer_line op).
Proof.
  intro At. destruct At; try reflexivity.
  - rewrite write_lines, nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - rewrite write_lines, nth_error_app2 by lia.
    rewrite Nat.sub_succ_l, Nat.sub_diag by lia. reflexivity.
  - rewrite store_call_lines, nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - rewrite exchange_call_lines, nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

(** ## The transfer on a particular visit

    The index for the shadow read is in the register about to
    receive the loaded word. We compute the effective address
    from the state before the instruction. A call names the
    helper that returned the recorded state. *)

Definition shadow_word s r :=
  wrap S64 (get_reg S64 RDX s + get_reg S64 r s).

Definition reads_word s t a r :=
  accessible S64 a s = true /\ get_reg S64 r t = read_at S64 (bytes s) a.

Definition writes_word s t a r :=
  accessible S64 a s = true /\ bytes t = write_at S64 (bytes s) a (get_reg S64 r s).

Definition transfer_effect rt op s t :=
  match op with
  | ReadShadow => reads_word s t (shadow_word s RSI) RSI
  | ReadBox => reads_word s t (wrap S64 (get_reg S64 RSI s + 8)) RSI
  | ReadAddress => reads_word s t (get_reg S64 RAX s) RAX
  | WriteShadow => writes_word s t (shadow_word s R8) RSI
  | WriteAddress => writes_word s t (get_reg S64 RAX s) R9
  | CallLoad => call_helper rt atomic_load_symbol s = Some t
  | CallStore => call_helper rt atomic_store_symbol s = Some t
  | CallExchange => call_helper rt cas_symbol s = Some t
  end.

Local Lemma zero_displacement r s :
  effective_address (mkAddress r 0) s = get_reg S64 r s.
Proof.
  unfold effective_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r. apply wrap_small, get_reg_range.
Qed.

Local Lemma called_helper rt h name s action t :
  name <> "filc_optimized_access_check_fail" ->
  procedure_step rt h (ins0 "call" [plt name]) s = Some (action,t) ->
  call_helper rt name s = Some t.
Proof.
  intro Other. rewrite procedure_helper by exact Other.
  destruct (call_helper _ _ _); [|discriminate]. now injection 1 as _ <-.
Qed.

Lemma transfer_operands rt h op s action t :
  procedure_step rt h (transfer_line op) s = Some (action,t) ->
  transfer_effect rt op s t.
Proof.
  intro Step. destruct op; cbn [transfer_effect reads_word writes_word].
  - change (match indexed_move false (LInt 0) "rdx" "rsi" "rsi" s with
            | Some (dst,v,[]) => Some (Continue dst,v)
            | _ => None end = Some (action,t)) in Step.
    unfold indexed_move in Step.
    change (indexed_address _ _ _ _) with
      (Some (wrap S64 (effective_address (mkAddress RDX 0) s + get_reg S64 RSI s))) in Step.
    rewrite zero_displacement in Step. fold (shadow_word s RSI) in Step.
    change (Amd64Asm.sized_register _ _) with (Some RSI) in Step.
    destruct (accessible _ _ _) eqn:Acc in Step; [|discriminate].
    injection Step as _ <-. split; [exact Acc|].
    rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range.
  - cbn [transfer_line procedure_step ins] in Step. unfold flow_step in Step.
    cbn [check_step extra_step ins mem reg] in Step.
    change (Amd64Asm.decode_line _) with (Some (ILoad S64 (mkAddress RSI 8) RSI)) in Step.
    cbn [step] in Step. destruct (accessible _ _ _) eqn:Acc in Step; [|discriminate].
    injection Step as _ <-. split; [exact Acc|].
    rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range.
  - exact (payload_read _ _ _ _ _ Step).
  - change (match indexed_move true (LInt 0) "rdx" "r8" "rsi" s with
            | Some (dst,v,[]) => Some (Continue dst,v)
            | _ => None end = Some (action,t)) in Step.
    unfold indexed_move in Step.
    change (indexed_address _ _ _ _) with
      (Some (wrap S64 (effective_address (mkAddress RDX 0) s + get_reg S64 R8 s))) in Step.
    rewrite zero_displacement in Step. fold (shadow_word s R8) in Step.
    change (Amd64Asm.sized_register _ _) with (Some RSI) in Step.
    destruct (accessible _ _ _) eqn:Acc in Step; [|discriminate].
    injection Step as _ <-. split; [exact Acc|reflexivity].
  - cbn [transfer_line procedure_step ins] in Step. unfold flow_step in Step.
    cbn [check_step extra_step ins mem reg] in Step.
    change (Amd64Asm.decode_line _) with (Some (IStore S64 R9 (mkAddress RAX 0))) in Step.
    cbn [step] in Step. rewrite zero_displacement in Step.
    destruct (accessible _ _ _) eqn:Acc in Step; [|discriminate].
    injection Step as _ <-. split; [exact Acc|reflexivity].
  - refine (called_helper _ _ atomic_load_symbol _ _ _ _ Step). discriminate.
  - refine (called_helper _ _ atomic_store_symbol _ _ _ _ Step). discriminate.
  - refine (called_helper _ _ cas_symbol _ _ _ _ Step). discriminate.
Qed.

Definition transfer_type op :=
  match op with CallExchange => Validate.XCas CasP | _ => Validate.XPtr end.

Definition transfer_rights op :=
  match op with ReadShadow | ReadBox | ReadAddress | CallLoad => Read | _ => Write end.

(** The permission here applies to the pointer at the start of
    this visit. A store can call the runtime before it reloads
    the destination. The effect records the operands after any
    such calls. *)
Theorem transfer_authorized fuel rt hs entry pre rc b index ac off op side size rights al
    post s why t tr n out :
  let cx := rc_cx rc in
  let raw := rraw_access rc b index ac in
  let prefix := guard_lines cx side size rights al in
  let code := pre ++ prefix ++ raw ++ post in
  let lo := List.length pre + List.length prefix in
  let hi := lo + List.length raw in
  let pos := lo + off in
  let x := transfer_type op in
  let need := transfer_rights op in
  transfer_at rc b index ac off op ->
  run_loop fuel rt hs entry code s = Some (why,t,tr) ->
  single_entry code entry lo hi = true ->
  nth_error tr n = Some (Z.of_nat pos,out) ->
  nth_error code pos = Some (transfer_line op) /\
  transfer_effect rt op (at_event s tr n) out /\
  exists k first,
    k <= n /\ nth_error tr k = Some (Z.of_nat lo,first) /\
    stays_inside lo hi tr (S k) n /\
    forall failure m a base c,
      let j := guard_start k prefix in
      let u := at_event s tr j in
      let v := at_event s tr k in
      guarded rt (flags_from hs j (List.length pre)) u prefix raw failure
        m a base c size rights al x need ->
      List.length prefix <= k /\
      (exists start, nth_error tr j = Some (Z.of_nat (List.length pre),start)) /\
      access_res m a c size rights al = Some ok /\
      get_reg S64 RAX v = a /\ get_reg S64 RCX v = base /\
      bytes v = bytes u /\ authorized m c x need v.
Proof.
  intros cx raw prefix code lo hi pos x need Site Run Safe Seen.
  pose proof (transfer_position _ _ _ _ _ _ Site) as RawLine. fold raw in RawLine.
  assert (Placed : placed_at code lo raw).
  { unfold code, lo. rewrite (app_assoc pre prefix (raw ++ post)), <- length_app.
    apply placed_in_piece. }
  pose proof (Placed _ _ RawLine) as Line. split; [exact Line|]. split.
  - assert (Inst : exists op' suffix args, transfer_line op = Ins op' suffix args)
      by (destruct op; do 3 eexists; reflexivity).
    destruct Inst as (op' & suffix & args & Eq). rewrite Eq in Line.
    destruct (loop_event_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Seen Line) as [action Step].
    rewrite <- Eq in Step. exact (transfer_operands _ _ op _ _ _ Step).
  - assert (Bound : off < List.length raw) by (apply nth_error_Some; now rewrite RawLine).
    assert (Inside : lo <= pos < hi) by (unfold pos, hi; lia).
    destruct (region_authorized fuel rt hs entry pre cx side size rights al raw post
      s why t tr n pos out Run Safe Inside Seen) as (k & first & Before & At & Stay & Permit).
    exists k,first. split; [exact Before|]. split; [exact At|]. split; [exact Stay|].
    intros failure m a base c. exact (Permit failure m a base c x need).
Qed.

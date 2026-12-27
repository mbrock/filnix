(** The compiler reports a failed local check with the
    offset, object size and address of a static description.
    If control reaches a block marked unreachable, it sends
    the message and source location to a different handler.

    We verify the arguments and the exit for each call.
    A returning handler reaches the next instruction, a
    trap. There is no successful step from that point. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Emit Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64LoopGuard Amd64AuditLines Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditLocal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Recognizing the reporter

    We recover the name in the RIP-relative address and
    check the complete sequence against the emitted shape.
    The symbol address is an input to the machine model.
    The runtime interprets the description at that address. *)

Definition report_args origin :=
  [ins "mov" "q" [reg "rax"; reg "rdi"];
   ins "mov" "q" [reg "rcx"; reg "rsi"];
   ins "lea" "q" [rip origin; reg "rdx"]].

Definition report_call := ins0 "call" [plt local_reporter].
Definition report_trap := ins0 "ud2" [].
Definition report_prefix cx origin :=
  String.prefix (".L" ++ cx_name cx ++ "..chk.")%string origin.

Definition reporter_at cx code pc :=
  match nth_error code (pc - 1) with
  | Some l =>
      match audit_decode l with
      | Some (Rip origin RDX) =>
          report_prefix cx origin && instructions_before code pc (report_args origin) &&
          instructions_at code pc [report_call; report_trap]
      | _ => false
      end
  | None => false
  end.

Lemma reporter_shape cx code pc :
  reporter_at cx code pc = true ->
  nth_error code pc = Some report_call /\
  nth_error code (S pc) = Some report_trap /\
  exists origin i, pc = S (S (S i)) /\ report_prefix cx origin = true /\
    placed_at code i (report_args origin).
Proof.
  unfold reporter_at. destruct (nth_error _ _) as [l|]; [|discriminate].
  destruct (audit_decode l) as [op|]; [|discriminate].
  destruct op; try discriminate. destruct r; try discriminate.
  rewrite !andb_true_iff, instructions_at_spec, instructions_before_spec.
  intros ((Prefix & (i & Position & Args)) & End).
  split; [pose proof (End 0 report_call eq_refl); now rewrite Nat.add_0_r in H|].
  split; [pose proof (End 1 report_trap eq_refl); now rewrite Nat.add_1_r in H|].
  do 2 eexists. split; [|exact (conj Prefix Args)].
  change (pc = i + 3) in Position. lia.
Qed.

Lemma report_arguments rt hs entry code s n pc v origin :
  placed_at code pc (report_args origin) ->
  arrives rt hs entry code s n (S (S (S pc))) v ->
  exists addr, symbol_address rt origin = Some addr /\
    get_reg S64 RDI v = get_reg S64 RAX v /\
    get_reg S64 RSI v = get_reg S64 RCX v /\
    get_reg S64 RDX v = wrap S64 addr.
Proof.
  intros Args Seen.
  pose proof (Args 0 (ins "mov" "q" [reg "rax";reg "rdi"]) eq_refl) as L0.
  pose proof (Args 1 (ins "mov" "q" [reg "rcx";reg "rsi"]) eq_refl) as L1.
  pose proof (Args 2 (ins "lea" "q" [rip origin;reg "rdx"]) eq_refl) as L2.
  rewrite Nat.add_0_r in L0. rewrite Nat.add_1_r in L1.
  replace (pc + 2) with (S (S pc)) in L2 by lia.
  destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Seen L2)
    as (k & u & _ & Before & Lea).
  destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Before L1)
    as (j & t & _ & Earlier & Size).
  destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Earlier L0)
    as (i & w & _ & _ & Offset).
  change (Some (Continue None,set_reg S64 RDI (get_reg S64 RAX w) w) = Some (Continue None,t)) in Offset.
  change (Some (Continue None,set_reg S64 RSI (get_reg S64 RCX t) t) = Some (Continue None,u)) in Size.
  rewrite (audit_decode_sound rt _ (ins "lea" "q" [rip origin;reg "rdx"]) (Rip origin RDX) u eq_refl) in Lea.
  cbn [audit_step] in Lea. destruct (symbol_address rt origin) as [addr|]; [|discriminate].
  injection Lea as <-. injection Size as <-. injection Offset as <-.
  exists addr. split; [reflexivity|].
  repeat first [rewrite get_set_reg_same by reflexivity|rewrite get_set_reg_other by discriminate].
  repeat rewrite wrap_small by apply get_reg_range.
  repeat split.
Qed.

(** ## Both runtime outcomes

    A helper with no return state ends the run at the
    call. A returning helper can change registers before
    the trap. In either case execution cannot continue
    past the trap into a local load or store. *)

Lemma call_then_trap rt hs entry code s n pc v name :
  name <> "filc_optimized_access_check_fail" ->
  nth_error code pc = Some (ins0 "call" [plt name]) ->
  nth_error code (S pc) = Some report_trap ->
  arrives rt hs entry code s n pc v ->
  (forall t, call_helper rt name v = Some t ->
    arrives rt hs entry code s (S n) (S pc) t /\
    procedure_step rt (hs (S n) (S pc)) report_trap t = None) /\
  forall fuel, run_at fuel rt hs code n pc v = None.
Proof.
  intros Other Call Trap Seen. split.
  - intros t Return. split; [|reflexivity].
    eapply ArriveNext with (dst := None); [exact Seen|exact Call| |reflexivity].
    rewrite (procedure_helper rt _ name _ Other). now rewrite Return.
  - intros [|fuel]; [reflexivity|]. cbn [run_at]. rewrite Call.
    rewrite (procedure_helper rt _ name _ Other).
    destruct (call_helper rt name v) as [t|]; [|reflexivity].
    cbn [option_map next_tick next_pc resume_pc ins0].
    destruct fuel; [reflexivity|]. cbn [run_at]. now rewrite Trap.
Qed.

Theorem reporter_terminal cx rt hs entry code s n pc v :
  reporter_at cx code pc = true ->
  arrives rt hs entry code s n pc v ->
  (exists origin addr, report_prefix cx origin = true /\
    symbol_address rt origin = Some addr /\
    get_reg S64 RDI v = get_reg S64 RAX v /\
    get_reg S64 RSI v = get_reg S64 RCX v /\
    get_reg S64 RDX v = wrap S64 addr) /\
  (forall t, call_helper rt local_reporter v = Some t ->
    arrives rt hs entry code s (S n) (S pc) t /\
    procedure_step rt (hs (S n) (S pc)) report_trap t = None) /\
  forall fuel, run_at fuel rt hs code n pc v = None.
Proof.
  intros Match Seen. destruct (reporter_shape _ _ _ Match) as
    (Call & Trap & origin & start & Index & Prefix & Args).
  split.
  { rewrite Index in Seen.
    destruct (report_arguments _ _ _ _ _ _ _ _ _ Args Seen) as (addr & Registers).
    exists origin,addr. now split. }
  eapply call_then_trap; [discriminate|exact Call|exact Trap|exact Seen].
Qed.

(** ## A reached unreachable instruction

    The compiler passes two constant addresses to the error
    handler. We check the names that the emitter uses for the
    message and the source location. The linkage supplies the
    address of each symbol. *)

Definition error_message cx := unreachable_message_label (cx_name cx).
Definition error_origin cx := origin_label (cx_name cx) "n".

Definition error_args cx :=
  [ins "lea" "q" [rip (error_message cx); reg "rdi"];
   ins "lea" "q" [rip (error_origin cx); reg "rsi"]].

Definition error_at cx code pc :=
  instructions_before code pc (error_args cx) &&
  instructions_at code pc [error_call; report_trap].

Lemma error_shape cx code pc :
  error_at cx code pc = true ->
  nth_error code pc = Some error_call /\
  nth_error code (S pc) = Some report_trap /\
  exists i, pc = S (S i) /\ placed_at code i (error_args cx).
Proof.
  unfold error_at. rewrite andb_true_iff, instructions_at_spec, instructions_before_spec.
  intros ((i & Position & Args) & End).
  split; [pose proof (End 0 error_call eq_refl); now rewrite Nat.add_0_r in H|].
  split; [pose proof (End 1 report_trap eq_refl); now rewrite Nat.add_1_r in H|].
  exists i. split; [|exact Args]. change (pc = i + 2) in Position. lia.
Qed.

Theorem error_terminal cx rt hs entry code s n pc v :
  error_at cx code pc = true ->
  arrives rt hs entry code s n pc v ->
  (exists msg loc, symbol_address rt (error_message cx) = Some msg /\
    symbol_address rt (error_origin cx) = Some loc /\
    get_reg S64 RDI v = wrap S64 msg /\ get_reg S64 RSI v = wrap S64 loc) /\
  (forall t, call_helper rt error_reporter v = Some t ->
    arrives rt hs entry code s (S n) (S pc) t /\
    procedure_step rt (hs (S n) (S pc)) report_trap t = None) /\
  forall fuel, run_at fuel rt hs code n pc v = None.
Proof.
  intros Match Seen. destruct (error_shape _ _ _ Match) as
    (Call & Trap & start & Index & Args).
  split.
  2: { eapply call_then_trap; [discriminate|exact Call|exact Trap|exact Seen]. }
  rewrite Index in Seen.
  pose proof (Args 0 (ins "lea" "q" [rip (error_message cx); reg "rdi"]) eq_refl) as L0.
  pose proof (Args 1 (ins "lea" "q" [rip (error_origin cx); reg "rsi"]) eq_refl) as L1.
  rewrite Nat.add_0_r in L0. rewrite Nat.add_1_r in L1.
  destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Seen L1)
    as (k & u & _ & Before & Loc).
  destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Before L0)
    as (j & t & _ & _ & Msg).
  rewrite (audit_decode_sound rt _ (ins "lea" "q" [rip (error_message cx);reg "rdi"])
    (Rip (error_message cx) RDI) t eq_refl) in Msg.
  rewrite (audit_decode_sound rt _ (ins "lea" "q" [rip (error_origin cx);reg "rsi"])
    (Rip (error_origin cx) RSI) u eq_refl) in Loc.
  cbn [audit_step] in Msg, Loc.
  destruct (symbol_address rt (error_message cx)) as [msg|]; [|discriminate].
  destruct (symbol_address rt (error_origin cx)) as [loc|]; [|discriminate].
  injection Loc as <-. injection Msg as <-. exists msg,loc.
  rewrite get_set_reg_other by discriminate. rewrite !get_set_reg_same by reflexivity.
  repeat split.
Qed.

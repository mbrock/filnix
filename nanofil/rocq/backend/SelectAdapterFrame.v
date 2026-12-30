(** A generic call saves two return addresses. The body returns to the
    adapter, which restores RBX and returns to the calling instruction.
    Only the caller contributes a frame to the collector's list. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop Amd64File Amd64LoopGuard Located LocatedAllocation
  Amd64AuditCompiler Amd64StaticUsesLines Gimso SelectRep SelectStack SelectCall SelectReturn SelectRelease SelectDriver.
From Backend Require SelectResult SelectWindows EmitThunk SelectThunkExit SelectHomes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition result_home pm rc d := match d with
  | SelectResult.Pair n => exists r off, nm_find n (rc_reg rc) = Some r /\ temp_is_w rc n = false /\
      slot (rc_cx rc) (KLower (KTmp n)) = Some off /\ pm_home pm n = HReg r /\ pm_lower pm n = HSlot off /\
      In (n,P) (pm_temps pm)
  | SelectResult.Plain None => True
  | SelectResult.Plain (Some n) => exists r, nm_find n (rc_reg rc) = Some r /\ pm_home pm n = HReg r /\
      In (n,if temp_is_w rc n then W else L) (pm_temps pm) end.

Definition call_home pm rc d := result_home pm rc d \/ match d with
  | SelectResult.Plain None => False
  | SelectResult.Plain (Some n) => exists e, nm_find n (rc_reg rc) = None /\
      slot (rc_cx rc) (KTmp n) = Some e /\ pm_home pm n = HSlot e /\
      In (n,if temp_is_w rc n then W else L) (pm_temps pm)
  | SelectResult.Pair n => exists e off, nm_find n (rc_reg rc) = None /\
      slot (rc_cx rc) (KTmp n) = Some e /\ pm_home pm n = HSlot e /\ temp_is_w rc n = false /\
      slot (rc_cx rc) (KLower (KTmp n)) = Some off /\ pm_lower pm n = HSlot off /\ e <> off /\
      In (n,P) (pm_temps pm) end.

(** A direct call can fall through to the next item. The fast branch
    of an indirect call jumps over the generic branch to reach it. *)
Definition channel_exit md outputs lf cs last :=
  (ordinary_cut outputs md last /\
   forall st m fuel, exists x, site outputs md x (mkLConfig (with_store lf st) cs m fuel) last) \/
  exists name dst, nth_error (output_lines outputs) last = Some (ins0 "jmp" [sym name]) /\
    cuts outputs md last = false /\ label_pc (output_lines outputs) name = Some dst /\
    ordinary_cut outputs md dst /\
    forall st m fuel, exists x, site outputs md x (mkLConfig (with_store lf st) cs m fuel) dst.

Lemma channel_member md os lf cs last : channel_exit md os lf cs last -> In (IFunc (lf_fn lf)) md.
Proof.
  intro Exit. set (m := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None)).
  assert (Site : exists pc x, site os md x (mkLConfig lf cs m 0) pc).
  { destruct lf as [f st locals doom pt]. destruct Exit as [[_ At]|(n & pc & _ & _ & _ & _ & At)];
      eexists; exact (At st m 0). }
  destruct Site as (pc & item & X & Fn & _). change (lf_fn lf = fn item) in Fn. rewrite Fn.
  exact (nth_error_In _ _ (proj1 (SelectWindows.item_facts _ _ X))).
Qed.

Definition converted_pending r t := let dst := result_words r in let src := return_words t in
  mkPending r (if same_words dst src then None else Some (dst,src)).

(** Each of the 32 cells can supply two pointer words. Four words fit
    in registers, so the adapter reserves at most 480 bytes below RBX. *)
Definition adapter_link md outer cs parent before ls caller s pop :=
  suspended md outer cs parent before ls caller (set_reg S64 RBX (get_reg S64 RBX before) s) s /\
  0 <= pop <= 480 /\ pop mod 16 = 0 /\
  stack s + pop + 24 = stack before /\ get_reg S64 RBX s = tls parent /\
  read_at S64 (bytes s) (stack s+pop+8) = get_reg S64 RBX before.

Definition adapter_window md os {rt} (a : addresses rt (output_lines os)) lf cs caller d f s resume :=
  let code := output_lines os in let r := SelectResult.result_binding caller d in
  let '(need,results) := Abi.generic_result r in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  (List.length (fn_params f) <= 32)%nat /\
  (Forall (fun p => In (fst p) [W;L;P]) (fn_params f) \/ map fst (fn_params f) = [P;Double]) /\
  exists res done retok exc finish last,
    Abi.adapter_return (fn_ret f) = Some res /\ ar_return res = Registers /\
    In (fn_ret f) [RVoid; RClass W; RClass L; RClass P] /\
    (resume < List.length code)%nat /\ caller_pc s = address_of a resume /\
    (last < List.length code)%nat /\ read_at S64 (bytes s) (stack s+pop+16) = address_of a last /\
    let body := tl (generic_entry_call res pop done) ++ [ins "pop" "q" [reg "rbx"]; ins0 "ret" []] in
    let tail := [ins "test" "b" [imm 1; reg "al"]; ins0 "jnz" [sym exc]] ++
      rgeneric_results caller need results retok ++ [label finish] in
    placed_at code resume body /\ placed_at code last tail /\
    (forall j, (resume <= j < resume + List.length body)%nat -> cuts os md j = false) /\
    (forall j, (last <= j < last + List.length tail)%nat -> cuts os md j = false) /\
    channel_exit md os lf cs (last + List.length tail)%nat.

(** The thunk saves the caller's registers before it enters the
    adapter. The adapter then saves its own three registers above
    the private body's incoming stack arguments. *)
Definition thunk_link md outer cs parent before ls caller entry mid s outgoing alloc pop :=
  suspended md outer cs parent before ls caller entry s /\
  top_link parent s = top_link parent before /\
  (forall p, stack before <= p < stack outer + 8 -> bytes s p = bytes before p) /\
  stack entry + 8 + outgoing = stack before /\ stack mid + 32 + alloc = stack entry /\
  stack s + 32 + pop = stack mid /\ (0 <= pop <= 496 /\ pop mod 16 = 0) /\
  0 <= outgoing /\ 0 <= alloc /\ outgoing + alloc + 64 <= 1072 /\
  get_reg S64 RBX s = tls parent /\ get_reg S64 RBX mid = tls parent /\
  get_reg S64 RBP s = get_reg S64 RBP mid /\
  (forall r, In r [R14;R15] -> get_reg S64 r s = get_reg S64 r mid) /\
  read_at S64 (bytes s) (stack s+pop+8) = get_reg S64 R13 mid /\
  read_at S64 (bytes s) (stack s+pop+16) = get_reg S64 R12 mid /\
  read_at S64 (bytes s) (stack s+pop+24) = get_reg S64 RBX mid /\
  read_at S64 (bytes s) (stack mid) = caller_pc mid /\
  SelectThunkExit.saved_words entry s /\
  (forall r, In r [R13;R14;R15] -> get_reg S64 r mid = get_reg S64 r entry).

(** The body returns to the adapter. The adapter writes the result
    into the thread buffer and returns to the thunk. The thunk reads
    those words before it jumps to its epilogue. *)
Definition thunk_window md os {rt} (a : addresses rt (output_lines os)) caller d f mid s pop :=
  let code := output_lines os in let r := SelectResult.result_binding caller d in
  let need := fst (Abi.generic_result r) in
  exists res srcs done out retok exc resume last exit,
    Abi.adapter_return (fn_ret f) = Some res /\ ar_return res = Registers /\
    channel_offsets (ar_copies res) = Some srcs /\
    In (fn_ret f) [RVoid; RClass W; RClass L; RClass P] /\
    (resume < List.length code)%nat /\ caller_pc s = address_of a resume /\
    (last < List.length code)%nat /\ caller_pc mid = address_of a last /\
    label_pc code out = Some exit /\
    let body := tl (generic_entry_call res pop done) ++
      [ins "pop" "q" [reg "r13"]; ins "pop" "q" [reg "r12"]; ins "pop" "q" [reg "rbx"]; ins0 "ret" []] in
    let tail := [ins "test" "b" [imm 1; reg "al"]] ++
      EmitThunk.thunk_generic_return Registers (ar_channel res) need srcs out retok exc in
    placed_at code resume body /\ placed_at code last tail /\ placed_at code exit SelectThunkExit.epilogue /\
    (forall j, (resume <= j < resume + List.length body)%nat -> cuts os md j = false) /\
    (forall j, (last <= j < last + List.length tail)%nat -> cuts os md j = false) /\
    (forall j, (exit <= j < exit + List.length SelectThunkExit.epilogue)%nat -> cuts os md j = false).

(** An indirect variadic call returns through the adapter alone. The
    adapter stores the result in the thread buffer and restores three
    registers. The caller reads the result at its own width. *)
Definition promoted_window md os {rt} (a : addresses rt (output_lines os)) lf cs caller d f s resume pop :=
  let code := output_lines os in let r := SelectResult.result_binding caller d in
  let '(need,results) := Abi.generic_result r in
  exists res done retok exc finish last,
    Abi.adapter_return (fn_ret f) = Some res /\ ar_return res = Registers /\
    In (fn_ret f) [RVoid; RClass W; RClass L; RClass P] /\
    (resume < List.length code)%nat /\ caller_pc s = address_of a resume /\
    (last < List.length code)%nat /\ read_at S64 (bytes s) (stack s+pop+32) = address_of a last /\
    let body := tl (generic_entry_call res pop done) ++
      [ins "pop" "q" [reg "r13"]; ins "pop" "q" [reg "r12"]; ins "pop" "q" [reg "rbx"]; ins0 "ret" []] in
    let tail := [ins "test" "b" [imm 1; reg "al"]; ins0 "jnz" [sym exc]] ++
      rgeneric_results caller need results retok ++ [label finish] in
    placed_at code resume body /\ placed_at code last tail /\
    (forall j, (resume <= j < resume + List.length body)%nat -> cuts os md j = false) /\
    (forall j, (last <= j < last + List.length tail)%nat -> cuts os md j = false) /\
    channel_exit md os lf cs (last + List.length tail)%nat.

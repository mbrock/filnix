(** The function below stores a pointer in a named stack
    object and reads it back. The IR validator accepts the
    same function at an invalid offset. In that case the
    emitted [[check]] has to keep the machine from reaching
    the first store. *)

From Stdlib Require Import String List Bool ZArith.
From Nanofil Require Import Term Maps Syntax IRNotation Validate Values Memory Semantics Runtime Run.
From Nanofil Require Transport.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Amd64Lowering
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopPointerEntry Amd64LoopGuard
  Amd64NativeReuseSetup Amd64LocalAccess Amd64LocalAccessGuard Amd64LocalAccessSite.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition save_pointer (off : Z) :=
  ir_fn{ "export" "save_pointer"(P %"p") -> (RClass P)
    { @"entry":
        alloca "cell" 16;
        %"write" : A = (CheckLocal (TAtom "cell") off 8 Write 8);
        (RawStorePointer 0 (Tmp (TAtom "p")) (Tmp (TAtom "write")) local_store_effects);
        %"read" : A = (CheckLocal (TAtom "cell") off 8 Read 8);
        %"result" : P = (RawLoadPointer 0 local_load_effects) %"read"
        => ret %"result" } }.

Definition save_module off := [IFunc (save_pointer off)].
Definition save_symbols off := module_symbols (save_module off).
Definition save_plan off := lower_function (save_symbols off) (save_pointer off).
Definition save_code off :=
  match save_plan off with
  | Some pl =>
      match function_code_allocated (save_symbols off) (save_pointer off) pl with
      | Some code => code
      | None => []
      end
  | None => []
  end.

Definition save_entry := "pizlonatedFIP1073_save_pointer".

(** The caller passes address 8200 and lower bound 8192.
    Only the caller's stack and thread record are mapped.
    The local pointer travels through memory, but the
    procedure never dereferences that pointer. *)

Definition save_runtime :=
  mkLinkage (fun name =>
      if String.eqb name ".Lsave_pointer..origin_c" then Some 12288
      else if String.eqb name ".Lsave_pointer..chk.8.1.8" then Some 12352
      else None)
    (fun _ _ => None) no_stops.

Definition save_initial :=
  let stack := write_at S64 (fun _ => 0) 4104 16384 in
  let thread := write_at S64 stack 6144 2048 in
  mkMachine (fun r =>
    match r with
    | RSP => 4104 | RBP => 4608 | RDI => 6144 | RDX => 8200 | RCX => 8192
    | RBX => 17
    | _ => 0
    end) (fun _ => false) (write_at S64 thread 6160 4624)
    (fun a => ((4000 <=? a) && (a <? 4112)) || ((6144 <=? a) && (a <? 6168))).

Definition save_run hs off :=
  run_loop 80 save_runtime hs save_entry (save_code off) save_initial.

Definition save_ir off :=
  let ge := mkGenv (save_module off) [] InterpRuntime.free in
  let heap := mkMem (fun _ => 0) [mkRegion (Oid 8192 O) 8208 Heap Live] (fun _ => CNone) (fun _ => None) in
  match call_frame (save_pointer off) [WPtr (mkPtr 8200 (Obj (Oid 8192 O)))] with
  | Some fr =>
      match Transport.Model.run_steps ge 16%positive (mkConfig fr [] heap 5,16384) with
      | inr (Finished result) => Some result
      | _ => None
      end
  | None => None
  end.

(** ## A pointer at the last aligned position

    The local has room for two pointers. The second slot
    uses bytes 4072 through 4079 for the address and bytes
    4056 through 4063 for the lower bound. We inspect both
    writes before checking the return registers. *)

Definition save_transfers trace :=
  map (fun e => let '(pc,t) := e in
    (pc, read_at S64 (bytes t) 4056, read_at S64 (bytes t) 4072))
    (filter (fun e => (fst e =? 50) || (fst e =? 52)) trace).

Definition save_returns hs :=
  match save_run hs 8 with
  | Some (Returned address,t,trace) =>
      save_transfers trace = [(50,8192,0);(52,8192,8200)] /\
      get_reg S64 RDX t = 8200 /\ get_reg S64 RCX t = 8192 /\
      address = 16384 /\ get_reg S64 RAX t = 0 /\
      get_reg S64 RBX t = 17 /\ get_reg S64 RBP t = 4608 /\
      get_reg S64 RSP t = 4112 /\ read_at S64 (bytes t) 6160 = 4624
  | _ => False
  end.

Example save_round_trip hs :
  valid (save_module 8) = Some true /\
  save_ir 8 = Some (Ret (WPtr (mkPtr 8200 (Obj (Oid 8192 O))))) /\
  save_returns hs.
Proof. vm_compute. repeat split. Qed.

(** ## A failed check

    A negative offset, a misaligned offset and a pointer
    starting at the end of the object all pass validation.
    We show that no execution from the function entry can
    even attempt the shadow or payload write. *)

Definition cell_slot := mkLocalSlot 32 56 16 16.
Definition cell_layout :=
  mkCtx "save_pointer" nm_empty (nm_add (TAtom "cell") cell_slot nm_empty) 96 96 nm_empty.
Definition cell_guard off :=
  local_guard cell_layout (TAtom "entry") "1" (TAtom "cell") off 8 Write 8.
Definition cell_moves :=
  [ins "mov" "q" [mem (-80) "rbp"; reg "rcx"];
   ins "mov" "q" [reg "rcx"; mem 0 "rdx"];
   ins "mov" "q" [reg "rbx"; reg "rsi"];
   ins "mov" "q" [reg "rsi"; mem 0 "rax"]].

Definition cell_invalid off :=
  let code := save_code off in
  valid (save_module off) = Some true /\
  local_parameters off 8 8 /\ local_pass off 16 8 8 = false /\
  single_entry code save_entry 30 48 = true /\
  List.length (firstn 30 code) = 30%nat /\
  code = firstn 30 code ++ cell_guard off ++ cell_moves ++ skipn 53 code.

Example cell_boundary :
  cell_invalid (-8) /\ cell_invalid 1 /\ cell_invalid 16.
Proof. vm_compute. repeat split; auto; discriminate. Qed.

Lemma cell_stores_unreachable off rt hs s k v :
  cell_invalid off ->
  ~ (arrives rt hs save_entry (save_code off) s k 50 v \/
     arrives rt hs save_entry (save_code off) s k 52 v).
Proof.
  intros (Valid & Params & Invalid & Single & Len & Code).
  assert (LenGuard : List.length (cell_guard off) = 19%nat).
  { unfold cell_guard. eapply local_guard_length. reflexivity. }
  assert (Guard : placed_at (save_code off) 30 (cell_guard off)).
  { rewrite <- Len. rewrite Code at 1. apply placed_in_piece. }
  assert (Moves : placed_at (save_code off) 49 cell_moves).
  { rewrite Code, app_assoc.
    replace 49%nat with (List.length (firstn 30 (save_code off) ++ cell_guard off))
      by now rewrite length_app, Len, LenGuard.
    apply placed_in_piece. }
  assert (Denied : forall tick t, ~ arrives rt hs save_entry (save_code off) s tick 49 t).
  { intros tick t Enter.
    replace 49%nat with (30 + List.length (cell_guard off))%nat in Enter by now rewrite LenGuard.
    assert (Size : 0 <= ls_size cell_slot < 2 ^ 31) by (clear; vm_compute; split; easy).
    assert (Entry : local_entry (save_code off) save_entry 30 cell_slot off 8 8 = true)
      by (apply orb_true_iff; right; exact Single).
    destruct (arrival_local_guard rt hs save_entry (save_code off) s 30
      cell_layout (TAtom "entry") "1" (TAtom "cell") cell_slot off 8 Write 8 tick t
      eq_refl Params Size Guard Entry Enter) as [Pass _].
    change (local_pass off 16 8 8 = true) in Pass. rewrite Invalid in Pass. discriminate Pass. }
  destruct (placed_tail _ _ _ _ Moves) as [Lower Rest].
  destruct (placed_tail _ _ _ _ Rest) as [Shadow Rest'].
  destruct (placed_tail _ _ _ _ Rest') as [Address _].
  intros [First|Second].
  - destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ First Lower)
      as (i & t & _ & Found & _).
    exact (Denied i t Found).
  - destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Second Address)
      as (i & t & _ & Before & _).
    destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Before Shadow)
      as (j & u & _ & First & _).
    destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ First Lower)
      as (h & w & _ & Found & _).
    exact (Denied h w Found).
Qed.

Example save_denied rt hs s k v :
  map save_ir [(-8);1;16] =
    [Some (Trap OutOfBounds); Some (Trap Misaligned); Some (Trap OutOfBounds)] /\
  forall off, In off [(-8);1;16] ->
    ~ (arrives rt hs save_entry (save_code off) s k 50 v \/
       arrives rt hs save_entry (save_code off) s k 52 v).
Proof.
  split; [vm_compute; reflexivity|].
  intros off [<-|[<-|[<-|[]]]]; apply cell_stores_unreachable;
    destruct cell_boundary as [A [B C]]; assumption.
Qed.

(** A jump from outside the guard adds an incoming edge to
    the successful branch. The static test rejects that edge
    even when the jump itself is unreachable. *)

Example save_unprotected :
  single_entry
    (save_code 16 ++ [ins0 "jmp" [sym ".Lsave_pointer.entry..1.localok"]])
    save_entry 30 48 = false.
Proof. vm_compute. reflexivity. Qed.

(** We run both compiled functions with a concrete caller.
    The initial machine has room for nested frames, a
    separate thread record and distinct values in the saved
    registers. We prove that it meets the assumptions of the
    safety theorem and that both functions actually return. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64AuditWorld Amd64AuditABI Amd64FipStack Amd64FipCheck
  Amd64FipModel Amd64FipSafety Amd64FipRun Amd64FipExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## A caller with no heap objects

    The stack grows downward from the return address at
    4104. The thread record starts at 6144. Its poll flags
    are clear, so we need no returning runtime helper. *)

Definition arena := StackArea 3072 4112 88.

Definition available x :=
  ((3072 <=? x) && (x <? 4112)) || ((6144 <=? x) && (x <? 6168)).

Definition incoming n :=
  mkMachine (fun r =>
    match r with
    | RSP => 4104 | RBP => 4400 | RDI => 6144 | RDX => n
    | RBX => 17 | R12 => 18 | R13 => 19 | R14 => 20 | R15 => 21
    | _ => 0
    end) (fun _ => false)
    (write_at S64 (write_at S64 (fun _ => 0) 4104 12288) 6144 3072) available.

Definition caller n :=
  World (incoming n) (mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None))
    (fun _ => false) (fun _ => CNone).

Definition runtime :=
  mkLinkage (fun symbol =>
    if String.eqb symbol ".Lfib..origin_c" then Some 16384
    else if String.eqb symbol ".Lsum..origin_c" then Some 16448
    else None) (fun _ _ => None) no_stops.

Definition link pc := 24576 + Z.of_nat pc.

Lemma caller_ready n height :
  (height <= 8)%nat -> reserved arena 88 height (caller n).
Proof.
  intro Small. constructor.
  - constructor.
    + change (8 <= 88 <= 4104). lia.
    + vm_compute. discriminate.
    + vm_compute. discriminate.
    + right. change (4104 + 8 <= 6144). lia.
    + intros b obj Found. discriminate.
    + intros b obj Found. discriminate.
    + intros b obj other reg Found. discriminate.
    + intros b obj Found. discriminate.
    + intros b obj Found. discriminate.
    + intros r [].
  - split; vm_compute; discriminate.
  - change (24 <= 88 <= 88). lia.
  - reflexivity.
  - reflexivity.
  - change (3072 + Z.of_nat height * 88 <= 4104 - 88). lia.
  - change (4104 + 8 <= 4112). lia.
  - right. change (4112 <= 6144). lia.
  - intros b obj Found. discriminate.
Qed.

Lemma no_poll n : stack_poll arena (caller n) runtime.
Proof. intros v t _ Done. discriminate. Qed.

(** ## Concrete returns

    We give each activation its own line budget. The two
    recursive calls use different continuation addresses.
    The outer return must still pop the initial address. *)

Definition evaluate proc n height :=
  run_file 200 locations_file runtime link (fun _ => false) height
    (entry proc) (incoming n).

Definition observe proc n height :=
  option_map (fun pair => (fst pair, get_reg S64 RDX (snd pair), get_reg S64 RSP (snd pair)))
    (evaluate proc n height).

Example fibonacci : observe fib 4 4 = Some (12288,3,4112).
Proof. vm_compute. reflexivity. Qed.

Example summation : observe sum 4 4 = Some (12288,4,4112).
Proof. vm_compute. reflexivity. Qed.

Definition demonstrated proc result :=
  exists t,
    execution locations_file runtime link 4 (entry proc) (incoming 4) 12288 t /\
    get_reg S64 RDX t = result /\
    restored (scalar_bounds 88) (caller 4) 12288 t /\ older arena (caller 4) t.

Lemma locations_accepted : checked_file 8 (stride arena) locations_file = true.
Proof. vm_compute. reflexivity. Qed.

Lemma observe_sound proc result :
  depth proc = 88 -> resolve locations_file (entry proc) = Some proc ->
  observe proc 4 4 = Some (12288,result,4112) -> demonstrated proc result.
Proof.
  intros Size Found. unfold observe, evaluate.
  destruct (run_file _ _ _ _ _ _ _ _) as [[target t]|] eqn:Run; [|discriminate].
  intro Observation. injection Observation as -> Value _.
  assert (Executed : execution locations_file runtime link 4 (entry proc) (incoming 4) 12288 t).
  { exact (run_file_sound _ _ _ _ _ _ _ _ _ _ Run). }
  assert (Ready : reserved arena (depth proc) 4 (caller 4)).
  { rewrite Size. apply caller_ready. lia. }
  exists t. split; [exact Executed|]. split; [exact Value|]. rewrite <- Size.
  exact (execution_safe _ _ _ _ _ _ _ _ _ _ locations_accepted Found Ready (no_poll _) Executed).
Qed.

Theorem both_functions_return : demonstrated fib 3 /\ demonstrated sum 4.
Proof.
  split.
  - apply observe_sound; [reflexivity|vm_compute; reflexivity|exact fibonacci].
  - apply observe_sound; [reflexivity|vm_compute; reflexivity|exact summation].
Qed.

(** ## A missing byte and an insufficient reservation

    The first recursive call would push its continuation
    into bytes 4024 through 4031. Removing the last byte
    still lets the base case return. The recursive case
    now stops at the call. *)

Definition missing_byte n :=
  let s := incoming n in
  mkMachine (regs s) (flags s) (bytes s) (fun x => available x && negb (x =? 4031)).

Definition run_with_hole n :=
  option_map fst (run_file 200 locations_file runtime link (fun _ => false)
    4 (entry fib) (missing_byte n)).

Example failed_push :
  run_with_hole 1 = Some 12288 /\ run_with_hole 2 = None.
Proof. vm_compute. split; reflexivity. Qed.

Example small_stack : ~ reserved arena 88 12 (caller 4).
Proof.
  intro Layout. pose proof (room_below _ _ _ _ Layout) as Space.
  change (3072 + 12 * 88 <= 4104 - 88) in Space. lia.
Qed.

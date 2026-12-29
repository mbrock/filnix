(** These runs start with a request for three trips.
    The input word has eighteen in the fourth byte.
    We compare two polls using the same model of the
    runtime helper.

    When the thread requests a slow poll, the helper
    increments that byte. The next trip reads a new
    value through the same [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Poll Amd64Procedure Amd64ProcedureLoop Amd64ProcedureExamples Amd64NativeHeap
  Amd64AuditWorld Amd64AuditCheck Amd64AuditABI Amd64CursorExamples
  Amd64CursorLoop Amd64CursorLoopLocations Amd64CursorLoopAccess Amd64CursorLoopPoll
  Amd64CursorLoopVisits Amd64CursorLoopEntry Amd64CursorLoopReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition three_trips (slow : bool) p :=
  let s := cursor_machine in
  mkMachine (fun r => match r with
    | R8 => 3 | R9 => 301989888 | RDX => p | _ => regs s r end)
    (flags s) (write_at S8 (bytes s) 6152 (if slow then 2 else 0)) (mapped s).

Definition three_world slow p :=
  World (three_trips slow p) (objects cursor_world) (read_only cursor_world)
    (authority cursor_world).

(** ## Checking the caller

    The thread state occupies a byte at address 6152.
    The update to that byte leaves the object header
    and the return address intact. *)

Lemma three_layout slow p :
  well_placed repeat_byte_bounds (three_world slow p).
Proof.
  pose proof (cursor_layout 104 ltac:(lia)) as Layout.
  constructor.
  - exact (stack_extent _ _ Layout).
  - exact (stack_top _ _ Layout).
  - exact (thread_top _ _ Layout).
  - exact (distinct_areas _ _ Layout).
  - exact (frames_apart _ _ Layout).
  - exact (threads_apart _ _ Layout).
  - exact (objects_apart _ _ Layout).
  - exact (small_objects _ _ Layout).
  - eapply headers_unchanged; [exact (entry_headers _ _ Layout)|].
    split; [reflexivity|]. intros b reg Obj a Range.
    pose proof (threads_apart _ _ Layout _ _ Obj) as Apart.
    change (thread cursor_world) with 6144 in Apart.
    apply write_bytes_outside. change (a < 6152 \/ 6152 + 1 <= a). lia.
  - intros r [<-|[]]. exact (entry_roots _ _ Layout RCX (or_introl eq_refl)).
Qed.

Lemma three_ready slow :
  loop_memory (three_world slow 8192) /\ loop_limit (three_world slow 8192) /\
  loop_access (three_world slow 8192) Write = Some ok /\
  requested_trips (three_world slow 8192) = 3.
Proof.
  split.
  - constructor.
    + intros p Range. change (4104 - 104 <= p < 4104 + 8) in Range.
      change (((3968 <=? p) && (p <? 4112)) || read_back_mapped p = true).
      apply orb_true_iff. left. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
    + intros p Range. change (6144 <= p < 6144 + 24) in Range.
      change (((3968 <=? p) && (p <? 4112)) || read_back_mapped p = true).
      unfold read_back_mapped. apply orb_true_iff. right. apply orb_true_iff. left.
      apply orb_true_iff. right. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia.
    + reflexivity.
  - split; [destruct slow; vm_compute; reflexivity|]. now split.
Qed.

(** ## A helper that changes a writable payload

    The helper writes exactly one byte at address
    8195. We check that the caller grants the write
    and that the helper leaves the stack alone. *)

Definition change_byte v :=
  set_bytes (write_at S8 (bytes v) 8195 (read_at S8 (bytes v) 8195 + 1)) v.

Definition three_linkage :=
  mkLinkage (fun label =>
    if String.eqb label ".Lread_repeat..origin_c" then Some 12288
    else if String.eqb label ".Lread_repeat..origin_n" then Some 12352
    else if String.eqb label ".Lread_repeat..chk.8.1.1" then Some 12416
    else None)
    (fun name v => if String.eqb name poll_helper then Some (change_byte v) else None) no_stops.

Lemma three_helper slow p :
  poll_contract repeat_byte_bounds (three_world slow p) three_linkage /\
  loop_origin three_linkage /\ loop_resumes (three_world slow p) three_linkage.
Proof.
  split.
  - intros v t _ Step. change (Some (change_byte v) = Some t) in Step. injection Step as <-.
    split; [intros r _; reflexivity|]. split.
    + eapply preserves_write with (p := 8195) (n := 1).
      * apply three_layout.
      * eapply InPayload with (root := RCX) (reg := mkRegion (global_id 8192) 8208 Heap Live) (al := 1);
          [left; reflexivity|reflexivity|vm_compute; discriminate|vm_compute; discriminate|reflexivity].
      * reflexivity.
      * intros x Range. apply write_bytes_outside. exact Range.
    + intros x Range. change (4104 - 104 <= x < 4104) in Range.
      apply write_bytes_outside. left. lia.
  - split; [now exists 12288|]. exists 12352. split; [reflexivity|].
    intros v _ _ _. now exists (change_byte v).
Qed.

Theorem three_return slow hs :
  exists fuel target t trace tick v u,
    loop_return (three_world slow 8192) three_linkage hs fuel target t trace /\
    byte_trip (three_world slow 8192) three_linkage hs tick v u /\
    loop_trips v = 1 /\ get_reg S64 RDX t = loop_sum (three_world slow 8192) u /\
    List.length trace = (tick+28)%nat.
Proof.
  destruct (three_ready slow) as (Memory & Limit & Grant & _).
  destruct (three_helper slow 8192) as (Poll & Origin & Resume).
  exact (loop_returns _ _ _ (three_layout _ _) Poll Memory Limit Origin Resume Grant).
Qed.

(** ## Executing three trips

    A row lists the instruction position, its result
    and the lower word in the frame. We record the seed
    store, both loads and any poll calls. For a call we
    show the byte just written by the helper. *)

Definition three_recorded (event : Z * machine) :=
  let pc := fst event in
  (pc =? 39) || (pc =? 52) || (pc =? 55) || (pc =? 65).

Definition three_row (event : Z * machine) :=
  let '(pc,v) := event in
  let value := if pc =? 39 then read_at S64 (bytes v) 8192
    else if pc =? 52 then get_reg S64 R10 v
    else if pc =? 55 then get_reg S64 R11 v
    else read_at S8 (bytes v) 8195 in
  [pc;value;read_at S64 (bytes v) 4040].

Definition three_observation slow p :=
  match run_loop 144 three_linkage (fun _ _ _ => false)
          repeat_byte_entry repeat_byte_code (three_trips slow p) with
  | Some (why,t,tr) =>
      Some (why,get_reg S64 RDX t,List.length tr,map three_row (filter three_recorded tr))
  | None => None
  end.

Example three_fast :
  three_observation false 8192 =
    Some (Returned 16384,301989906,110%nat,
      [[39;301989888;8192]; [52;301989888;8192]; [55;18;8192];
       [52;301989888;8192]; [55;18;8192];
       [52;301989888;8192]; [55;18;8192]]).
Proof. vm_compute. reflexivity. Qed.

Example three_slow :
  three_observation true 8192 =
    Some (Returned 16384,335544340,118%nat,
      [[39;301989888;8192]; [52;301989888;8192]; [55;18;8192];
       [65;19;8192]; [52;318767104;8192]; [55;19;8192];
       [65;20;8192]; [52;335544320;8192]; [55;20;8192]]).
Proof. vm_compute. reflexivity. Qed.

(** The object ends at address 8208. Starting one
    byte too far to the right reaches the write
    reporter with its metadata address in [%rdx].
    The machine has executed no payload instruction. *)
Example three_overrun :
  loop_access (three_world true 8201) Write = Some (RTrap OutOfBounds) /\
  three_observation true 8201 = Some (AccessFailure,12416,35%nat,[]).
Proof. vm_compute. now split. Qed.

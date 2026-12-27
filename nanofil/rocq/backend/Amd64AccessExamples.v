(** These examples run the AMD64 lines that [inst_lines] emits for
    a [[check]] and its access. Each execution starts with the
    pointer in the frame and follows the loads of its address and
    [[lower]] bound. We inspect both the branch target and the bytes
    that a successful access would change. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Plan PlanTerm Layout EmitInst
  Amd64Word Amd64Memory Amd64Machine Amd64Checks.
Import ListNotations.
Local Open Scope Z_scope.

(** The frame holds the pointer's address, the load's destination and
    the root that supplies the pointer's lower bound. *)
Definition access_frame : ctx :=
  mkCtx "f"
    (nm_of_list [(key_term (KTmp (TAtom "p")), 8);
                 (key_term (KTmp (TAtom "d")), 16);
                 (key_term (KLower (KTmp (TAtom "p"))), 24)])
    nm_empty 48 40 nm_empty.

(** The object occupies sixteen bytes starting at 8192. Its second
    eight-byte word has low bytes 17 and 34. Only the frame, the
    header and the object are mapped. *)
Definition access_state (a bits : Z) : machine :=
  let b := write_at S64 zero_bytes 4088 a in
  let b := write_at S64 b 4072 8192 in
  let b := write_at S64 b 8176 8208 in
  let b := write_at S8 b 8190 bits in
  let b := write_at S64 b 8200 (34 * 256 + 17) in
  mkMachine (fun r => match r with RBP => 4096 | _ => 0 end)
    (fun _ => true) b
    (fun x => ((4048 <=? x) && (x <? 4096)) || ((8176 <=? x) && (x <? 8208))).

(** A branch returns its target. A fault or an instruction outside
    the model makes the whole execution return [None]. *)
Definition run_access (c : op) (ac : access) (s : machine) :=
  run_check (fun _ _ => true)
    (inst_lines access_frame (TAtom "start") 0 (PInst (FFused c ac))) s.

(** The load copies eight bytes through the pointer into the temporary d. *)
Definition load_word := ALoad (TAtom "d") L LdL 0 (AtValue (Tmp (TAtom "p"))).

(** The store writes one byte through the same pointer. *)
Definition store_byte := AStore Wb 0 (Const 257) (AtValue (Tmp (TAtom "p"))).

(** We inspect one word even when control leaves the sequence early. *)
Definition observe_access (x : Z) (result : option (option string * machine)) :=
  match result with
  | Some (target, t) => Some (target, read_at S64 (bytes t) x)
  | None => None
  end.

(** A successful load writes the last eight bytes of the object
    into the destination slot. *)
Example load_at_object_end :
  observe_access 4080 (run_access (Check 0 8 Read 8) load_word (access_state 8200 0))
    = Some (None, 34 * 256 + 17).
Proof. vm_compute. reflexivity. Qed.

(** The store writes the low byte of 257 and leaves its neighbor intact. *)
Example store_low_byte :
  observe_access 8200 (run_access (Check 0 1 Write 1) store_byte (access_state 8200 0))
    = Some (None, 34 * 256 + 1).
Proof. vm_compute. reflexivity. Qed.

(** The read-only bit sends the same store to its failure label.
    The original bytes remain in memory. *)
Example store_read_only :
  observe_access 8200 (run_access (Check 0 1 Write 1) store_byte (access_state 8200 2))
    = Some (Some ".Lf..fail.1.1.1"%string, 34 * 256 + 17).
Proof. vm_compute. reflexivity. Qed.

(** The address just beyond the object names unmapped memory. The
    bounds check branches before the processor can fault. *)
Example load_past_object :
  observe_access 4080 (run_access (Check 0 8 Read 8) load_word (access_state 8208 0))
    = Some (Some ".Lf..fail.8.0.8"%string, 0).
Proof. vm_compute. reflexivity. Qed.

(** Suppose the program frees the object after a successful load.
    We change the end address and set the free bit in its header,
    then try a [[half_check]] on the same address. *)
Definition load_after_free (side : bound) :=
  match run_access (Check 0 8 Read 8) load_word (access_state 8200 0) with
  | Some (None, t) =>
      let b := write_at S64 (bytes t) 8176 8192 in
      let freed := set_bytes (write_at S8 b 8190 4) t in
      run_access (HalfCheck side 0 8 Read 8) load_word freed
  | _ => None
  end.

(** The lower check reads the free bit and the upper check reads the
    new end address. Both leave the first load's result in the slot. *)
Example half_checks_after_free :
  observe_access 4080 (load_after_free Lower) =
    Some (Some ".Lf..fail.8.0.8"%string, 34 * 256 + 17) /\
  observe_access 4080 (load_after_free Upper) =
    Some (Some ".Lf..fail.8.0.8"%string, 34 * 256 + 17).
Proof. vm_compute. split; reflexivity. Qed.

(** A byte load at the last mapped address must read only that byte.
    The same bits denote a negative signed value and a positive
    unsigned value. A word result clears the high half of the slot. *)
Definition last_byte (t : narrow) (k : class) :=
  let s := access_state 8207 0 in
  let input := set_bytes (write_at S8 (bytes s) 8207 255) s in
  let ac := ALoad (TAtom "d") k (LdNarrow t) 0 (AtValue (Tmp (TAtom "p"))) in
  observe_access 4080 (run_access (Check 0 1 Read 1) ac input).

Example extending_load_at_end :
  last_byte Sb L = Some (None, 2 ^ 64 - 1) /\
  last_byte Sb W = Some (None, 2 ^ 32 - 1) /\
  last_byte Ub L = Some (None, 255).
Proof. vm_compute. repeat split. Qed.

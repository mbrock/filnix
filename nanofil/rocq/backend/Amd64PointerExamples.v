(** These examples run the AMD64 instructions for a checked pointer
    load or store. The address and [[lower]] bound live in different
    places in the frame and in the object. We use distinct values in
    the neighboring words so that a load from the wrong place changes
    the result. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate.
From Backend Require Import Plan PlanTerm Layout EmitInst
  Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Aux.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## Frame and object

    The pointer p addresses a word in the object at 8192. A load puts
    the result in d, and a store takes its value from v. Each temporary
    has a separate root for its lower bound. *)

Definition pointer_frame : ctx :=
  mkCtx "f"
    (nm_of_list [(key_term (KTmp (TAtom "p")), 8);
                 (key_term (KTmp (TAtom "v")), 16);
                 (key_term (KTmp (TAtom "d")), 24);
                 (key_term KThread, 32); (key_term KAux, 40);
                 (key_term (KLower (KTmp (TAtom "d"))), 48);
                 (key_term (KLower (KTmp (TAtom "v"))), 56);
                 (key_term (KLower (KTmp (TAtom "p"))), 64)])
    nm_empty 80 80 nm_empty.

(** The frame ends at 4096. The test maps the object and its header,
    an [[aux]] array at 12288, a box at 16384 and the marking flag at
    20480. The second word of the object holds the address 28680. *)
Definition pointer_state (a base aux entry marking : Z) : machine :=
  let b := write_at S64 zero_bytes 4088 a in
  let b := write_at S64 b 4032 base in
  let b := write_at S64 b 4080 24584 in
  let b := write_at S64 b 4040 24576 in
  let b := write_at S64 b 4064 32768 in
  let b := write_at S64 b 8176 8208 in
  let b := write_at S64 b 8184 aux in
  let b := write_at S64 b 8200 28680 in
  let b := write_at S64 b 12296 entry in
  let b := write_at S64 b 16384 9999 in
  let b := write_at S64 b 16392 28672 in
  let b := write_at S32 b 20480 marking in
  mkMachine (fun r => match r with RBP => 4096 | _ => 1 end)
    (fun _ => true) b
    (fun x => ((4016 <=? x) && (x <? 4096)) || ((8176 <=? x) && (x <? 8208)) ||
              ((12288 <=? x) && (x <? 12304)) || ((16384 <=? x) && (x <? 16400)) ||
              ((20480 <=? x) && (x <? 20484))).

(** Each example executes the whole sequence, starting with the
    loads of p from the frame. *)
Definition run_pointer rt rights ac s :=
  run_flow rt (fun _ _ => true)
    (inst_lines pointer_frame (TAtom "start") 0 (PInst (FFused (Check 0 8 rights 8) ac))) s.

(** ## Resolving a lower bound

    All three loads read the same address from the object. We observe
    the two result slots only when control falls through without calls. *)

Definition pointer_read aux entry :=
  let ac := ALoadPointer (TAtom "d") 0 load_effects (AtValue (Tmp (TAtom "p"))) in
  match run_pointer no_helpers Read ac (pointer_state 8200 8192 aux entry 0) with
  | Some (None, t, []) => Some (read_at S64 (bytes t) 4072, read_at S64 (bytes t) 4048)
  | _ => None
  end.

(** The header has the read-only bit set but no array. The load
    supplies a zero lower bound. *)
Example load_without_array :
  pointer_read (2 * 2 ^ 48) 0 = Some (28680, 0).
Proof. vm_compute. reflexivity. Qed.

(** An untagged entry supplies the lower bound directly. *)
Example load_plain_lower :
  pointer_read 12288 28672 = Some (28680, 28672).
Proof. vm_compute. reflexivity. Qed.

(** A tagged entry points to a box. The processor reads the second
    word of the box and ignores the value 9999 in its first word. *)
Example load_boxed_lower :
  pointer_read 12288 16385 = Some (28680, 28672).
Proof. vm_compute. reflexivity. Qed.

(** ## Publishing a pointer

    The model helpers overwrite every caller-saved register. A store
    that calls them has to recover the pointer, its destination and the
    array address before writing either word. *)

(** The old register values cannot survive the simulated call by
    accident. The frame pointer and the frame itself stay intact. *)
Definition clobber_scratch (s : machine) :=
  mkMachine (fun r => match r with
                     | RAX | RCX | RDX | RSI | RDI | R8 | R9 | R10 | R11 => 3
                     | _ => regs s r
                     end)
    (fun _ => false) (bytes s) (mapped s).

(** The first helper installs the array and returns its address.
    The second helper models a returning barrier. The trace records
    the arguments of both calls before they overwrite the registers. *)
Definition pointer_runtime :=
  mkLinkage
    (fun name => if String.eqb name "filc_current_marking_state" then Some 20480 else None)
    (fun name s =>
       match name with
       | "filc_object_ensure_aux_ptr_outline" =>
           let b := install_aux (bytes s) (get_reg S64 RSI s + 16) 12288 in
           Some (set_reg S64 RAX 12288 (set_bytes b (clobber_scratch s)))
       | "filc_store_barrier_for_lower_slow" => Some (clobber_scratch s)
       | _ => None
       end) no_stops.

(** Observe the header, the address in the object, the lower bound in
    the array and each call's two arguments in execution order. *)
Definition pointer_write rt s :=
  let ac := AStorePointer 0 (Tmp (TAtom "v")) (AtValue (Tmp (TAtom "p")))
              Validate.store_effects in
  match run_pointer rt Write ac s with
  | Some (target, t, trace) =>
      Some (target, aux_address (bytes t) 8192, read_at S64 (bytes t) 8200,
            read_at S64 (bytes t) 12296,
            map (fun '(name, call) =>
              (name, get_reg S64 RDI call, get_reg S64 RSI call)) trace)
  | None => None
  end.

(** With marking active, the code passes the header address to the
    allocator and the new lower bound to the barrier. Both calls get
    the current thread. *)
Example store_allocates_and_marks :
  pointer_write pointer_runtime (pointer_state 8200 8192 0 0 1) =
    Some (None, 12288, 24584, 24576,
          [("filc_object_ensure_aux_ptr_outline", 32768, 8176);
           ("filc_store_barrier_for_lower_slow", 32768, 24576)]).
Proof. vm_compute. reflexivity. Qed.

(** When an array already exists and marking is off, the identical
    instructions replace both words without calling either helper. *)
Example store_reuses_array :
  pointer_write pointer_runtime (pointer_state 8200 8192 12288 28672 0) =
    Some (None, 12288, 24584, 24576, []).
Proof. vm_compute. reflexivity. Qed.

(** The address just beyond the object is unmapped. The next case
    stays in bounds but fails alignment. The last case has a null
    lower bound. All three stores take the failure branch even with
    no runtime helpers available. *)
Example rejected_pointer_stores :
  map (pointer_write no_helpers)
    [pointer_state 8208 8192 0 0 1;
     pointer_state 8193 8192 0 0 1;
     pointer_state 8200 0 0 0 1] =
  repeat (Some (Some ".Lf..fail.8.1.8", 0, 28680, 0, [])) 3.
Proof. vm_compute. reflexivity. Qed.

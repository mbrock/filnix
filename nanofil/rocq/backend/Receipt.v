(** A variadic function needs the original arguments even if it reads
    a fixed parameter at a different width. Whether a [[thunk]] or a
    function pointer called it, the function saves the whole packet
    in its [[snapshot]]. The original words therefore bound the
    callee's authority even when the converted prefix contains no pointers. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectFootprint Amd64Word Amd64Machine Amd64Procedure Amd64File Gimso SelectTerms SelectRep
  SelectRuntime SelectContext SelectFramedSafety SelectImport SelectIndirectLink SelectCrossEdge
  FunctionImage FileCuts OpenIR Amd64ProcedureLoop.
From Backend Require ExitHistory BufferEntry SelectVariadicDepth SelectFramed SelectInv SelectRetained LinkedIR History.
Import ListNotations.
Local Open Scope Z_scope.

(** A return address must identify the instruction after the call in
    the caller's own file. Two files that share a [[thunk]] cannot
    both claim the same return address. *)
Section Request.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable L : LinkedIR.links.
Variable i j : id.
Let A := files i.
Let B := files j.
Definition resolved p site b q := unique_line files locate i (S p) /\
  L (env A) (site_name site) = Some (env B,callee b) /\ environment b = env B /\
  find_fn (env B) (site_name site) = Some (Semantics.Defined (callee b)) /\
  fn_name (callee b) = site_name site /\ BufferEntry.check (callee b) site = true /\
  BufferEntry.label (callee b) = Some (symbol_name b) /\ label_pc (code B) (symbol_name b) = Some q.

(** The collector must find the caller's pointers while another file
    runs. The caller records the call instruction, the arguments and
    the saved [[root]]s. The runtime identifies the function object
    and leaves space to copy the arguments. *)
Definition request w origin p u site b xs m F thread D q :=
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  let args := SelectImport.buffer_args (site_args site) in
  resolved p site b q /\ nth_error (code A) p = Some generic_line /\
  foreign files locate relocate i generic_line u = Some (j,q) /\ pushable files i p u /\
  continuation F = k /\ valid_context w F child /\ generic_provenance w (program A) origin F child args /\
  entered_generic F w child args /\ registered_generic w thread child F D /\
  function_lower w (site_name site) = Some (get_reg S64 RSI u) /\
  limit u <= stack (call_machine child) - 24 + SelectVariadicDepth.promotion_depth (site_args site).
End Request.

(** Only a normal return supplies a receipt. A short packet can reach
    the size check but cannot bind the prefix or resume the caller.
    The linked execution, buffer read and stack refund use one memory. *)
Definition receipt (E : OpenIR.effect) w src dst F D c k v site o t :=
  let W := rebind w D in let f := call_function c in let xs := call_arguments c in
  exists ys words raw fr fuel ir (K : tracked) ro arrays,
  indirect_call_conv f (site_result site) (site_args site) xs = Some (Converted ys words) /\
  LinkedIR.delivery (site_result site) words raw = Some o /\
  packet_frame f (ys,xs) = Some fr /\ fuel < 0 /\
  open_reachable E dst (mkConfig fr [] (call_memory c) fuel) ir /\ c_callers ir = [] /\ final dst ir raw /\
  same_exit (Returned k) raw /\ invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some t /\
  (forall n b, In (n,Some b) (fr_locals (c_frame ir)) -> ~ K b) /\
  k = continuation F /\ SelectFramed.restored c k v /\ SelectInv.callers_linked W (outer F) (call_machine c) v /\
  buffer_result W K t ro c v (site_result site) raw o /\
  retained W (outer F) t v K ro arrays /\ lock_state W (bytes v) (tls (outer F)) = released /\
  (forall x, loan F x -> mapped v x = mapped (outer F) x) /\ word_at v (tls (outer F)) = limit (outer F) /\
  returned_slots W F c v K t /\ SelectRetained.holds (registered_frame W) W c t v K ro arrays /\
  LinkedIR.accepted E src site xs (call_memory c) o t /\ History.paid w (call_memory c) t.

(** The caller records the same effect that the callee used. Both
    the IR conversion and the buffer read must give the caller the same value. *)
Theorem return_same E w src dst F D c k v site o t first :
  ExitHistory.trace w E first (call_memory c) -> receipt E w src dst F D c k v site o t ->
  LinkedIR.crossing E dst (call_function c) site (call_arguments c) (call_memory c) o t /\
  ExitHistory.trace w E first t.
Proof.
  intros Trace (ys & words & raw & fr & fuel & ir & K & ro & arr & Conv & Out & Frame & Neg & Run & Stack & Final & _ & Clean & _ &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Accepted & Paid).
  split.
  - exists ys,words,fr,fuel,ir,raw. repeat first [assumption|split].
  - eapply ExitHistory.returned; eassumption.
Qed.

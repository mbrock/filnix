(** A variadic function needs the original arguments even if it reads
    a fixed parameter at a different width. Whether a [[thunk]] or a
    function pointer called it, the function saves the whole packet
    in its [[snapshot]]. The original words therefore bound the
    callee's authority even when the converted prefix contains no pointers. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64File Gimso SelectTerms SelectRep
  SelectRuntime SelectContext SelectFramedSafety SelectImport SelectIndirectLink SelectCrossEdge
  FunctionImage FileCuts OpenIR Amd64ProcedureLoop.
From Backend Require SelectVariadicDepth LinkedIR BufferedOrigin Receipt.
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

(** The collector must find the caller's pointers while another file
    runs. The caller records the call instruction, the arguments and
    the saved [[root]]s. The runtime identifies the function object
    and leaves space to copy the arguments. *)
Definition request w origin p u site b xs m F thread D q :=
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  let args := SelectImport.buffer_args (site_args site) in
  Receipt.resolved files locate L i j p site b q /\ nth_error (code A) p = Some generic_line /\
  foreign files locate relocate i generic_line u = Some (j,q) /\ pushable files i p u /\
  continuation F = k /\ valid_context w F child /\ BufferedOrigin.generic w (program A) origin BufferedOrigin.ordinary F child args /\
  entered_generic F w child args /\ registered_generic w thread child F D /\
  function_lower w (site_name site) = Some (get_reg S64 RSI u) /\
  limit u <= stack (call_machine child) - 24 + SelectVariadicDepth.promotion_depth (site_args site).
End Request.

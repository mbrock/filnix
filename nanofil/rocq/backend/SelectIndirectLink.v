(** A function pointer can enter this file through a parameter or a
    load. The linker accounts for each function object, even if no
    instruction names it. A signature match selects the fast address.
    Otherwise the caller uses the adapter address and exchanges words
    through the thread's buffer. *)

From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps ExternalMachine.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Gimso SelectRep SelectRuntime
  SelectFile SelectHomes SelectFramed SelectContext SelectFramedSafety SelectReturn SelectTerms SelectStack OpenIR.
From Backend Require SelectInv SelectRetained SelectMap SelectGenericSend SelectAdapterStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition generic_line := ins "call" "q" [ind (Layout.mem function_object_generic_entry "rsi")].

(** The adapter receives the caller's entire packet, including extra
    words. A short packet still reaches the adapter's size check. No
    parameter occupies a stack slot at this entry. *)
Definition entered_generic F w c args :=
  let s := call_machine c in let m := call_memory c in let base := outer F in
  caller_pc s = continuation F /\ limit s - stack_slack + 8 <= stack s /\ stack s mod 16 = 8 /\
  (forall x, loan F x -> mapped s x = mapped base x) /\
  limit s = limit base /\ tls s = tls base /\ stack s <= stack base /\
  retained w base m s (kept F) (readonly F) (arrays F) /\ lock_state w (bytes s) (tls s) = released /\
  linked_prefix s (top_link base base) (top_link base s) (links F) /\
  typed (saved F) w (kept F) m (readonly F) s /\ separated (saved F) (kept F) m (arrays F) s /\
  LocatedMemory.canonical_memory m /\ Runtime.objects_fit (m_regions m) /\ Runtime.freed_empty (m_regions m) /\
  inline_space c /\ (List.length args <= 32)%nat /\ get_reg S64 RDX s = 8 * Z.of_nat (List.length args) /\
  SelectGenericSend.packet_at c (home_lower w (kept F) m (readonly F) s) s 0 args (call_arguments c).

(** The body produces a word and a [[lower]]. The adapter zeroes both
    for a void return. The caller reads them in its own result class.
    The adapter copies a single through EDX, so the high half of
    the word is zero. It copies a double through RDX. *)
Definition buffer_cell w K m ro c v r body o :=
  exists x lw cap,
  SelectGenericSend.cell_at (call_machine c) v 0 x lw /\ home_lower w K m ro v lw cap /\
  (match fn_ret (call_function c),body with
   | RVoid,RetVoid => x = 0 /\ lw = 0 /\ cap = CNone
   | RClass P,Ret (WPtr p) => p = mkPtr x cap
   | RClass W,Ret (WInt z) | RClass L,Ret (WInt z)
   | RClass Single,Ret (WInt z) | RClass Double,Ret (WInt z) => x = z /\ lw = 0 /\ cap = CNone
   | _,_ => False end) /\
  match r with CVoid => o = RetVoid | CResult _ k => o = Ret (SelectAdapterStep.receive k x cap) | _ => False end.

(** Compiled adapters report exactly one word, even for a void return. *)
Definition buffer_payload w K m ro c v r body o :=
  get_reg S64 RDX v = 8 /\ buffer_cell w K m ro c v r body o.

(** A library can return more bytes than the caller reads. The thunk
    skips the unsigned size check when the caller expects no value. *)
Definition result_space r v := match r with
  | CVoid => True
  | _ => 8 <= get_reg S64 RDX v < 2^64 end.

Definition library_payload w K m ro c v r body o :=
  result_space r v /\ buffer_cell w K m ro c v r body o.

Lemma exact_space r v : get_reg S64 RDX v = 8 -> result_space r v.
Proof. intros Size. destruct r; cbn [result_space]; try exact I; rewrite Size; now split. Qed.

(** Our adapter clears the whole register. A library need only clear
    the exception bit that the thunk tests before reading the result. *)
Definition buffer_result w K m ro c v r body o :=
  get_reg S64 RAX v = 0 /\ buffer_payload w K m ro c v r body o.

Definition delivered_generic F w ge c pc v site o m := exists ys conv fr fuel ir body (K : tracked) ro arrays,
  indirect_call_conv (call_function c) (site_result site) (site_args site) (call_arguments c) = Some (Converted ys conv) /\
  packet_frame (call_function c) (ys,call_arguments c) = Some fr /\ fuel < 0 /\
  reachable ge (mkConfig fr [] (call_memory c) fuel) ir /\ c_callers ir = [] /\ final ge ir body /\
  same_exit (Returned pc) body /\ invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some m /\
  (forall n b, In (n,Some b) (fr_locals (c_frame ir)) -> ~ K b) /\
  pc = continuation F /\ restored c pc v /\ SelectInv.callers_linked w (outer F) (call_machine c) v /\
  buffer_result w K m ro c v (site_result site) body o /\
  retained w (outer F) m v K ro arrays /\ lock_state w (bytes v) (tls (outer F)) = released /\
  (forall x, loan F x -> mapped v x = mapped (outer F) x) /\ word_at v (tls (outer F)) = limit (outer F) /\
  returned_slots w F c v K m /\
  SelectRetained.holds (registered_frame w) w c m v K ro arrays /\
  SelectRuntime.preserves w (call_memory c) m.

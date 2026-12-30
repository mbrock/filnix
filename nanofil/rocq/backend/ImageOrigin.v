(** A library call can start in a fixed function or in the private
    body of a variadic function. The entry that supplied the arguments
    determines which stack bytes the library may borrow. No image row
    uses these definitions yet. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow
  Amd64File Amd64AuditCompiler Amd64ProcedureLoop Located Gimso SelectTerms SelectRep
  SelectRuntime SelectContext SelectDriver SelectRouting.
From Backend Require SelectCrossMap SelectMap SelectRetained SelectGenericSend PacketRoot
  SelectLibrary SelectIndirectLink SelectVariadicDepth SelectPacket PacketTransfer.
From Backend Require Import Amd64Step.
Import ListNotations.
Local Open Scope Z_scope.

(** The source determines the loan. Only a fixed entry borrows incoming
    stack words. Neither the outgoing signature nor the private body's
    hidden pointer can enlarge that loan. *)
Definition source w md o := if PacketRoot.adapter o then PacketRoot.Generic.ready w md o
  else SelectRuntime.ready w md o.
Definition lent o := if PacketRoot.adapter o then PacketRoot.lent o else SelectRep.lent o.
Definition backed o v := forall x, lent o x -> mapped v x = mapped (call_machine o) x.

(** A helper counts incoming stack words from the function's parameters.
    An adapter receives its arguments in a buffer, so we give the helper
    a call with no parameters and the same machine state. *)
Definition lender o := if PacketRoot.adapter o then PacketTransfer.physical o else o.

(** The helper may borrow exactly the bytes that the entry supplied. *)
Lemma lender_loan o x : SelectRep.lent (lender o) x <-> lent o x.
Proof.
  unfold lender, lent. destruct (PacketRoot.adapter o) eqn:A; [|reflexivity].
  symmetry. exact (PacketTransfer.physical_loan o x A).
Qed.

(** A function can allocate objects while its caller waits. The linker
    must keep those objects off the stack and preserve the mapping of
    incoming arguments. The caller supplies the remaining facts at entry. *)
Record facts w md o : Prop := {
  initial : source w md o;
  space : PacketRoot.stack_space w o;
  overflow : PacketRoot.overflow_backed w o
}.

(** Both kinds of target need the same chain back to the source.
    The target still determines which argument locations the collector
    can trace. The image asks keep their separate registration tests. *)
Definition provenance w md o F child := let s := call_machine o in let v := call_machine child in
  validated md /\ source w md o /\ outer F = s /\ loan F = lent o /\ stack v < stack s /\
  SelectRetained.surviving s v /\ SelectCrossMap.rows w md s v (top v) /\ SelectMap.outer_mapped s v.
Definition fast w md o F child := provenance w md o F child /\ SelectCrossMap.argument_sources w F child.
Definition generic w md o F child args := let v := call_machine child in let m := call_memory child in
  let K := SelectCrossMap.live w (kept F) v m in provenance w md o F child /\
  SelectGenericSend.packet_at child (home_lower w K m (readonly F) v) v 0 args (call_arguments child).

(** This is the fast image ask with the source substitution expanded.
    The provider still sees the real return PC and its own fixed ABI. *)
From Nanofil Require Import ExternalMachine.
From Backend Require Import SelectCrossEdge SelectImport SelectImportPacket SelectFramedSafety.
Definition ask w A o site b xs m p u F thread D :=
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  let s := call_machine child in let args := site_args site in
  resolved w (rt A) (addr A) (env A) (table A) site b u /\ nth_error (code A) p = Some fast_line /\
  (exists out, nth_error (code A) (S p) = Some (ins0 "jmp" [sym out])) /\ continuation F = k /\
  limit s <= stack s + 2 * import_pop args + import_alloc args + 40 /\
  wire F = args_of (callee b) /\ valid_context w F child /\ entered F w child /\
  fast w (program A) o F child /\ registered_at w thread child F D.

Definition generic_ask w md {rt code} (a : addresses rt code) (table : SelectImport.imports)
    o site b xs m p u F thread D :=
  let n := site_name site in let args := site_args site in let base := get_reg S64 RSI u in
  let k := address_of a (S p) in let child := SelectImport.invoke b xs m u k in
  table n = Some b /\ fast_object w n = None /\
  (exists f block, In (IFunc f) md /\ In block (fn_blocks f) /\
    In (Call (site_result site) (Global n) args) (b_insts block)) /\
  function_lower w n = Some base /\ represents_memory w u m /\
  accessible S64 (base + function_object_generic_entry) u = true /\
  line_at a (SelectLibrary.target u) = None /\
  nth_error code p = Some SelectIndirectLink.generic_line /\
  nth_error code (S p) = Some (ins "test" "b" [imm 1;reg "al"]) /\
  limit u <= stack (call_machine child) - 24 + SelectVariadicDepth.promotion_depth args /\
  continuation F = k /\ (S p < List.length code)%nat /\ valid_context w F child /\
  generic w md o F child (SelectImport.buffer_args args) /\
  SelectIndirectLink.entered_generic F w child (SelectImport.buffer_args args) /\
  SelectImport.registered_generic w thread child F D.

Definition direct_ask w A origin site b xs m p u F thread D name :=
  let n := site_name site in let k := address_of (addr A) (S p) in
  let c := invoke b xs m u k in
  table A n = Some b /\ outside_name (program A) n /\ fn_name (callee b) = n /\
  fn_ret (callee b) = Abi.result_ret (site_result site) /\
  map fst (fn_params (callee b)) = map SelectPacket.arg_class (site_args site) /\
  (exists sig, Abi.call_signature (site_result site) (site_args site) = Some sig /\
    name = entry_symbol (Plan.SigNumber sig) (name_text n) /\ symbol_name b = impl_symbol sig (name_text n)) /\
  nth_error (code A) p = Some (ins0 "call" [sym name]) /\ (S p < List.length (code A))%nat /\
  get_reg S64 RSI u = 0 /\ continuation F = k /\ wire F = args_of (callee b) /\
  limit u <= stack u + SelectImportPacket.import_pop (site_args site) /\
  valid_context w F c /\ entered F w c /\ fast w (program A) origin F c /\
  registered_at w thread c F D.

Definition plain_returns md (s : func -> bool) o := forall g, In (IFunc g) md -> s g = true ->
  g <> call_function o -> In (fn_ret g) [RVoid; RClass W; RClass L].

(** A fixed entry lends the same bytes as before. The two argument
    checks therefore recover the original conditions on the caller. *)
Lemma fast_fixed w md o F c : PacketRoot.adapter o = false ->
  fast w md o F c <-> SelectCrossMap.provenance w md o F c.
Proof. intro H. unfold fast,provenance,source,lent,SelectCrossMap.provenance. rewrite H. tauto. Qed.
Lemma generic_fixed w md o F c args : PacketRoot.adapter o = false ->
  generic w md o F c args <-> SelectImport.generic_provenance w md o F c args.
Proof. intro H. unfold generic,provenance,source,lent,SelectImport.generic_provenance. rewrite H. tauto. Qed.

(** The linker can discharge either library request for a fixed entry
    with the evidence it already has. *)
Lemma ask_fixed w A o site b xs m p u F thread D : PacketRoot.adapter o = false ->
  ask w A o site b xs m p u F thread D <-> SelectCrossEdge.ask w A o site b xs m p u F thread D.
Proof. intro H. unfold ask,SelectCrossEdge.ask,SelectImport.offered. cbn zeta. rewrite fast_fixed by assumption. tauto. Qed.
Lemma generic_ask_fixed w md rt code (a : addresses rt code) table o site b xs m p u F thread D :
  PacketRoot.adapter o = false -> generic_ask w md a table o site b xs m p u F thread D <->
  SelectLibrary.generic_ask w md a table o site b xs m p u F thread D.
Proof. intro H. unfold generic_ask,SelectLibrary.generic_ask. cbn zeta. rewrite generic_fixed by assumption. reflexivity. Qed.

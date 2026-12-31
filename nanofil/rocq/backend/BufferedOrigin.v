(** A fixed function can receive a packet after a signature miss.
    Its body binds the converted arguments. The [[fast-generic-convention|adapter]] reads
    the original packet and borrows no incoming stack arguments. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow
  Amd64File Amd64AuditCompiler Amd64ProcedureLoop Located Gimso SelectTerms SelectRep
  SelectRuntime SelectContext SelectDriver SelectRouting.
From Backend Require BufferEntry BufferBody SelectCrossMap SelectMap SelectGenericSend PacketRoot
  SelectLibrary SelectIndirectLink SelectVariadicDepth SelectPacket PacketTransfer SelectHomes.
From Backend Require Import Amd64Step Amd64Published Amd64Memory Amd64Procedure Amd64StaticUsesLines
  SelectFootprint SelectHeap SelectCrossEdge SelectImport SelectRetained SelectImportPacket SelectFramedSafety.
Import ListNotations.
Local Open Scope Z_scope.

(** A caller can pass a 64-bit integer where a variadic function
    declares a 32-bit parameter. The adapter converts the fixed
    arguments, but va_arg still reads the caller's original words.
    The call history records both lists at the crossing and restores
    them when a nested call returns. *)
Inductive binding := ordinary | packet (converted sent : list Values.word).

(** A packet supplies both lists itself. The record's arguments alone
    give only the converted list for a fixed function or the original
    words for a variadic function. *)
Definition entry_frame how f xs := match how with
  | ordinary => call_frame f xs
  | packet ys raw => packet_frame f (ys,raw)
  end.

Definition reaches_from how E ge c ir := exists fr fuel,
  entry_frame how (call_function c) (call_arguments c) = Some fr /\
  ir_runs E ge (mkConfig fr [] (call_memory c) fuel) ir.

Lemma ordinary_reach E ge c ir : reaches_from ordinary E ge c ir <-> ir_reaches E ge c ir.
Proof. reflexivity. Qed.

(** The source determines the loan. Only a fixed entry borrows incoming
    stack words. Neither the outgoing signature nor the private body's
    hidden pointer can enlarge that loan. *)
Definition buffered o := orb (PacketRoot.adapter o) (BufferEntry.buffer o).
Definition with_arguments o xs := mkFunctionCall (call_label o) (call_function o) xs (call_memory o) (call_machine o).

(** A function that received a packet can make another call. We check
    the original words against the buffer and the converted words
    against the parameter classes. Both lists come from the same push. *)
Definition packet_ready w md o ys xs := let f := call_function o in
  In (IFunc f) md /\ BufferEntry.label f = Some (call_label o) /\
  call_arguments o = (if variadic_func f then xs else ys) /\
  BufferBody.body w md o /\ SelectRetained.preservation w md o /\
  exists site words K ro fr,
    BufferEntry.cells w (with_arguments o xs) K ro site ys words /\
    packet_frame f (ys,xs) = Some fr.

Definition lent o := if buffered o then SelectRep.lent (PacketTransfer.physical o) else SelectRep.lent o.

(** A helper counts incoming stack words from the function's parameters.
    An adapter receives its arguments in a buffer, so we give the helper
    a call with no parameters and the same machine state. *)
Definition lender o := if buffered o then PacketTransfer.physical o else o.

Definition packet_entry w md c site xs := let f := call_function c in
  let s := call_machine c in let m := call_memory c in let ys := call_arguments c in
  In (IFunc f) md /\ variadic_func f = false /\ BufferEntry.label f = Some (call_label c) /\
  BufferBody.body w md c /\ SelectRetained.preservation w md c /\
  SelectContext.static_link w md s (limit s) /\
  stack s mod 16 = 8 /\ stack s + 8 <= size_modulus S64 /\
  (exists thread, stack s <= stack thread /\ SelectRuntime.confined thread (lender c) (registered_frame w)) /\
  exists words K ro fr,
    BufferEntry.cells w (with_arguments c xs) K ro site ys words /\ packet_frame f (ys,xs) = Some fr /\
    backing (limit s - stack_slack) (Amd64AuditWorld.World s m ro (fun _ => CNone)) /\
    private_heap s K m ro (arrays_of s) s /\
    (forall x, reserved s x -> forall b obj, K b -> object_region b (m_regions m) = Some obj ->
      (x < Values.addr b - 16 \/ Z.max (Values.addr b) (r_end obj) <= x) /\ ~ in_array (arrays_of s) b obj x) /\
    caller_roots w K s m /\ cache_state w K m ro s /\ shadow_rules w s K m (arrays_of s) s /\
    protected_apart w s K m (arrays_of s) s /\ BufferBody.registration (registered_frame w) w c K ro.

Record laws (w:world) (md:Syntax.module) (c:function_call) : Prop := {
  fast_names : forall n g sig, local_fast md n g sig -> exists entry, fast_object w n = Some (sig,entry);
  imports : forall n, outside_name md n -> imported w n = true /\ exists b, function_lower w n = Some b;
  imported_values : forall n, Gimso.value_only_import md n ->
    (exists g flag obj, imported_data w n = Some (g,flag) /\
      object_region (global_id (payload_base g)) (m_regions (call_memory c)) = Some obj /\
      r_kind obj = GlobalData /\ r_life obj = Live) \/
    (imported w n = true /\ exists b, function_lower w n = Some b);
  scalar : forall v t m (K : SelectFootprint.tracked) ro arrays b obj a z value,
    represents_memory w v m -> heap_on K m ro arrays v -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> Values.addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end obj -> mapped t = mapped v ->
    (forall x, bytes t x = write_at z (bytes v) a value x) ->
    represents_memory w t (store_bytes m a (Z.of_nat (size_bytes z)) value) /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c));
  pointer : forall v t m (K : SelectFootprint.tracked) ro arrays b obj a p lw,
    represents_memory w v m -> heap_on K m ro arrays v -> authorized w K -> K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> pointer_position (Values.addr b) obj a -> arrays b <> 0 -> ro b = false ->
    access_res m a (Obj b) 8 Write 8 = Some ok -> home_lower w K m ro v lw (ptr_cap p) ->
    0 <= ptr_addr p < 2^64 -> mapped t = mapped v ->
    (forall x, bytes t x = write_at S64 (write_at S64 (bytes v) (arrays b + (a-Values.addr b)) lw) a (ptr_addr p) x) ->
    represents_memory w t (store_aux (store_bytes m a 8 (ptr_addr p)) a (ptr_cap p)) /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c))
}.
Definition fixed_buffer c := andb (BufferEntry.buffer c) (negb (PacketRoot.adapter c)).
Definition room md c := let s := call_machine c in let f := call_function c in
  forall pl rc, Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc ->
    Z.max (limit s - stack_slack) (SelectRep.depth rc) + 24 + stack_bytes (SelectHomes.stack_words f) <= stack s.
Definition fixed_ready w md c how := (laws w md c /\ room md c) /\ exists site xs,
  packet_entry w md c site xs /\ match how with
  | ordinary => True | packet ys raw => ys = call_arguments c /\ raw = xs end.
Definition source w md o how := match how with
  | packet ys xs => packet_ready w md o ys xs
  | ordinary => if fixed_buffer o then fixed_ready w md o ordinary
    else if PacketRoot.adapter o then PacketRoot.Generic.ready w md o else SelectRuntime.ready w md o
  end.
Lemma source_ok w md c site xs : packet_entry w md c site xs ->
  source w md c (packet (call_arguments c) xs).
Proof.
  intros (Member & Fixed & Label & Body & Stable & _ & _ & _ & _ &
    words & K & ro & fr & Cells & Frame & _).
  unfold source,packet_ready. rewrite Fixed.
  exact (conj Member (conj Label (conj eq_refl (conj Body (conj Stable
    (ex_intro _ site (ex_intro _ words (ex_intro _ K (ex_intro _ ro (ex_intro _ fr (conj Cells Frame))))))))))).
Qed.

(** The helper may borrow exactly the bytes that the entry supplied. *)
Lemma lender_loan o x : SelectRep.lent (lender o) x <-> lent o x.
Proof.
  unfold lender, lent. destruct (buffered o); reflexivity.
Qed.

(** Both kinds of target need the same chain back to the source.
    The target still determines which argument locations the collector
    can trace. The image asks keep their separate registration tests. *)
Definition provenance w md o how F child := let s := call_machine o in let v := call_machine child in
  validated md /\ source w md o how /\ outer F = s /\ loan F = lent o /\ stack v < stack s /\
  SelectRetained.surviving s v /\ SelectCrossMap.rows w md s v (top v) /\ SelectMap.outer_mapped s v.
Definition fast w md o how F child := provenance w md o how F child /\ SelectCrossMap.argument_sources w F child.
Definition generic w md o how F child args := let v := call_machine child in let m := call_memory child in
  let K := SelectCrossMap.live w (kept F) v m in provenance w md o how F child /\
  SelectGenericSend.packet_at child (home_lower w K m (readonly F) v) v 0 args (call_arguments child).

(** This is the fast image ask with the source substitution expanded.
    The provider still sees the real return PC and its own fixed ABI. *)
Definition ask w A o how site b xs m p u F thread D :=
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  let s := call_machine child in let args := site_args site in
  resolved w (rt A) (addr A) (env A) (table A) site b u /\ nth_error (code A) p = Some fast_line /\
  (exists out, nth_error (code A) (S p) = Some (ins0 "jmp" [sym out])) /\ continuation F = k /\
  limit s <= stack s + 2 * import_pop args + import_alloc args + 40 /\
  wire F = args_of (callee b) /\ valid_context w F child /\ entered F w child /\
  fast w (program A) o how F child /\ registered_at w thread child F D.

Definition generic_ask w md {rt code} (a : addresses rt code) (table : SelectImport.imports)
    o how site b xs m p u F thread D :=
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
  generic w md o how F child (SelectImport.buffer_args args) /\
  SelectIndirectLink.entered_generic F w child (SelectImport.buffer_args args) /\
  SelectImport.registered_generic w thread child F D.

Definition direct_ask w A origin how site b xs m p u F thread D name :=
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
  valid_context w F c /\ entered F w c /\ fast w (program A) origin how F c /\
  registered_at w thread c F D.

(** A fixed entry lends the same bytes as before. The two argument
    checks therefore recover the original conditions on the caller. *)
Lemma fast_fixed w md o F c : buffered o = false ->
  fast w md o ordinary F c <-> SelectCrossMap.provenance w md o F c.
Proof. intro H. unfold fast,provenance,source,lent,SelectCrossMap.provenance. rewrite H. unfold buffered in H. apply Bool.orb_false_iff in H as [A B]. unfold fixed_buffer. rewrite A,B. tauto. Qed.
Lemma generic_fixed w md o F c args : buffered o = false ->
  generic w md o ordinary F c args <-> SelectImport.generic_provenance w md o F c args.
Proof. intro H. unfold generic,provenance,source,lent,SelectImport.generic_provenance. rewrite H. unfold buffered in H. apply Bool.orb_false_iff in H as [A B]. unfold fixed_buffer. rewrite A,B. tauto. Qed.

(** The linker can discharge either library request for a fixed entry
    with the evidence it already has. *)
Lemma ask_fixed w A o site b xs m p u F thread D : buffered o = false ->
  ask w A o ordinary site b xs m p u F thread D <-> SelectCrossEdge.ask w A o site b xs m p u F thread D.
Proof. intro H. unfold ask,SelectCrossEdge.ask,SelectImport.offered. cbn zeta. rewrite fast_fixed by assumption. tauto. Qed.
Lemma generic_ask_fixed w md rt code (a : addresses rt code) table o site b xs m p u F thread D :
  buffered o = false -> generic_ask w md a table o ordinary site b xs m p u F thread D <->
  SelectLibrary.generic_ask w md a table o site b xs m p u F thread D.
Proof. intro H. unfold generic_ask,SelectLibrary.generic_ask. cbn zeta. rewrite generic_fixed by assumption. reflexivity. Qed.

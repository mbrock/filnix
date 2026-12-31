(** The file runner calls an outside function without pushing a return
    address. The callee's proof starts after that push. We give it the
    address of the next instruction in the thunk, where the runner will
    resume if the function returns. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Nanofil Require IRNotation.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64File Amd64AuditInterface Gimso SelectRep SelectFile
  SelectRuntime SelectHomes SelectContext SelectFramedSafety SelectPrefix SelectPacket SelectImportPacket OpenIR.
From Backend Require Import Amd64ProcedureLoop SelectIndirectLink.
From Backend Require SelectFastSource SelectFree SelectCrossMap SelectGenericSend SelectResult.
From Backend Require Import SelectFramed.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Record binding := Binding {
  symbol_name : string;
  callee : func;
  environment : genv
}.

Definition imports := name -> option binding.

Definition fast_line := ins "call" "q" [ind (Layout.mem function_object_fast_entry "rsi")].

Definition invoke b xs m u k := mkFunctionCall (symbol_name b) (callee b) xs m (push_address u k).

Section Link.
Context (OutsideStep : OpenIR.effect).
Context (w : SelectRuntime.world) (rt : linkage) {code : list line}
  (a : addresses rt code) (ge : genv) (table : imports).

(** Two getters can return the same object. The machine chooses one
    helper at its fast address. That helper must return and stop just
    as the imported name promises in every machine state. *)
Definition entry_for addr logical := line_at a addr = None /\ exists key,
  external_at a addr = Some key /\ reporter_reason key = None /\
  key <> "filc_optimized_access_check_fail" /\
  forall u, call_helper rt key u = call_helper rt logical u /\
            helper_stop rt key u = helper_stop rt logical u.

(** The thunk can use the fast entry only when the signature agrees.
    The link must resolve the word it actually reads from the function
    object to the public implementation in the other file. *)
Definition resolved site b u :=
  let n := site_name site in let g := callee b in let base := get_reg S64 RSI u in
  let target := read_at S64 (bytes u) base in
  table n = Some b /\ find_fn ge n = None /\ external_target ge n = true /\
  is_free_name n = false /\ fn_name g = n /\ find_fn (environment b) n = Some (Semantics.Defined g) /\
  variadic_func g = false /\ fn_ret g = Abi.result_ret (site_result site) /\
  map fst (fn_params g) = map arg_class (site_args site) /\
  (exists sig, Abi.call_signature (site_result site) (site_args site) = Some sig /\
    symbol_name b = impl_symbol sig (name_text n)) /\
  function_lower w n = Some base /\ symbol_address rt (function_object_symbol (name_text n)) = Some (base - 16) /\
  accessible S64 base u = true /\ entry_for target (symbol_name b) /\
  reporter_reason (symbol_name b) = None /\ symbol_name b <> "filc_optimized_access_check_fail".

(** The generic adapter and the import thunk emit the same indirect
    call, but only the thunk jumps to its epilogue on return. The
    caller also shows how it built the stack and where the collector
    can find each pointer argument. *)
Definition offered md o site b xs m pc u F :=
  let k := address_of a (S pc) in let inner := invoke b xs m u k in
  let child := call_machine inner in let args := site_args site in
  resolved site b u /\ nth_error code pc = Some fast_line /\
  (exists out, nth_error code (S pc) = Some (ins0 "jmp" [sym out])) /\ continuation F = k /\
  limit child <= stack child + 2 * import_pop args + import_alloc args + 40 /\
  wire F = args_of (callee b) /\ valid_context w F inner /\ entered F w inner /\
  SelectCrossMap.provenance w md o F inner.

Definition registration_valid thread inner F D :=
  confined thread inner D /\ numbered_roots D w (call_machine inner) /\
  (forall x, private D x -> forall n g flag, data_cache w n = Some (g,flag) ->
    x < address g \/ address g+16 <= x) /\
  typed D w (kept F) (call_memory inner) (readonly F) (call_machine inner) /\
  separated D (kept F) (call_memory inner) (arrays F) (call_machine inner) /\
  (forall b, hidden D b -> ~ kept F b) /\
  forall b, hidden D b -> exists e,
    object_region b (m_regions (call_memory inner)) = Some (mkRegion b e Stack Live).

(** Checking the words on a list cannot tell us whether someone left
    a word off it. Each caller adds the bytes above the return address
    except those it lends to the callee. It also adds its saved pointers. *)
Definition registered_at thread inner F D :=
  registration_valid thread inner F D /\
  (forall x, private D x <-> private (registered_frame w) x \/
    (stack (call_machine inner) + 8 <= x < stack (outer F) + 8 /\ ~ lent inner x)) /\
  (forall x cap, roots D x cap <-> roots (registered_frame w) x cap \/ roots (saved F) x cap) /\
  (forall b, hidden D b <-> hidden (registered_frame w) b \/ hidden (saved F) b) /\
  (forall i, SelectRuntime.pins D i <-> frozen (private D) (call_machine inner) (Values.addr i) /\ present (kept F) (call_memory inner) i) /\
  (forall k i, handle_pins D k i <-> frozen (private D) (call_machine inner) (Values.addr i) /\ handles (kept F) k i).

(** The collector can scan the caller's stack while an imported function
    runs. The caller must account for every ordinary slot in the linked
    frames at entry. The callee must do the same when it returns. It
    also protects the words that suspended callers registered outside
    the space they lent it.

    A normal return advances the caller's IR.
    If the runtime stops instead, it must report an allowed exception.
    The absence of a next step alone does not count as a stop. *)
Definition imports_on (library : Z -> bool) run md origin := forall site b xs m pc u F thread D,
  offered md origin site b xs m pc u F ->
  let k := address_of a (S pc) in let inner := invoke b xs m u k in
  registered_at thread inner F D ->
  if library (word_at u (get_reg S64 RSI u)) then
    match call_helper rt (symbol_name b) u with
    | Some v => exists o m', delivered_by run F (rebind w D) (environment b) inner k v o m' /\ LinkedIR.accepted OutsideStep ge site xs m o m'
    | None => exists why, helper_stop rt (symbol_name b) u = Some why /\
        runtime_exception (RuntimeStop (symbol_name b) why) u
    end
  else True.

Definition imports_by := imports_on (fun _ => true).
Definition honest_imports md := forall origin, imports_by reachable md origin.
Definition open_imports_on library := imports_on library (ir_runs OutsideStep).
Definition open_imports := open_imports_on (fun _ => true).

Lemma unresolved md : (forall n, table n = None) -> honest_imports md.
Proof. intros Empty origin site b xs m pc u F thread D [[Link _] _]. now rewrite Empty in Link. Qed.

(** The callee proves what happens at each return. The linker must
    still show that the helper runs that callee and that its IR obeys
    the effect promised to the caller. *)
Theorem from_callees md :
  (forall origin site b xs m pc u F thread D, offered md origin site b xs m pc u F ->
    let k := address_of a (S pc) in let inner := invoke b xs m u k in
    registered_at thread inner F D ->
    match call_helper rt (symbol_name b) u with
    | Some v => exists other (dst : addresses rt other),
        protects dst F (rebind w D) (environment b) inner /\ ends dst F inner (Procedure (Returned k)) v /\
        forall o m', delivered_with F (rebind w D) (environment b) inner k v o m' -> LinkedIR.accepted OutsideStep ge site xs m o m'
    | None => exists why, helper_stop rt (symbol_name b) u = Some why /\
        runtime_exception (RuntimeStop (symbol_name b) why) u
    end) -> honest_imports md.
Proof.
  intros Link origin site b xs m pc u F thread D Entry. cbn zeta. intro Reg.
  specialize (Link origin site b xs m pc u F thread D Entry Reg).
  destruct (call_helper rt (symbol_name b) u) as [v|]; [|exact Link].
  destruct Link as (other & dst & [_ Return] & Run & Effect).
  destruct (proj2 (Return _ _ Run) _ eq_refl) as (o & m' & Post).
  exists o,m'. split; [exact Post|now apply Effect].
Qed.
End Link.

Arguments entry_for {rt code} a addr logical.

(** When one file calls another, the caller needs to know where the
    function starts and how much stack it needs. This table accepts
    only fast entries. Each call must match the function's signature
    and leave room for both packets and the first stack check.
    For a single file, [SelectLibrary.linked_imports] also accepts
    libraries that take arguments in a buffer.

    When the caller also copies the function's address, the IR needs
    the same pointer as the [[getter]]. The linker places the function
    object sixteen bytes after the symbol that names its header. *)
Definition linked_imports w md {rt code} (a : addresses rt code) ge (table : imports) :=
  (forall n b, table n = Some b ->
    outside_name md n /\ find_fn ge n = None /\ external_target ge n = true /\
    (copies_global md n -> forall base, function_lower w n = Some base -> lookup n (ge_globals ge) = Some (mkPtr base (Fn n))) /\
    is_free_name n = false /\ fn_name (callee b) = n /\
    find_fn (environment b) n = Some (Semantics.Defined (callee b)) /\ variadic_func (callee b) = false /\
    reporter_reason (symbol_name b) = None /\ symbol_name b <> "filc_optimized_access_check_fail" /\
    exists sig entry, fast_object w n = Some (sig,entry) /\ symbol_name b = impl_symbol sig (name_text n) /\
      entry_for a entry (symbol_name b)) /\
  forall n f block d args, outside_name md n -> In (IFunc f) md -> In block (fn_blocks f) ->
    In (Call d (Global n) args) (b_insts block) -> exists b sig entry,
    table n = Some b /\ Abi.call_signature d args = Some sig /\ fast_object w n = Some (sig,entry) /\
    fn_ret (callee b) = Abi.result_ret d /\ map fst (fn_params (callee b)) = map arg_class args /\
    let dst := ge_module (environment b) in In (IFunc (callee b)) dst /\ exists spec,
      function_interface (Abi.module_symbols dst) (callee b) = Some spec /\ symbol spec = symbol_name b /\
      2 * import_pop args + import_alloc args + 24 + Amd64AuditWorld.stack_depth (bounds spec) <= stack_slack.

(** A caller can copy a function's address or receive it as an
    argument. In the first case we already know which function it
    calls. In the second case the linker must tell us where each
    local function starts. *)
Definition needs_dynamic (md : Syntax.module) := existsb (fun item => match item with
  | IFunc f => existsb (fun block => existsb (fun inst => match inst with
      | Let _ F CheckFunction [Tmp p] => match SelectFastSource.copied_function f p with
        | None => true | Some _ => false end
      | _ => false end) (b_insts block)) (fn_blocks f)
  | _ => false end) md.

Section DynamicSites.
Import IRNotation.

Example parameter_target : needs_dynamic [IFunc ir_fn{ "export" "caller"(P %"p") -> RVoid {
  @"entry": %"q" : F = CheckFunction %"p"; rawcall void %"q"() => ret void
} }] = true.
Proof. reflexivity. Qed.

Example copied_target : needs_dynamic [IFunc ir_fn{ "export" "caller"() -> RVoid {
  @"entry": %"p" : P = Copy $"inner"; %"q" : F = CheckFunction %"p"; rawcall void %"q"() => ret void
} }] = false.
Proof. reflexivity. Qed.
End DynamicSites.

Lemma dynamic_site md f block q p : In (IFunc f) md -> In block (fn_blocks f) ->
  In (Let q F CheckFunction [Tmp p]) (b_insts block) -> SelectFastSource.copied_function f p = None ->
  needs_dynamic md = true.
Proof.
  intros Member Block Site Unknown. apply existsb_exists. exists (IFunc f). split; [exact Member|].
  apply existsb_exists. exists block. split; [exact Block|]. apply existsb_exists.
  exists (Let q F CheckFunction [Tmp p]). split; [exact Site|]. cbn beta iota. now rewrite Unknown.
Qed.

(** Every call signature is nonzero. A [GenericOnly] object stores
    zero in its signature word, so calls can only reach its adapter. *)
Definition generic_header w base generic := base+24 <= size_modulus S64 /\
  forall v m, represents_memory w v m -> accessible S64 (base+16) v = true /\
    word_at v (base+16) = 0 /\ accessible S64 (base+8) v = true /\ word_at v (base+8) = generic.

(** A local function object must point to this file's adapter. The linker
    must check the address even when a fixed function has too many
    parameters for a fast entry. It must also handle a shared library
    that overrides a strong export. Our examples cover neither case. *)
Definition dynamic_links_on (s : func -> bool) w md {rt code} (a : addresses rt code) ge := needs_dynamic md = true ->
  (forall n g b, find_direct n md = Some (Semantics.Defined g) -> function_lower w n = Some b ->
    lookup n (ge_globals ge) = Some (mkPtr b (Fn n))) /\
  (forall n g sig need ws res b, find_direct n md = Some (Semantics.Defined g) ->
    function_lower w n = Some b -> Abi.public_object g = Some (FastAndGeneric sig need ws res) ->
    exists entry, fast_object w n = Some (sig,entry)) /\
  (forall n g sig entry b pc v m, find_direct n md = Some (Semantics.Defined g) ->
    (exists need ws res, Abi.public_object g = Some (FastAndGeneric sig need ws res)) ->
    fast_object w n = Some (sig,entry) -> function_lower w n = Some b ->
    label_pc code (".L" ++ name_text n ++ "..generic") = Some pc -> represents_memory w v m ->
    word_at v (b+8) = address_of a pc) /\
  (forall n g need ws res b, Abi.weak_defined (Abi.module_symbols md) n = false ->
    find_direct n md = Some (Semantics.Defined g) ->
    function_lower w n = Some b -> Abi.public_object g = Some (GenericOnly need ws res) ->
    exists adapter, fast_object w n = None /\ generic_header w b adapter /\
      forall pc, label_pc code (impl_symbol 0 (name_text n)) = Some pc -> adapter = address_of a pc) /\
  (** When a selected caller supplies enough arguments, the adapter
      calls through the [.body] word in [.data.rel.ro]. The linker
      must resolve that word to the implementation in this file.
      An export that another library preempts can fail this check. *)
  forall n g b f block q r args sig, find_direct n md = Some (Semantics.Defined g) ->
    function_lower w n = Some b -> Abi.weak_defined (Abi.module_symbols md) n = false ->
    variadic_func g = true -> In (IFunc f) md -> s f = true -> In block (fn_blocks f) ->
    In (RawCall r (Tmp q) args) (b_insts block) -> Abi.call_signature r args = Some sig ->
    sig <> Abi.never_signature -> (List.length (fn_params g) <= List.length args <= 32)%nat ->
    exists body, linked_word rt (impl_symbol 0 (name_text n) ++ ".body") 0 = Some body /\
      forall v m, represents_memory w v m -> accessible S64 body v = true /\
        forall pl pc, Abi.lower_function (Abi.module_symbols md) g = Some pl ->
          label_pc code (impl_symbol (pl_sig pl) (name_text n)) = Some pc -> word_at v body = address_of a pc.

Definition dynamic_links w md {rt code} (a : addresses rt code) ge :=
  dynamic_links_on (fun _ => true) w md a ge.

Lemma restrict_dynamic s t w md {rt code} (a : addresses rt code) ge :
  (forall f, In (IFunc f) md -> t f = true -> s f = true) ->
  dynamic_links_on s w md a ge -> dynamic_links_on t w md a ge.
Proof.
  intros Sub Links Need. destruct (Links Need) as (Globals & Fast & Generic & Only & Body).
  split; [exact Globals|]. split; [exact Fast|]. split; [exact Generic|]. split; [exact Only|].
  intros n g b f block q r args sig Find Pin Strong Var Member Active.
  exact (Body n g b f block q r args sig Find Pin Strong Var Member (Sub f Member Active)).
Qed.

Section Indirect.
Context (OutsideStep : OpenIR.effect).
Context (w : SelectRuntime.world) (md : Syntax.module) {rt code} (a : addresses rt code) (ge : genv).

(** The symbol is the link map's key for the entry in the getter's
    object. The library may use another name for that address. *)
Definition outside_entry addr symbol := line_at a addr = None /\ external_at a addr = Some symbol /\
  reporter_reason symbol = None /\ symbol <> "filc_optimized_access_check_fail".

Lemma same_entry addr s : outside_entry addr s -> entry_for a addr s.
Proof.
  intros (Local & Key & Ordinary & Check). split; [exact Local|].
  exists s. repeat split; assumption.
Qed.

Definition compatible_result := SelectResult.compatible_result.

(** A fast callee returns its own value in RDX. A caller that asks
    for a 32-bit integer observes only the low half of that value. *)
Definition observed := LinkedIR.observed.

(** The signature counts both integer widths as one class. For a fast
    call we also compare the IR classes. This comparison concerns all
    matching call shapes in the file, regardless of the pointer value.
    A matching call may use a shared fast entry. The adapter already
    has a name that the linker chooses. *)
Definition indirect_row n base b tag adapter :=
  let g := callee b in
  function_pointer ge n = Some (mkPtr base (Fn n)) /\ find_fn ge n = None /\
  (if is_free_name n then n = free_name /\ g = free_signature n /\ tag = 1065 /\
     adapter = "pizlonated2ET1065" /\ SelectFree.free_library w a ge
   else find_fn (environment b) n = Some (Semantics.Defined g)) /\
  fn_name g = n /\
  In (fn_ret g) [RVoid; RClass W; RClass L; RClass P; RClass Single; RClass Double] /\
  exists fast generic, outside_entry generic adapter /\
  ((fast_object w n = Some (tag,fast) /\
    0 < tag < Abi.never_signature /\
    (exists need ws res, Abi.public_object g = Some (FastAndGeneric tag need ws res)) /\
    (forall v m, represents_memory w v m -> word_at v (base+8) = generic)) \/
   (tag = 0 /\ fast = 0 /\ fast_object w n = None /\
    (exists need ws res, Abi.public_object g = Some (GenericOnly need ws res)) /\ generic_header w base generic)) /\
  forall f block q r args, In (IFunc f) md -> In block (fn_blocks f) ->
    In (RawCall r (Tmp q) args) (b_insts block) -> (List.length args <= 32)%nat ->
    tag <> Abi.never_signature ->
    Abi.call_signature r args = Some tag ->
    (List.length (Abi.fast_params (fn_params g)) <= 32)%nat /\
    symbol_name b = impl_symbol tag (name_text n) /\ entry_for a fast (symbol_name b) /\
    compatible_result (fn_ret g) (Abi.result_ret r) /\
    Semantics.same_words (map fst (fn_params g)) (map SelectPacket.arg_class args) = true.

Lemma object_tag n base b tag adapter : indirect_row n base b tag adapter -> tag <> Abi.never_signature.
Proof.
  intros (_ & _ & _ & _ & _ & fast & generic & _ & [[_ Bound]|[-> _]] & _).
  - lia.
  - discriminate.
Qed.

(** The adapter borrows no incoming stack slots. Using the body's
    fast signature to compute the loan would expose part of the
    caller's frame when the body has a long parameter list. *)
Definition registered_generic thread inner F D :=
  let s := call_machine inner in
  ((forall x, private D x -> stack s+8 <= x < stack thread+8 /\ ~ reserved s x) /\
  numbered_roots D w s /\
  (forall x, private D x -> forall n g flag, data_cache w n = Some (g,flag) ->
    x < address g \/ address g+16 <= x) /\
  typed D w (kept F) (call_memory inner) (readonly F) s /\
  separated D (kept F) (call_memory inner) (arrays F) s /\
  (forall b, hidden D b -> ~ kept F b) /\
  (forall b, hidden D b -> exists e,
    object_region b (m_regions (call_memory inner)) = Some (mkRegion b e Stack Live))) /\
  (forall x, private D x <-> private (registered_frame w) x \/
    (stack s + 8 <= x < stack (outer F) + 8 /\ ~ reserved s x)) /\
  (forall x cap, roots D x cap <-> roots (registered_frame w) x cap \/ roots (saved F) x cap) /\
  (forall b, hidden D b <-> hidden (registered_frame w) b \/ hidden (saved F) b) /\
  (forall i, SelectRuntime.pins D i <-> frozen (private D) s (Values.addr i) /\ present (kept F) (call_memory inner) i) /\
  (forall k i, handle_pins D k i <-> frozen (private D) s (Values.addr i) /\ handles (kept F) k i).

(** The adapter has not installed the body's parameters yet. The caller
    shows that the collector can reach the objects in the thread buffer
    by following the saved frames. *)
Definition generic_provenance o F c args := let base := call_machine o in let v := call_machine c in
  let m := call_memory c in let K := SelectCrossMap.live w (kept F) v m in
  validated md /\ ready w md o /\ outer F = base /\ loan F = lent o /\ stack v < stack base /\
  SelectRetained.surviving base v /\ SelectCrossMap.rows w md base v (top v) /\ SelectMap.outer_mapped base v /\
  SelectGenericSend.packet_at c (home_lower w K m (readonly F) v) v 0 args (call_arguments c).

(** The generic caller saves all 64 bits of a double. A variadic callee
    copies every auxiliary word when it promotes the packet, so the
    caller must clear the double's auxiliary word too. Only the saved
    cells use this description. The signature, register assignments and
    IR conversion still use the original argument classes. *)
Definition buffer_args (args : list arg) :=
  map (fun a => match a with Arg Double src => Arg L src | _ => a end) args.

Definition offered_indirect o site c pc F (fast : bool) :=
  continuation F = address_of a (S pc) /\ (S pc < List.length code)%nat /\ valid_context w F c /\
  (if fast then SelectCrossMap.provenance w md o F c else generic_provenance o F c (buffer_args (site_args site))) /\
  if fast then nth_error code pc = Some fast_line /\ wire F = args_of (call_function c) /\ entered F w c
  else nth_error code pc = Some generic_line /\ entered_generic F w c (buffer_args (site_args site)).

(** A call without doubles gives the adapter exactly the same packet
    as before, including every pointer and its [[lower]]. *)
Lemma offered_without_double o site c pc F fast :
  (forall src, ~ In (Arg Double src) (site_args site)) ->
  offered_indirect o site c pc F fast <->
  continuation F = address_of a (S pc) /\ (S pc < List.length code)%nat /\ valid_context w F c /\
  (if fast then SelectCrossMap.provenance w md o F c else generic_provenance o F c (site_args site)) /\
  if fast then nth_error code pc = Some fast_line /\ wire F = args_of (call_function c) /\ entered F w c
  else nth_error code pc = Some generic_line /\ entered_generic F w c (site_args site).
Proof.
  intro NoDouble. assert (Same : buffer_args (site_args site) = site_args site).
  { unfold buffer_args. revert NoDouble. generalize (site_args site).
    intros args. induction args as [|[k src] rest IH]; intro NoneD; [reflexivity|].
    cbn [map]. rewrite IH by (intros v InV; apply (NoneD v); now right).
    destruct k; try reflexivity. exfalso. apply (NoneD src). now left. }
  unfold offered_indirect. now rewrite Same.
Qed.

Lemma buffered_packet c R v args : forall xs i,
  SelectGenericSend.packet_at c R v i args xs ->
  SelectGenericSend.packet_at c R v i (buffer_args args) xs.
Proof.
  induction args as [|[k src] rest IH]; intros [|x xs] i H; try contradiction; [exact I|].
  destruct H as [(data & aux & Cell & D) Rest].
  destruct k; try (split; [exists data,aux; split; assumption|apply IH; exact Rest]).
  all: exfalso; destruct x; exact D.
Qed.

Lemma offered_plain o site c pc F (fast : bool) :
  continuation F = address_of a (S pc) /\ (S pc < List.length code)%nat /\ valid_context w F c /\
  (if fast then SelectCrossMap.provenance w md o F c else generic_provenance o F c (site_args site)) /\
  (if fast then nth_error code pc = Some fast_line /\ wire F = args_of (call_function c) /\ entered F w c
   else nth_error code pc = Some generic_line /\ entered_generic F w c (site_args site)) ->
  offered_indirect o site c pc F fast.
Proof.
  destruct fast; [exact (fun H => H)|]. intros (Pc & Bound & Valid & Origin & Line & Entry).
  split; [exact Pc|]. split; [exact Bound|]. split; [exact Valid|]. split.
  - unfold generic_provenance in *. repeat (destruct Origin as [H Origin]; split; [exact H|]; clear H).
    now apply buffered_packet.
  - split; [exact Line|]. unfold entered_generic in *.
    unfold buffer_args. rewrite length_map.
    repeat (destruct Entry as [H Entry]; split; [exact H|]; clear H).
    now apply buffered_packet.
Qed.

(** Reading a double through the adapter uses the same bits as reading
    a long, even when the callee expects a pointer. *)
Lemma buffered_conversion f r args xs :
  indirect_call_conv f r (buffer_args args) xs = indirect_call_conv f r args xs.
Proof.
  unfold indirect_call_conv,buffer_args. rewrite length_map.
  generalize (map fst (fn_params f)) as ps. intros ps.
  destruct (Nat.ltb _ _); [reflexivity|].
  match goal with
  | |- (match ?l with Some _ => _ | None => _ end) = (match ?r with Some _ => _ | None => _ end) =>
    enough (Same : l = r) by now rewrite Same
  end.
  revert args xs. induction ps as [|p ps IH]; intros [|[k src] args] [|x xs]; try reflexivity.
  cbn [List.length firstn map combine map2_option fst snd].
  rewrite IH. destruct k; reflexivity.
Qed.

Definition indirect_site (cfg : config) site :=
  let fr := c_frame cfg in let n := site_name site in
  fr_doomed fr = None /\ exists q b,
    fr_at fr = Exec (site_label site)
      (RawCall (site_result site) (Tmp q) (site_args site) :: site_rest site) (site_jump site) /\
    value_x ge (fr_env fr) F (Tmp q) = Some (WPtr (mkPtr b (Fn n))) /\
    function_pointer ge n = Some (mkPtr b (Fn n)) /\
    function_check_res ge (mkPtr b (Fn n)) = Some ok /\ find_fn ge n = None.

Lemma ordinary_site cfg site : indirect_site cfg site /\ is_free_name (site_name site) = false <->
  checked_indirect_site ge cfg site.
Proof.
  split.
  - intros [(D & q & b & At & V & G & C & N) H]. split; [exact D|]. exists q,b. now repeat split.
  - intros (D & q & b & At & V & G & C & N & H). split; [|exact H]. split; [exact D|]. exists q,b. now repeat split.
Qed.

(** The adapter clears the first two buffer slots after free returns.
    It neither publishes cache entries nor writes a frame origin.
    It therefore uses the same frame and cache policy as fast free.
    We measure the caller's stack before the return address is pushed.
    The adapter calls free without polling or allocating. We model an
    isolated mutator and assume that no concurrent sweep or scavenger
    changes the storage in its incoming heap footprint. *)
Definition adapter_return o F D inner u p v m' :=
  let m := call_memory inner in let K := kept F in let ro := readonly F in let arr := arrays F in
  let s := call_machine inner in
  free_res (WPtr p) m = Some (ok,m') /\
  SelectFree.adapter_writes u v (ptr_addr p) /\ mapped v = mapped u /\
  restored inner (continuation F) v /\ (forall x, stack_word u 0 None x -> same_word u v x) /\
  get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = 8 /\ SelectGenericSend.cell_at s v 0 0 0 /\
  lock_state w (bytes v) (tls s) = lock_state w (bytes s) (tls s) /\
  represents_memory w v m' /\ keeps_heap (rebind w D) K (fun d => d = o) s v m ro arr K m' ro arr /\
  frame_unchanged D s v /\ metadata_kept w s v /\ frame_storage w o SelectFree.implementation s v /\
  word_at v (tls s) = word_at s (tls s) /\ cache_effect w o SelectFree.implementation s v.

Definition adapter_free o F D inner site u :=
  let m := call_memory inner in let lw := word_at u (tls u + thread_cc_inline_aux_buffer) in
  exists p words,
  indirect_call_conv (free_signature free_name) (site_result site) (site_args site) (call_arguments inner) =
    Some (Converted [WPtr p] words) /\ SelectGenericSend.cell_at u u 0 (ptr_addr p) lw /\
  match call_helper rt "pizlonated2ET1065" u with
  | Some v => exists m', adapter_return o F D inner u p v m'
  | None => exists stop, helper_stop rt "pizlonated2ET1065" u = Some stop /\
    (stop = Exhausted \/ exists why, free_res (WPtr p) m = Some (RTrap why,m) /\
     (stop = FailedCheck lw (Some why) \/
      (stop = FailedFreeGlobal lw /\ free_global m u lw (ptr_addr p) why)))
  end.

(** The promise covers only calls in the selected functions.
    The adapter checks the byte count before calling the body. When
    the packet is short, the link records the argument-size failure.
    The caller observes only that the outside function ended the run.

    A mismatched call that sends a double is now offered too. Its cell
    holds a 64-bit word with a zero auxiliary word. When [needs_dynamic]
    is true, a [RawCall] with a double argument in the selected scope
    asks more of every outside function object with a different tag. *)
Definition promise_at_on (s : func -> bool) n base b tag adapter o := forall site cfg xs pc u F thread D sig,
  site_name site = n -> indirect_site cfg site ->
  (exists f block q, In (IFunc f) md /\ s f = true /\ In block (fn_blocks f) /\
    In (RawCall (site_result site) (Tmp q) (site_args site)) (b_insts block)) ->
  map_option (arg_x ge (fr_env (c_frame cfg))) (site_args site) = Some xs ->
  Abi.call_signature (site_result site) (site_args site) = Some sig ->
  get_reg S64 RSI u = base -> represents_memory w u (c_mem cfg) ->
  let fast := sig =? tag in let symbol := if fast then symbol_name b else adapter in
  forall ys, (if fast then indirect_call_conv (callee b) (site_result site) (site_args site) xs =
    Some (Converted ys None) else ys = xs) ->
  let k := address_of a (S pc) in let inner := mkFunctionCall symbol (callee b) ys (c_mem cfg) (push_address u k) in
  offered_indirect o site inner pc F fast ->
  (if fast then registered_at w thread inner F D else registered_generic thread inner F D) ->
  if (List.length (site_args site) <? List.length (fn_params (callee b)))%nat then
    fast = false /\ call_helper rt symbol u = None /\ helper_stop rt symbol u = Some CallbackExit /\
    indirect_call_conv (callee b) (site_result site) (site_args site) xs = Some (ConvTrap ArgumentSize)
  else if is_free_name n then (if fast then True else adapter_free o F D inner site u)
  else match call_helper rt symbol u with
  | Some v => exists o m', (if fast then delivered_with F (rebind w D) (environment b) inner k v o m'
      else delivered_generic F (rebind w D) (environment b) inner k v site o m') /\
      LinkedIR.accepted OutsideStep ge site xs (c_mem cfg) (if fast then observed (site_result site) o else o) m'
  | None => exists why, helper_stop rt symbol u = Some why /\ runtime_exception (RuntimeStop symbol why) u
  end.

Definition promise_on s n base b tag adapter := forall o, promise_at_on s n base b tag adapter o.
Definition promise := promise_on (fun _ => true).

Definition accounts_on s := needs_dynamic md = true -> forall n base, function_lower w n = Some base ->
  (exists g, find_direct n md = Some (Semantics.Defined g)) \/
  exists b tag adapter, indirect_row n base b tag adapter /\ promise_on s n base b tag adapter.

Definition accounts := accounts_on (fun _ => true).

(** A smaller scope needs the same function objects. Each adapter need
    only answer calls that remain in that scope. *)
Lemma restrict_accounts s t :
  (forall f, In (IFunc f) md -> t f = true -> s f = true) ->
  accounts_on s -> accounts_on t.
Proof.
  intros Sub Account Need n base Pin.
  destruct (Account Need n base Pin) as [Local|(b & tag & adapter & Row & Offer)]; [now left|].
  right. exists b,tag,adapter. split; [exact Row|].
  intros o site cfg xs pc u F thread D sig Name Site (f & block & q & Member & Active & Block & At).
  apply (Offer o site cfg xs pc u F thread D sig Name Site).
  exists f,block,q. exact (conj Member (conj (Sub f Member Active) (conj Block At))).
Qed.
End Indirect.
Definition variadic_site md n g :=
  find_direct n md = Some (Semantics.Defined g) /\ variadic_func g = true /\
  exists f block d args, In (IFunc f) md /\ In block (fn_blocks f) /\
    In (Call d (Global n) args) (b_insts block).

(** A direct call to a variadic definition goes through the generic
    entry. The loader puts zero in the signature word and relocates
    the two addresses that lead to the adapter and its private body. *)
Definition variadic_link w md {rt code} (a : addresses rt code) n g :=
    let generic := impl_symbol 0 (name_text n) in
    exists b body adapter, function_lower w n = Some b /\ generic_header w b adapter /\
      (forall pc, label_pc code generic = Some pc -> adapter = address_of a pc) /\
      linked_word rt (generic ++ ".body") 0 = Some body /\
      forall v m, represents_memory w v m ->
        accessible S64 body v = true /\
        forall pl pc, Abi.lower_function (Abi.module_symbols md) g = Some pl ->
          label_pc code (impl_symbol (pl_sig pl) (name_text n)) = Some pc -> word_at v body = address_of a pc.

Definition variadic_links w md {rt code} (a : addresses rt code) :=
  forall n g, variadic_site md n g -> variadic_link w md a n g.

Definition links OutsideStep w table rt code (a : addresses rt code) md ge :=
  linked_imports w md a ge table /\ honest_imports OutsideStep w rt a ge table md /\
  (dynamic_links w md a ge /\ accounts OutsideStep w md a ge) /\
  SelectFree.free_links w a md ge /\ variadic_links w md a.

Definition open_links OutsideStep w table rt code (a : addresses rt code) md ge origin :=
  linked_imports w md a ge table /\ open_imports OutsideStep w rt a ge table md origin /\
  (dynamic_links w md a ge /\ accounts OutsideStep w md a ge) /\
  SelectFree.free_links w a md ge /\ variadic_links w md a.

(** A callee that never uses an outside call can run under any policy
    for imports. Each step of its closed run is also an ordinary step
    of the open machine. *)
Lemma open_closed E w table rt code (a : addresses rt code) md ge origin :
  links E w table rt code a md ge -> open_links E w table rt code a md ge origin.
Proof.
  intros (Rows & Calls & Rest). split; [exact Rows|]. split; [|exact Rest].
  intros site b xs m pc u F thread D Offer. cbn zeta. intro Registered.
  specialize (Calls origin site b xs m pc u F thread D Offer Registered).
  destruct (call_helper rt (symbol_name b) u) as [v|]; [|exact Calls].
  destruct Calls as (o & t & (fr & fuel & ir & K & ro & arr & Start & Neg & Run & Post) & Accept).
  exists o,t. split; [|exact Accept]. exists fr,fuel,ir,K,ro,arr.
  split; [exact Start|]. split; [exact Neg|]. split; [|exact Post].
  clear -Run. unfold ir_runs,open_reachable. induction Run; eauto using rt_step, rt_trans, rt_refl, open_core.
Qed.

Lemma no_imports OutsideStep w rt code (a : addresses rt code) md ge :
  (forall n, ~ outside_name md n) /\ needs_dynamic md = false /\ ~ SelectFree.required md /\
  (forall n g, ~ variadic_site md n g) ->
  links OutsideStep w (fun _ => None) rt code a md ge.
Proof.
  intros (Closed & Static & Free & Fixed). split; [split; [discriminate|intros n f block d args Site; exact (False_rect _ (Closed n Site))]|].
  split; [|split; [split; intro; congruence|split; [intro; contradiction|intros n g Site; now elim (Fixed n g)]]].
  apply unresolved. reflexivity.
Qed.

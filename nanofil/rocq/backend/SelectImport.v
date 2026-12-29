(** The file runner calls an outside function without pushing a return
    address. The callee's proof starts after that push. We give it the
    address of the next instruction in the thunk, where the runner will
    resume if the function returns. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64File Amd64AuditInterface Gimso SelectRep SelectFile
  SelectRuntime SelectHomes SelectContext SelectFramedSafety SelectPrefix SelectPacket SelectImportPacket OpenIR.
From Backend Require Import Amd64ProcedureLoop.
From Backend Require SelectFastSource SelectFree SelectCrossMap.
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
  accessible S64 base u = true /\ line_at a target = None /\ external_at a target = Some (symbol_name b) /\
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
  separated D (kept F) (call_memory inner) (arrays F).

(** Checking the words on a list cannot tell us whether someone left
    a word off it. Each caller adds the bytes above the return address
    except those it lends to the callee. It also adds its saved pointers. *)
Definition registered_at thread inner F D :=
  registration_valid thread inner F D /\
  (forall x, private D x <-> private (registered_frame w) x \/
    (stack (call_machine inner) + 8 <= x < stack (outer F) + 8 /\ ~ lent inner x)) /\
  (forall x cap, roots D x cap <-> roots (registered_frame w) x cap \/ roots (saved F) x cap).

(** The collector can scan the caller's stack while an imported function
    runs. The caller must account for every ordinary slot in the linked
    frames at entry. The callee must do the same when it returns. It
    also protects the words that suspended callers registered outside
    the space they lent it.

    A normal return advances the caller's IR.
    If the runtime stops instead, it must report an allowed exception.
    The absence of a next step alone does not count as a stop. *)
Definition honest_imports md := forall origin site b xs m pc u F thread D,
  offered md origin site b xs m pc u F ->
  let k := address_of a (S pc) in let inner := invoke b xs m u k in
  registered_at thread inner F D ->
  match call_helper rt (symbol_name b) u with
  | Some v => exists o m', delivered_with F (rebind w D) (environment b) inner k v o m' /\ LinkedIR.accepted OutsideStep ge site xs m o m'
  | None => exists why, helper_stop rt (symbol_name b) u = Some why /\
      runtime_exception (RuntimeStop (symbol_name b) why) u
  end.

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

(** Each row names a function that the caller cannot resolve locally.
    Its fast entry lies outside the caller's address map. All calls to
    that name must agree with the callee on the signature and leave
    enough stack for both argument packets and the callee's first check. *)
Definition linked_imports w md {rt code} (a : addresses rt code) ge (table : imports) :=
  (forall n b, table n = Some b ->
    outside_name md n /\ find_fn ge n = None /\ external_target ge n = true /\
    is_free_name n = false /\ fn_name (callee b) = n /\
    find_fn (environment b) n = Some (Semantics.Defined (callee b)) /\ variadic_func (callee b) = false /\
    reporter_reason (symbol_name b) = None /\ symbol_name b <> "filc_optimized_access_check_fail" /\
    exists sig entry, fast_object w n = Some (sig,entry) /\ symbol_name b = impl_symbol sig (name_text n) /\
      line_at a entry = None /\ external_at a entry = Some (symbol_name b)) /\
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

Definition dynamic_links w md {rt code} (a : addresses rt code) ge := needs_dynamic md = true ->
  (forall n g b, find_direct n md = Some (Semantics.Defined g) -> function_lower w n = Some b ->
    lookup n (ge_globals ge) = Some (mkPtr b (Fn n))) /\
  (forall n g sig need ws res b, find_direct n md = Some (Semantics.Defined g) ->
    function_lower w n = Some b -> Abi.public_object g = Some (FastAndGeneric sig need ws res) ->
    exists entry, fast_object w n = Some (sig,entry)) /\
  (forall n g sig entry b pc v m, find_direct n md = Some (Semantics.Defined g) ->
    (exists need ws res, Abi.public_object g = Some (FastAndGeneric sig need ws res)) ->
    fast_object w n = Some (sig,entry) -> function_lower w n = Some b ->
    label_pc code (".L" ++ name_text n ++ "..generic") = Some pc -> represents_memory w v m ->
    word_at v (b+8) = address_of a pc).

Definition links OutsideStep w table rt code (a : addresses rt code) md ge :=
  linked_imports w md a ge table /\ honest_imports OutsideStep w rt a ge table md /\ dynamic_links w md a ge /\
  SelectFree.free_links w a md ge.

Lemma no_imports OutsideStep w rt code (a : addresses rt code) md ge :
  (forall n, ~ outside_name md n) /\ needs_dynamic md = false /\ ~ SelectFree.required md ->
  links OutsideStep w (fun _ => None) rt code a md ge.
Proof.
  intros (Closed & Static & Free). split; [split; [discriminate|intros n f block d args Site; exact (False_rect _ (Closed n Site))]|].
  split; [|split; [intro; congruence|intro; contradiction]].
  apply unresolved. reflexivity.
Qed.

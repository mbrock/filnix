(** A library can publish a zero signature instead of a fast entry.
    The caller then passes the arguments and receives the result in
    its thread buffer. This rule excludes calls whose two nonzero
    signatures disagree. The generic route accepts doubles but excludes
    single precision, extended precision and floating-point results. *)
From Stdlib Require Import List String Bool ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Gimso
  SelectTerms SelectRep SelectRuntime SelectContext SelectFramedSafety SelectIndirectLink SelectImport.
From Backend Require Abi EmitInst LinkedIR SelectFree SelectPacket SelectImportPacket SelectVariadicDepth SelectInv SelectRetained SelectFramed SelectWeak.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition generic_capable d args :=
  match Abi.call_symbol_signature d args, Abi.result_ret d with
  | Some (SigNumber sig), (RVoid | RClass (W | L | P)) =>
    (0 <? sig) && (sig <? size_modulus S64) && Nat.leb (List.length args) 32 &&
    (8 * Z.of_nat (List.length args) <=? EmitInst.inline_bytes) &&
    forallb (fun arg => match arg with Arg (W | L | P | Double) _ => true | _ => false end) args
  | _,_ => false end.

(** Calls with more than sixteen arguments can still fit in the
    thread buffer. The compiler names their thunks with separate
    codes for the result and the arguments. *)
Definition long_capable d args :=
  match Abi.call_symbol_signature d args, Abi.result_ret d with
  | Some (SigNever _ _), (RVoid | RClass (W | L | P)) =>
    Nat.leb 17 (List.length args) && Nat.leb (List.length args) 32 &&
    forallb (fun arg => match arg with Arg (W | L | P) _ => true | _ => false end) args
  | _,_ => false end.

Lemma capable_apart d args : generic_capable d args = true -> long_capable d args = false.
Proof.
  unfold generic_capable,long_capable. destruct (Abi.call_symbol_signature _ _) as [[sig|]|]; easy.
Qed.

(** A [[thunk]] can skip the fast entry for a long call because no
    fast entry uses the all-ones signature. Nanofil gives such a
    function only a generic entry. The pinned Fil-C compiler limits
    fast signatures to sixteen arguments and two result digits, so
    their encoding falls below that word. Runtime forwarders store
    zero. The linker must check hand-written assembly separately. *)
Definition long_generic w := forall n sig dest,
  fast_object w n = Some (sig,dest) -> sig <> Abi.never_signature.

Definition eligible (extended : bool) d args :=
  if extended then generic_capable d args = true \/ long_capable d args = true
  else generic_capable d args = true.

Definition prefix_ok f args := let n := List.length (fn_params f) in
  (n <= List.length args)%nat /\
  map fst (fn_params f) = firstn n (map SelectPacket.arg_class args).

(** The old single-file test requires a fast address for every direct
    import. It also requires a nonvariadic definition and a plan for
    that definition. A library can instead supply just a signature
    word of zero and the address of its generic entry.

    Each call must use the same kind of entry as its table row. For a
    library, the linker describes the fixed parameters and result.
    This check cannot compare that description with the real callee.
    Another file can also define a generic-only function. We assume
    its answer here until the cross-file proof covers that case.

    A direct call needs only the function's name. If the caller also
    copies its address, the IR must give that name the same address
    that the linked [[getter]] returns. *)
Definition imports_on (s : func -> bool) extended w md {rt code} (a : addresses rt code) ge (table : imports) :=
  (forall n b, table n = Some b -> let g := callee b in
    outside_name md n /\ find_fn ge n = None /\ external_target ge n = true /\
    (copies_global md n -> forall base, function_lower w n = Some base -> lookup n (ge_globals ge) = Some (mkPtr base (Fn n))) /\
    is_free_name n = false /\ fn_name g = n /\
    reporter_reason (symbol_name b) = None /\ symbol_name b <> "filc_optimized_access_check_fail" /\
    match fast_object w n with
    | Some (sig,dest) => find_fn (environment b) n = Some (Semantics.Defined g) /\ variadic_func g = false /\
        symbol_name b = impl_symbol sig (name_text n) /\ SelectImport.entry_for a dest (symbol_name b)
    | None => exists base dest, function_lower w n = Some base /\ generic_header w base dest /\
        entry_for a dest (symbol_name b)
    end) /\
  forall n f block d args, outside_name md n -> In (IFunc f) md -> In block (fn_blocks f) ->
    In (Call d (Global n) args) (b_insts block) -> exists b sig,
    let g := callee b in let dst := ge_module (environment b) in
    table n = Some b /\ Abi.call_signature d args = Some sig /\ fn_ret g = Abi.result_ret d /\
    match fast_object w n with
    | Some (tag,_) => sig = tag /\ map fst (fn_params g) = map SelectPacket.arg_class args /\
        In (IFunc g) dst /\ exists spec, function_interface (Abi.module_symbols dst) g = Some spec /\
        symbol spec = symbol_name b /\ 2 * SelectImportPacket.import_pop args +
        SelectImportPacket.import_alloc args + 24 + Amd64AuditWorld.stack_depth (bounds spec) <= stack_slack
    | None => prefix_ok g args /\ (if s f then eligible extended d args else True)
    end.

Definition linked_imports_for extended w md {rt code} (a : addresses rt code) :=
  imports_on (fun _ => true) extended w md a.
Definition linked_imports w md {rt code} (a : addresses rt code) := linked_imports_for false w md a.

Lemma fast_table w md {rt code} (a : addresses rt code) ge table :
  SelectImport.linked_imports w md a ge table -> linked_imports w md a ge table.
Proof.
  intros [Rows Calls]. split.
  - intros n b Row. destruct (Rows n b Row) as
      (Outside & Find & External & Copy & Free & Name & Found & Fixed & Report & Check & tag & dest & Fast & Symbol & Entry).
    rewrite Fast. repeat (split; [assumption|]). exact Entry.
  - intros n f block d args Outside Member Block Site.
    destruct (Calls n f block d args Outside Member Block Site) as (b & sig & dest & Row & Sig & Fast & Ret & Params & Rest).
    exists b,sig. rewrite Fast. exact (conj Row (conj Sig (conj Ret (conj eq_refl (conj Params Rest))))).
Qed.

(** The thunk saves a double as a 64-bit word without changing its bits.
    A variadic callee copies every auxiliary word when it promotes the
    packet, so the thunk must clear the double's auxiliary word too.
    Only the saved packet uses this description. The call signature and
    the choice of registers still use the original argument classes. *)
Definition buffer_args (args : list arg) :=
  map (fun a => match a with Arg Double src => Arg L src | _ => a end) args.

Definition target u := word_at u (get_reg S64 RSI u + function_object_generic_entry).
Section Caller.
Context (w : world) (md : Syntax.module) {rt code} (a : addresses rt code) (ge : genv) (table : imports).
Definition generic_ask origin site b xs m p u F thread D :=
  let n := site_name site in let args := site_args site in let base := get_reg S64 RSI u in
  let k := address_of a (S p) in let child := SelectImport.invoke b xs m u k in
  table n = Some b /\ fast_object w n = None /\
  (exists f block, In (IFunc f) md /\ In block (fn_blocks f) /\
    In (Call (site_result site) (Global n) args) (b_insts block)) /\
  function_lower w n = Some base /\ represents_memory w u m /\
  accessible S64 (base + function_object_generic_entry) u = true /\ line_at a (target u) = None /\
  nth_error code p = Some generic_line /\
  nth_error code (S p) = Some (ins "test" "b" [imm 1;reg "al"]) /\
  limit u <= stack (call_machine child) - 24 + SelectVariadicDepth.promotion_depth args /\
  continuation F = k /\ (S p < List.length code)%nat /\ valid_context w F child /\
  generic_provenance w md origin F child (buffer_args args) /\ entered_generic F w child (buffer_args args) /\
  registered_generic w thread child F D.

(** A library call finishes in one step of the caller's machine. Its
    answer must account for the very same words and memory that the
    caller's IR receives. The thunk tests only the exception bit and
    ignores the high half of a 32-bit result. This contract excludes
    returns with the exception bit set. *)
Definition library_delivery F W c k v site o t := exists K ro arrays,
  k = continuation F /\ SelectFramed.restored c k v /\ SelectInv.callers_linked W (outer F) (call_machine c) v /\
  Z.land (get_reg S8 RAX v) 1 = 0 /\ (exists body, buffer_payload W K t ro c v (site_result site) body o) /\
  retained W (outer F) t v K ro arrays /\ lock_state W (bytes v) (tls (outer F)) = released /\
  (forall x, loan F x -> mapped v x = mapped (outer F) x) /\ word_at v (tls (outer F)) = limit (outer F) /\
  returned_slots W F c v K t /\ SelectRetained.holds (registered_frame W) W c t v K ro arrays /\
  SelectRuntime.preserves W (call_memory c) t.

Definition library_answer E site b xs m p u F D :=
  let k := address_of a (S p) in let child := SelectImport.invoke b xs m u k in let logical := symbol_name b in
  match call_helper rt logical u with
  | Some v => exists o t, library_delivery F (rebind w D) child k v site o t /\
      LinkedIR.accepted E ge site xs m o t
  | None => exists why, helper_stop rt logical u = Some why /\ SelectFile.runtime_exception (RuntimeStop logical why) u
  end.

Definition library_imports E origin :=
  forall site b xs m p u F thread D,
    generic_ask origin site b xs m p u F thread D -> library_answer E site b xs m p u F D.
End Caller.

Lemma fast_library E w md {rt code} (a : addresses rt code) ge table origin :
  SelectImport.linked_imports w md a ge table -> library_imports w md a ge table E origin.
Proof.
  intros [Rows _] site b xs m p u F thread D (Row & No & _).
  destruct (Rows _ _ Row) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & tag & dest & Fast & _). congruence.
Qed.

(** The same file may call one library through a fast entry and
    another through a generic entry. The object chooses the route
    for each name before either promise applies. *)
Definition links_on_for s extended E w table rt code (a : addresses rt code) md ge :=
  imports_on s extended w md a ge table /\
  (honest_imports E w rt a ge table md /\ forall origin, library_imports w md a ge table E origin) /\
  (dynamic_links_on s w md a ge /\ accounts_on E w md a ge s) /\
  SelectFree.free_links w a md ge /\ variadic_links w md a /\ SelectWeak.weak_links w md ge.

Definition links_for := links_on_for (fun _ => true).
Definition links := links_for false.

(** The caller's scope limits generic transfers and the calls that
    outside adapters must answer. Even an unreachable call needs a provider
    with the right result and fixed parameters. A [[getter]] in a
    different function can still take that provider's address. *)
Definition links_on s := links_on_for s false.

Lemma restrict_links s extended E w table rt code (a : addresses rt code) md ge :
  links_for extended E w table rt code a md ge -> links_on_for s extended E w table rt code a md ge.
Proof.
  intros [[Rows Calls] [Imports [[Dynamic Account] Rest]]]. split.
  2: { split; [exact Imports|]. split; [split|exact Rest].
       - eapply restrict_dynamic; [|exact Dynamic]. reflexivity.
       - eapply restrict_accounts; [|exact Account]. reflexivity. }
  split; [exact Rows|].
  intros n f block d args Outside Member Block Site.
  destruct (Calls n f block d args Outside Member Block Site) as (b & sig & Row & Tag & Ret & Route).
  exists b,sig. split; [exact Row|]. split; [exact Tag|]. split; [exact Ret|].
  destruct (fast_object w n); [exact Route|]. split; [exact (proj1 Route)|].
  destruct (s f); [exact (proj2 Route)|exact I].
Qed.

Lemma links_imply_links_on s E w table rt code (a : addresses rt code) md ge :
  links E w table rt code a md ge -> links_on s E w table rt code a md ge.
Proof. apply restrict_links. Qed.

Definition open_links_on s extended E w table rt code (a : addresses rt code) md ge origin :=
  imports_on s extended w md a ge table /\
  (open_imports E w rt a ge table md origin /\ library_imports w md a ge table E origin) /\
  (dynamic_links_on s w md a ge /\ accounts_on E w md a ge s) /\
  SelectFree.free_links w a md ge /\ variadic_links w md a /\ SelectWeak.weak_links w md ge.

Definition open_links_for := open_links_on (fun _ => true).
Definition open_links := open_links_for false.

Lemma fast_links E w table rt code (a : addresses rt code) md ge :
  SelectImport.links E w table rt code a md ge -> SelectWeak.weak_links w md ge -> links E w table rt code a md ge.
Proof.
  intros (Rows & Calls & Dynamic & Free & Var) Weak. split; [now apply fast_table|]. split; [|exact (conj Dynamic (conj Free (conj Var Weak)))].
  split; [exact Calls|intro; now apply fast_library].
Qed.

Lemma open_closed_on s extended E w table rt code (a : addresses rt code) md ge origin :
  links_on_for s extended E w table rt code a md ge -> open_links_on s extended E w table rt code a md ge origin.
Proof.
  intros (Rows & [Calls Lib] & Rest). split; [exact Rows|]. split; [|exact Rest]. split; [|apply Lib].
  intros site b xs m pc u F thread D Offer. cbn zeta. intro Registered.
  specialize (Calls origin site b xs m pc u F thread D Offer Registered).
  destruct (call_helper rt (symbol_name b) u) as [v|]; [|exact Calls].
  destruct Calls as (o & t & (fr & fuel & ir & K & ro & arr & Start & Neg & Run & Post) & Accept).
  exists o,t. split; [|exact Accept]. exists fr,fuel,ir,K,ro,arr.
  split; [exact Start|]. split; [exact Neg|]. split; [|exact Post].
  clear -Run. unfold ir_runs,OpenIR.open_reachable. induction Run; eauto using rt_step, rt_trans, rt_refl, OpenIR.open_core.
Qed.

Definition open_closed := open_closed_on (fun _ => true) false.

(** A closed example needs no link facts for a name that no instruction
    copies. We check just the copies, including those in unused functions. *)
Definition ordinary_copies md := forallb (fun item => match item with
  | IFunc f => forallb (fun b => forallb (fun i => match i with
    | Let _ P Copy [Global n] => negb (Abi.weak_defined (Abi.module_symbols md) n) &&
        match find_alias n md with None => true | _ => false end
    | _ => true end) (b_insts b)) (fn_blocks f)
  | _ => true end) md.

Lemma ordinary_links w md ge : ordinary_copies md = true -> SelectWeak.weak_links w md ge.
Proof.
  unfold ordinary_copies. rewrite forallb_forall. intro Check.
  assert (Good : forall n, copies_global md n -> Abi.weak_defined (Abi.module_symbols md) n = false /\ find_alias n md = None).
  { intros n (f & b & d & F & B & I). specialize (Check _ F). cbn beta iota in Check.
    apply (proj1 (forallb_forall _ _) Check) in B. apply (proj1 (forallb_forall _ _) B) in I.
    cbn beta iota in I. apply andb_true_iff in I as [Weak Alias]. split; [now apply negb_true_iff|].
    destruct (find_alias n md); [discriminate|reflexivity]. }
  split; [intros n Weak Copy|intros n target Alias Copy]; destruct (Good n Copy); congruence.
Qed.

Lemma no_imports E w rt code (a : addresses rt code) md ge :
  (forall n, ~ outside_name md n) /\ needs_dynamic md = false /\ ~ SelectFree.required md /\
  (forall n g, ~ variadic_site md n g) /\ ordinary_copies md = true -> links E w (fun _ => None) rt code a md ge.
Proof.
  intros (No & Static & Free & Var & Ordinary). apply fast_links; [apply SelectImport.no_imports; auto|now apply ordinary_links].
Qed.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Values Memory Runtime ExternalCalls.
From Backend Require Import SelectLocalSpace SelectRuntime OpenIR.
Local Open Scope Z_scope.

Lemma grows_room lo hi n m born u : grows m born u -> 2^47 <= lo ->
  room (lo,hi) m n -> room (lo,hi) u n.
Proof.
  intros Grow High. induction Grow as [m|m al size b bs t q Size Fresh [Base End] More IH]; [auto|].
  intros (P & A & Bound & Limit & Clear). apply IH. repeat split; try assumption.
  intros x Range i r Found Life. cbn [allocated m_regions object_region r_id] in Found.
  destruct (oid_eqb (new_id m b) i) eqn:E.
  - apply oid_eqb_eq in E. subst i. injection Found as <-. right.
    change (b < x /\ b + req_extent q <= x). lia.
  - rewrite lookup_retire in Found. destruct (object_region i _) as [s|] eqn:At; [|discriminate].
    injection Found as <-. unfold retire in *. destruct (victim q b s); [discriminate|exact (Clear x Range i s At Life)].
Qed.

Theorem library_preserves w ge site xs m o t : E_safe ge site xs m o t -> SelectRuntime.preserves w m t.
Proof.
  intros (born & u & sources & writes & releases & ys & Grow & _ & _ & Effect & _) High _ n _ Room.
  destruct (local_space w) as [lo hi].
  destruct (grows_room _ _ _ _ _ _ Grow High Room) as (P & A & Bound & Limit & Clear).
  repeat split; try assumption. intros x Range i r Found Life.
  destruct (proj1 (local_effect_kept _ _ _ _ _ _ Effect) _ _ Found) as (old & At & [->|[_ ->]]);
    [exact (Clear x Range i old At Life)|discriminate].
Qed.

(** A call into another listing pushes a real return address. A return
    follows the word on the machine stack, even when it names the wrong
    file. Only the proof checks whether the caller got its own address
    back. No stack of expected destinations guides the processor.

    Two files can share a hidden weak thunk for a library function.
    Each caller follows its own listing at the addresses of the copy
    the linker kept. If the getter itself lies in the image, its
    return address selects the copy that the linker kept. We check
    that this copy belongs to the caller when it makes the call.
    We also require identical bodies. A weak declaration can add a null test that
    the other caller's thunk lacks. *)

From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require ImageOrigin.
From Backend Require SelectCold SelectGetter SelectHelper SelectRetained Amd64GetterCold Located.
From Backend Require Import SelectFootprint Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEntry SelectCrossProtect
  SelectCrossEdge SelectCrossLinks Amd64AuditRegisters Amd64AuditTransfer
  SelectFunctionGet.
From Backend Require LinkedIR LinkedRows SelectFree SelectLibrary SelectCrossMap SelectPacket SelectImportPacket Plan Abi EmitThunk LocatedAllocation.
From Backend Require PacketRoot SelectNamedTarget SelectVariadicDepth Regs Amd64StaticUsesLines.
From Backend Require Import Amd64AuditInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** Every file must compile and preserve the reads that allocation
    needs. Only the functions in a called entry's scope need proofs
    for their instruction families. *)
Definition built A := validated (program A) /\
  (LocatedAllocation.plain_module (program A) /\ LocatedAllocation.no_dropped_reads (program A)) /\
  compiles_to_amd64 (program A) (code A) /\ environment_of (program A) (rt A) (env A).

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).

(** The machine reports transfers across file boundaries. The log is
    an observation only. A step never reads it or consults an IR frame. *)
Inductive event :=
| into (i : id) (p : nat) (u : machine) (j : id) (q : nat)
| back (j : id) (i : id) (q : nat) (v : machine).

Inductive action :=
| next (i : id) (p : nat) (change : option event)
| done (why : file_exit).

(** An executable and each shared object form separate link units.
    Within one unit a strong alias for the same name wins over
    the caller's hidden weak thunk. The implementation label follows
    the alias's right hand side, even though the alias has no label
    line of its own. The caller checks signature agreement separately
    in the ABI contract [direct_ask]. *)
Variable unit_of : id -> nat.
Variable relocate : id -> string -> option Z.

Definition weak_entry i name p := let A := code (files i) in
  In (Dir (DWeak (LSym name))) A /\ In (Dir (DHidden (LSym name))) A /\ label_pc A name = Some p.

Definition overrides i name j q := let B := code (files j) in
  i <> j /\ unit_of i = unit_of j /\ (exists p, weak_entry i name p) /\
  In (Dir (DGlobl (LSym name))) B /\ exists target,
    In (Dir (DSet (LSym name) (ELit (LSym target)))) B /\ label_pc B target = Some q.

(** A thunk starts at the instruction after its entry label and ends
    with [ret]. We check the surrounding directives too, but they do
    not share addresses with the other file. *)
Definition weak_body i name p body := exists t pre post n,
  let ls := EmitThunk.thunk_lines t in
  name = entry_symbol (Plan.th_sig t) (name_text (Plan.th_name t)) /\
  In (Dir (DHidden (LSym name))) ls /\ In (Dir (DWeak (LSym name))) ls /\
  code (files i) = (pre ++ ls ++ post)%list /\ label_pc ls name = Some n /\
  p = (List.length pre + n)%nat /\ label_pc (code (files i)) name = Some p /\
  skipn n ls = (body ++ [Dir (DSize (LSym name))])%list.

(** One caller may itself define the [[getter]]. Its local lookup must
    agree with the image. Every other caller must leave both the name
    and the address to the provider. *)
Definition getter_side i k r s x :=
  (i = k /\ line_at (addr (files i)) x = Some r /\ label_pc (code (files i)) s = Some r) \/
  (i <> k /\ line_at (addr (files i)) x = None /\ label_pc (code (files i)) s = None).

(** Branches name local labels. The getter and failure routines use
    the linkage table. Both views must resolve each operand to the
    same address and give each helper the same behavior. *)
Definition same_operand i j o :=
  match o with
  | OSym (ELit (LSym s)) => exists p q,
      label_pc (code (files i)) s = Some p /\ label_pc (code (files j)) s = Some q /\
      address_of (addr (files i)) p = address_of (addr (files j)) q
  | OPlt (LSym s) | OGotpcrel (LSym s) => exists x,
      relocate i s = Some x /\ relocate j s = Some x /\
      (locate x = None \/ exists k r n,
        locate x = Some (k,r) /\ i <> j /\ getter_side i k r s x /\ getter_side j k r s x /\
        s = getter_symbol (name_text n) /\ label_pc (code (files k)) s = Some r /\
        (function_ok (program (files k)) n = true \/ exists lk a items fs,
          In (IData n lk a items) (program (files k)) /\
          EmitData.linkage_flags lk = Some (TAtom "export",fs))) /\
      symbol_address (rt (files i)) s = Some x /\ symbol_address (rt (files j)) s = Some x /\
      (forall u, call_helper (rt (files i)) s u = call_helper (rt (files j)) s u) /\
      (forall u, helper_stop (rt (files i)) s u = helper_stop (rt (files j)) s u) /\
      (forall u, helper_resume (rt (files i)) s u = helper_resume (rt (files j)) s u)
  | OReg _ | OImm (ELit (LInt _)) | OMem (LInt _) _ | OInd (OMem (LInt _) _) => True
  | _ => False
  end.

(** We keep the explicit check on calls to the linkage table even
    though [weak_body] already fixes their spelling. It lets the
    proof rule out a bare symbol without unfolding the emitter. *)
Definition folded i p j q := exists name a b body d,
  i <> j /\ unit_of i = unit_of j /\ (forall k r, ~ overrides i name k r) /\
  weak_body i name a body /\ weak_body j name b body /\
  p = (a+d)%nat /\ q = (b+d)%nat /\ (d < List.length body)%nat /\
  (forall k, (k < List.length body)%nat ->
    let x := address_of (addr (files i)) (a+k)%nat in
    x = address_of (addr (files j)) (b+k)%nat /\
    (line_at (addr (files i)) x = Some (a+k)%nat -> locate x = Some (j,(b+k)%nat))) /\
  (forall l s, In l body -> helper_form l = ins0 "call" [plt s] -> l = ins0 "call" [plt s]) /\
  forall op suf args, In (Ins op suf args) body -> Forall (same_operand i j) args.

(** Two callers can use the same function address without sharing a
    line. [EmitObject.linkage_alias] gives the export a name for its
    implementation. A relocation in another file uses that address
    without adding the implementation to that file's listing. The
    lookup law [located] counts only lines in the listing.

    The linker supplies the addresses. The emitter alone cannot rule
    out overlaps between files. We allow two views of a line only
    when the linker folds a weak thunk. Both views must agree on the
    whole body, including branch targets and successors of calls.
    This excludes linkers that also merge ordinary function bodies. *)
Definition placed :=
  (forall x j q, locate x = Some (j,q) -> line_at (addr (files j)) x = Some q) /\
  forall x i p, line_at (addr (files i)) x = Some p ->
    locate x = Some (i,p) \/ exists j q, locate x = Some (j,q) /\ folded i p j q.

Definition lookup i x := match line_at (addr (files i)) x with
  | Some p => Some (i,p)
  | None => locate x
  end.

(** A return across files needs a unique continuation. A strong alias
    also needs a unique implementation address, since the caller may
    have its own view of a library thunk. *)
Definition unique_line i p := let x := address_of (addr (files i)) p in
  locate x = Some (i,p) /\ forall j, i <> j -> line_at (addr (files j)) x = None.

(** The getter first looks for the return address in its own file.
    If that lookup fails, the image must select the caller's copy.
    Other copies in files that did not provide the getter do not matter. *)
Definition getter_return_pc i p j := let x := address_of (addr (files i)) (S p) in
  locate x = Some (i,S p) /\ line_at (addr (files j)) x = None.

(** The compiler emits a weak [[thunk]] for atexit. The linker can
    send the call straight to a library function instead. We check
    that its address lies outside every file we model.

    When a program passes a function pointer to atexit, the library
    answer describes the return or stop of that call. It says nothing
    about an argument that the library keeps.

    The image theorem covers the getter call and the call that passes
    the pointer. It makes no claim about the registered function's own
    run, whether the library starts it after main returns or inside exit.

    The library function is never [_setjmp], whose call pushes a word that
    the machine shows to the runtime. The compiler calls [_setjmp] directly
    and emits no thunk for it.

    The library may not jump into the image either. This machine has no
    step for a call that resumes at a line of any file, including the
    file that made the call, so a safe run never contains one. *)
Definition bound_outside i name x := exists p key,
  weak_entry i name p /\ (forall j q, ~ overrides i name j q) /\
  relocate i name = Some x /\ x <> address_of (addr (files i)) p /\
  locate x = None /\ (forall k, line_at (addr (files k)) x = None) /\
  external_at (addr (files i)) x = Some key /\ key <> "_setjmp".

(** The theorem cannot read the executable. The proof for each program
    must check where each direct call goes and which file supplies the
    target. If several callers use the same weak thunk, they must agree
    on the address of the copy that the linker kept. *)
Definition image_linked :=
  (forall i name,
    (exists j q, overrides i name j q /\ unique_line j q /\
       relocate i name = Some (address_of (addr (files j)) q) /\
       forall k r, overrides i name k r -> k = j /\ r = q) \/
    ((forall j q, ~ overrides i name j q) /\ relocate i name = symbol_address (rt (files i)) name) \/
    exists x, bound_outside i name x) /\
  (forall i j name p q, unit_of i = unit_of j -> weak_entry i name p -> weak_entry j name q ->
    (forall k r, ~ overrides i name k r) -> (forall k r, ~ overrides j name k r) ->
    (forall x, ~ bound_outside i name x) -> (forall x, ~ bound_outside j name x) ->
    address_of (addr (files i)) p = address_of (addr (files j)) q) /\
  forall i j name x q, unit_of i = unit_of j -> bound_outside i name x ->
    weak_entry j name q -> bound_outside j name x.

(** The library implements [free]. Neither its getter nor the entry
    that the function object supplies can run in a compiled file.
    The call must still enter the thunk before reaching the library. *)
Definition free_at i := let A := files i in SelectFree.required (program A) ->
  (exists x, symbol_address (rt A) (getter_symbol "free") = Some x /\ locate x = None) /\
  (exists y, symbol_address (rt A) SelectFree.implementation = Some y /\ locate y = None) /\
  (forall j q, ~ overrides i (entry_symbol (Plan.SigNumber 1065) "free") j q) /\
  forall x, ~ bound_outside i (entry_symbol (Plan.SigNumber 1065) "free") x.
Definition external_free := forall i, free_at i.
Definition external_free_on (s : id -> bool) := forall i, s i = true -> free_at i.

(** A direct call follows the relocation even when its own file has
    a label with that name. An indirect call reads the address from
    memory instead. Neither decision consults the IR.

    A call to a label on the last line would land outside the file.
    The compiler always ends the listing with a GNU stack directive,
    so every label has a line after it. The compilation clause of
    [built] guarantees this layout through [EmitModule.end_piece].
    The address laws [linked] and [covers] keep the label's address
    in the local file before relocation. A caller keeps its own view
    when the linker folds two copies of a library thunk. *)
Definition destination i l u :=
  match file_decode (code (files i)) l with
  | Some (Extra (Indirect a)) =>
      let x := effective_address a u in
      if accessible S64 x u then lookup i (word_at u x) else None
  | _ => match helper_form l with
         | Ins "call" None [OPlt (LSym name)] =>
             match relocate i name with Some x => lookup i x | None => None end
         | _ => None
         end
  end.

Definition foreign i l u :=
  match destination i l u with
  | Some (j,q) => if Fin.eq_dec i j then None else Some (j,q)
  | _ => None
  end.

(** The caller binds the getter by symbol, not through [external_at].
    The function object itself points at a different entry. *)
Definition getter_route i j q n := let name := getter_symbol (name_text n) in
  i <> j /\ label_pc (code (files j)) name = Some q /\
  exists x, symbol_address (rt (files i)) name = Some x /\ locate x = Some (j,q).

(** A direct call can bypass its local label. A missing image destination
    alone does not identify a helper. The caller's address map must also
    name the service at the relocated address. *)
Definition outside_call i l := match helper_form l with
  | Ins "call" None [OPlt (LSym name)] =>
      match label_pc (code (files i)) name, relocate i name with
      | Some p, Some x => if Z.eqb x (address_of (addr (files i)) p) then None else
          match lookup i x with Some _ => None | None => external_at (addr (files i)) x end
      | _,_ => None end
  | _ => None end.

Definition routed_line i l := match outside_call i l with
  | Some key => ins0 "call" [plt key]
  | None => l end.

Definition step i p h l u : option (action * machine) :=
  let A := files i in
  match foreign i l u with
  | Some (j,q) =>
      match enter_local (addr A) p q u with
      | Some (Go _,v) => Some (next j q (Some (into i p u j q)),v)
      | _ => None
      end
  | None =>
      match file_step (addr A) h p (routed_line i l) u with
      | Some (Go q,v) => Some (next i q None,v)
      | Some (Halt (Procedure (Returned x)),v) =>
          match locate x with
          | Some (j,q) => Some (next j q (Some (back i j q v)),v)
          | None => Some (done (Procedure (Returned x)),v)
          end
      | Some (Halt (Escaped x),v) =>
          match locate x with
          | Some _ => None
          | None => Some (done (Escaped x),v)
          end
      | Some (Halt why,v) => Some (done why,v)
      | None => None
      end
  end.

(** A step within a file adds no event. A call or return that crosses
    files records the source and destination the processor used. *)
Lemma event_of i p h l u j q change v : step i p h l u = Some (next j q change,v) ->
  (j = i /\ change = None) \/ change = Some (into i p u j q) \/ change = Some (back i j q v).
Proof.
  unfold step. destruct (foreign i l u) as [[k r]|].
  - destruct (enter_local _ _ _ _) as [[[|] t]|]; try discriminate. intro Eq. inversion Eq; subst. right. now left.
  - destruct (file_step _ _ _ _ _) as [[[z|[[y| |]| | | | |]] t]|]; try discriminate.
    + intro Eq. inversion Eq; subst. left. now split.
    + destruct (locate y) as [[k r]|]; try discriminate. intro Eq. inversion Eq; subst. right. now right.
    + destruct (locate address); discriminate.
Qed.

(** We can follow a call into the next file even if it never returns.
    At each instruction the processor may choose new values for any
    flags that the instruction leaves undefined. The machine checks
    only the label at [begin_at]. The safety theorems also require
    a ready entry. As [ImageExtended.entry_agreement] shows, that
    excludes a fixed function starting at its generic label. *)
Inductive reaches (start : id) (first : function_call) : list event -> id -> nat -> machine -> Prop :=
| begin_at p : label_pc (code (files start)) (call_label first) = Some p ->
    reaches start first [] start p (call_machine first)
| skip log i p u name : reaches start first log i p u ->
    nth_error (code (files i)) p = Some (Label (LSym name)) -> reaches start first log i (S p) u
| execute log i p u op suf args h j q change v : reaches start first log i p u ->
    nth_error (code (files i)) p = Some (Ins op suf args) ->
    step i p h (Ins op suf args) u = Some (next j q change,v) ->
    reaches start first (match change with Some e => e :: log | None => log end) j q v.

(** The helper sees the same entry label and machine state even when
    the adapter reads all its arguments from a buffer. We can replay
    the same instructions with that smaller stack loan. *)
Lemma reach_lender i c log j p u : reaches i c log j p u -> reaches i (ImageOrigin.lender c) log j p u.
Proof.
  unfold ImageOrigin.lender. destruct (PacketRoot.adapter c); [|easy].
  intro R; induction R; try (econstructor; eassumption).
  exact (begin_at i (PacketTransfer.physical c) p H).
Qed.

Definition progress i p u := forall op suf args,
  nth_error (code (files i)) p = Some (Ins op suf args) ->
  forall h, exists a v, step i p h (Ins op suf args) u = Some (a,v).

(** The runtime supplies the same site contract as before, now on
    actual image prefixes inside this invocation. The depth counts
    transfers only. It does not check return addresses or results. *)
Inductive depth : list event -> nat -> Prop :=
| empty_depth : depth [] O
| deeper log n i p u j q : depth log n -> depth (into i p u j q :: log) (S n)
| shallower log n j i q v : depth log (S n) -> depth (back j i q v :: log) n.

(** A function [[getter]] has no cold path. [function_position] places
    exactly three instructions at its entry: [lea], [mov] and [ret].
    None can call a helper or enter another getter, so the caller
    needs its runtime contract only after control returns. *)
Definition in_scope (i : id) log j := j = i /\ depth log O.

Definition image_sites w i c := forall log j p l name u m, let A := files j in
  honest w (rt A) -> compiles_to_amd64 (program A) (code A) -> returns_outside (addr A) c ->
  reaches i c log j p u -> in_scope i log j -> nth_error (code A) p = Some l ->
  ((local_call (code A) l = None /\ helper_form l = ins0 "call" [plt name] /\ foreign j l u = None) \/
   (exists a, file_decode (code A) l = Some (Extra (Indirect a)) /\
      let x := effective_address a u in accessible S64 x u = true /\
      locate (word_at u x) = None /\ external_at (addr A) (word_at u x) = Some name)) ->
  represents_memory w u m -> (site (call_machine c) name u \/ data_getter_site w c name u) ->
  coherent u (lock_state w (bytes u) (tls (call_machine c))) ->
  valid_call w name u /\ borrows w c name u /\ borrows w (ImageOrigin.lender c) name u.

Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.

(** The caller copies the address and makes no direct call to n. An
    indirect call through the copy has no proof row, so a file that
    makes one is not covered. *)
Definition copied_import i n b := let A := files i in
  value_only_import (program A) n /\ Term.lookup n (ge_globals (env A)) = Some (mkPtr b (Fn n)).

(** The provider returns the function object's payload address in
    both registers. The caller keeps the function [[capability]] even
    when it only passes that pointer to a library such as atexit.
    The image theorem covers the getter call and the call that passes
    the pointer. It makes no claim about the registered function's own
    run, whether the library starts it after main returns or inside exit. *)
Definition function_binding w i j n b := let A := files i in let B := files j in
  (outside_name (program A) n \/ copied_import i n b) /\
  function_ok (program B) n = true /\ imported w n = true /\
  function_lower w n = Some b /\ symbol_address (rt B) (function_object_symbol (name_text n)) = Some (b-16).

(** Only a definition can identify the provider's pair. A spare row
    may protect the same words under a different name. *)
Definition defines_data i n tag flag := exists lk a items fs,
  In (IData n lk a items) (program (files i)) /\
  EmitData.linkage_flags lk = Some (TAtom tag,fs) /\ flag = EmitData.has_readonly fs.
Definition data_binding w i j n g := let A := files i in let B := files j in
  let b := payload_base g in value_only_import (program A) n /\ exists flag,
    defines_data j n "export" flag /\ imported_data w n = Some (g,flag) /\
    symbol_address (rt B) (".LpizlonatedGP_" ++ name_text n) = Some (address g) /\
    symbol_address (rt B) (data_object_symbol (name_text n)) = Some (b-16) /\
    Term.lookup n (ge_globals (env A)) = Some (mkPtr b (Amd64Checks.object_cap (global_id b) flag)).
Definition getter_binding w i j n := (exists b, function_binding w i j n b) \/
  (exists g, data_binding w i j n g).
Definition provider_row w provider i j n := forall g flag,
  data_binding w i j n g -> imported_data w n = Some (g,flag) ->
  data_cache provider n = Some (g,flag) /\ existsb (name_eqb n) (imported_data_names provider) = false.

(** This premise excludes data imports between compiled files. It also
    excludes taking another file's function address without calling it.
    A library can still supply either address, even if an unrelated
    file has a private label with the same name. [value_at] also
    allows a compiled file to supply a data or function getter. *)
Definition data_at i := forall n, value_only_import (program (files i)) n ->
  forall x, symbol_address (rt (files i)) (getter_symbol (name_text n)) = Some x -> locate x = None.
Definition external_data := forall i, data_at i.
Definition external_data_on (s : id -> bool) := forall i, s i = true -> data_at i.

Definition value_at i := forall n, value_only_import (program (files i)) n ->
  forall x, symbol_address (rt (files i)) (getter_symbol (name_text n)) = Some x ->
    locate x = None \/ exists j q, locate x = Some (j,q) /\ getter_route i j q n /\
      getter_binding (ImageViews.at_file V i) i j n.
Definition value_links_on (s : id -> bool) := forall i, s i = true -> value_at i.
Definition value_links := forall i, value_at i.

Lemma external_value i : data_at i -> value_at i.
Proof. intros External n Value x Symbol. left. exact (External n Value x Symbol). Qed.

Lemma external_owner i j q n w provider : data_at i -> getter_route i j q n -> provider_row w provider i j n.
Proof.
  intros External (_ & _ & x & Symbol & Hit) g flag [Value _] _.
  rewrite (External n Value x Symbol) in Hit. discriminate.
Qed.

(** A name without a local label cannot lead back into the caller's
    file. A library address misses the image, and [getter_route]
    requires the getter to belong to a different file. *)
Definition services_under w i := forall l name, let A := files i in
  In l (code A) -> local_call (code A) l = None -> helper_form l = ins0 "call" [plt name] ->
  (forall x, symbol_address (rt A) name = Some x -> locate x = None) \/
  (exists j q n, name = getter_symbol (name_text n) /\ getter_route i j q n /\ getter_binding w i j n).
Definition services_at i := services_under (ImageViews.at_file V i) i.
Definition direct_services := forall i, services_at i.
Definition direct_services_on (s : id -> bool) := forall i, s i = true -> services_at i.

Definition entry w i c := let A := files i in honest w (rt A) /\
  (ready w (program A) c \/ PacketRoot.Generic.ready w (program A) c) /\
  returns_outside (addr A) c /\ image_sites w i c.

(** A public direct call clears RSI. The thunk would have loaded the
    function object there and called through its first word. Neither
    [ready] nor [cross_file_entry] requires that object in RSI. The
    public integer arguments start in RDX, RCX, R8 and R9. The world
    still describes function objects independently of these registers.

    The caller must still tell the collector where to find its
    pointers. It supplies the same arguments and stack map as at
    [fast_line], but pushes the address after its own call.

    If the caller passed a buffer for the result, the zero argument
    would move from RSI to RDX. [SelectFamilies.no_buffer_on] rules
    out that convention for the callee in its covered scope. *)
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
  valid_context w F c /\ entered F w c /\ SelectCrossMap.provenance w (program A) origin F c /\
  registered_at w thread c F D.

Definition direct_route A B site b q := L (env A) (site_name site) = Some (env B,callee b) /\
  environment b = env B /\ label_pc (code B) (symbol_name b) = Some q.

(** The adapter receives a word and a lower for each argument. A
    double can travel in the variable tail as a word, but the fixed
    parameters must match the buffer classes. The leaf example needs
    neither data definitions nor imported data in the callee. *)
Definition defines_packet B site := exists g,
  In (IFunc g) (program B) /\ fn_name g = site_name site /\
  variadic_func g = true /\ local_objects g = [] /\ SelectNamedTarget.separate g = true /\
  function_ok (program B) (site_name site) = true /\
  PacketRoot.prefix_ok g (SelectLibrary.buffer_args (site_args site)) /\
  let sy := Abi.module_symbols (program B) in
  exists pl rc, Abi.lower_function sy g = Some pl /\ Amd64StaticUsesLines.allocated_context sy g pl = Some rc /\
    SelectVariadicDepth.promotion_depth (SelectLibrary.buffer_args (site_args site)) +
      PacketRoot.drop g + 16 + Z.max 0 (SelectRep.depth rc) <= stack_slack.

Definition generic_route A B site b q := let n := site_name site in
  L (env A) n = Some (env B,callee b) /\ environment b = env B /\
  find_fn (env B) n = Some (Semantics.Defined (callee b)) /\
  symbol_name b = impl_symbol 0 (name_text n) /\ label_pc (code B) (symbol_name b) = Some q.

Definition adapter_link W B g := let name := impl_symbol 0 (name_text (fn_name g)) in
  exists body, linked_word (rt B) (name ++ ".body") 0 = Some body /\
    body_read (rt B) (code B) body 8 Read /\ forall v m, represents_memory W v m ->
      accessible S64 body v = true /\ forall pl pc,
      Abi.lower_function (Abi.module_symbols (program B)) g = Some pl ->
      label_pc (code B) (impl_symbol (Plan.pl_sig pl) (name_text (fn_name g))) = Some pc ->
      word_at v body = address_of (addr B) pc.

Definition generic_static W B origin child :=
  let md := program B in let s := call_machine origin in
  static_link W md s (limit s) /\
  (forall n lk a items, In (IData n lk a items) md -> existsb (name_eqb n) (imported_data_names W) = false) /\
  (forall n, value_only_import md n -> exists g flag obj, imported_data W n = Some (g,flag) /\
    object_region (global_id (payload_base g)) (m_regions (call_memory child)) = Some obj /\ r_kind obj = GlobalData /\ r_life obj = Live) /\
  adapter_link W B (call_function child) /\
  local_requirements W md child /\
  (forall n g sig, local_fast md n g sig -> exists entry, fast_object W n = Some (sig,entry)) /\
  (forall n, outside_name md n -> imported W n = true /\ exists b, function_lower W n = Some b).

(** The caller needs enough stack space for the function the linker
    picked. A built file cannot define the same name twice, so this
    is the function that [defines_packet] found. The return address
    must also tell us which file to resume. *)
Definition packet_links (view : id -> world) i w origin :=
  let A := files i in forall site b xs m p u F thread D' j r,
    let B := files j in let W := rebind (view j) D' in
    let c := invoke b xs m u (address_of (addr A) (S p)) in
    SelectLibrary.generic_ask w (program A) (addr A) (table A) origin site b xs m p u F thread D' ->
    getter_route i j r (site_name site) -> defines_packet B site ->
    exists q, locate (SelectLibrary.target u) = Some (j,q) /\
      generic_route A B site b q /\ unique_line i (S p) /\
      generic_static W B origin c /\ honest W (rt B) /\ image_sites W j c.

(** A discarded copy may have no callers. We check its return address
    only if execution reaches the call and enters another file. *)
Definition getter_returns i c := forall log p u j q n l,
  reaches i c log i p u -> depth log O -> nth_error (code (files i)) p = Some l ->
  helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] ->
  foreign i l u = Some (j,q) -> getter_route i j q n ->
  line_at (addr (files i)) (address_of (addr (files i)) (S p)) = Some (S p) -> getter_return_pc i p j.

Lemma separate_returns (local : forall i x p, line_at (addr (files i)) x = Some p -> locate x = Some (i,p))
    i c : getter_returns i c.
Proof.
  intros log p u j q n l _ _ _ _ _ [Ne _] Here. apply local in Here.
  split; [exact Here|]. destruct (line_at _ _) as [r|] eqn:Hit; [|reflexivity].
  apply local in Hit. congruence.
Qed.

(** The linker identifies the file and the line after the entry label.
    The caller sees an external symbol there. The processor sees code.
    The runtime still supplies the registered memory and stack laws.
    A library can answer an indirect call only if no file defines it.
    For a generic call we also check that the [[getter]] lies outside
    the image, since an alias can lead back to a compiled function.

    A shared thunk leaves two possible owners for the continuation.
    Neither caller can then establish [unique_line]. *)
Definition links_with (view : id -> world) (getters : world -> id -> footprint -> function_call -> Prop) i := forall D origin,
  let A := files i in let w := rebind (view i) D in entry w i origin ->
  (SelectLibrary.linked_imports w (program A) (addr A) (env A) (table A) /\
   packet_links view i w origin /\
   forall site b xs m p u F thread D',
     SelectLibrary.generic_ask w (program A) (addr A) (table A) origin site b xs m p u F thread D' ->
     (forall x, symbol_address (rt A) (getter_symbol (name_text (site_name site))) = Some x -> locate x = None) ->
     (forall j, ~ defines (files j) site) ->
     locate (SelectLibrary.target u) = None /\ L (env A) (site_name site) = None /\
     SelectLibrary.library_answer w (addr A) (env A) (LinkedIR.E_link L) site b xs m p u F D') /\
  SelectFree.free_links w (addr A) (program A) (env A) /\
  PacketRoot.stack_space w origin /\ PacketRoot.overflow_backed w origin /\
  (forall site b xs m p u F thread D' name j q,
    let B := files j in let c := invoke b xs m u (address_of (addr A) (S p)) in
    direct_ask w A origin site b xs m p u F thread D' name -> overrides i name j q ->
    (direct_route A B site b q /\
      find_fn (env B) (site_name site) = Some (Semantics.Defined (callee b))) /\
    cross_file_entry (rebind (view j) D) (program B) origin c /\
    honest (rebind (view j) D') (rt B) /\ image_sites (rebind (view j) D') j c) /\
  (forall site b xs m p u F thread D' name x,
    direct_ask w A origin site b xs m p u F thread D' name -> bound_outside i name x ->
    (forall j, ~ defines (files j) site) /\ L (env A) (site_name site) = None /\
    (exists sig, fast_object w (site_name site) = Some (sig,x)) /\
    SelectCrossEdge.answer (LinkedIR.E_link L) w A site b xs m p u F D') /\
  (getters w i D origin /\ getter_returns i origin) /\
  (forall site b xs m p u F thread D', PacketRoot.adapter origin = true ->
    ImageOrigin.generic_ask w (program A) (addr A) (table A) origin site b xs m p u F thread D' ->
    (forall x, symbol_address (rt A) (getter_symbol (name_text (site_name site))) = Some x -> locate x = None) ->
    (forall j, ~ defines (files j) site) ->
    locate (SelectLibrary.target u) = None /\ L (env A) (site_name site) = None /\
    SelectLibrary.library_answer w (addr A) (env A) (LinkedIR.E_link L) site b xs m p u F D') /\
  (forall site b xs m p u F thread D', PacketRoot.adapter origin = true ->
    ImageOrigin.ask w A origin site b xs m p u F thread D' -> (forall j, ~ defines (files j) site) ->
    locate (word_at u (get_reg S64 RSI u)) = None /\ L (env A) (site_name site) = None /\
    SelectCrossEdge.answer (LinkedIR.E_link L) w A site b xs m p u F D') /\
  forall site b xs m p u F thread D',
    let c := invoke b xs m u (address_of (addr A) (S p)) in
    let x := word_at u (get_reg S64 RSI u) in
    ask w A origin site b xs m p u F thread D' ->
    (exists j q, let B := files j in i <> j /\ locate x = Some (j,q) /\
      label_pc (code B) (symbol_name b) = Some q /\ defines B site /\
      routes L A B site b u /\ cross_file_entry (rebind (view j) D) (program B) origin c /\
      honest (rebind (view j) D') (rt B) /\ image_sites (rebind (view j) D') j c /\ unique_line i (S p) /\
      (exists r, getter_route i j r (site_name site))) \/
    ((forall j, ~ defines (files j) site) /\ locate x = None /\ L (env A) (site_name site) = None /\
      SelectCrossEdge.answer (LinkedIR.E_link L) w A site b xs m p u F D').

(** When the caller passes arguments in a buffer, it can keep private
    data just above the return address. The file that defines the
    global must show that both runtime calls in its [[getter]] leave
    those bytes alone. The caller's [image_sites] covers only calls
    in the caller's own file. *)
Definition provider_sites W i c j q p u := let B := files j in
  forall log r name v m, depth log O ->
    reaches i c (into i p u j q :: log) j r v ->
    nth_error (code B) r = Some (ins0 "call" [plt name]) ->
    In name [Amd64GetterCold.begin_name;Amd64GetterCold.end_name] ->
    represents_memory W v m -> site (call_machine c) name v ->
    coherent v (lock_state W (bytes v) (tls (call_machine c))) ->
    foreign j (ins0 "call" [plt name]) v = None /\ valid_call W name v /\ borrows W c name v /\
    borrows W (ImageOrigin.lender c) name v.

Definition no_relocations j n flag := exists lk a items fs,
  In (IData n lk a items) (program (files j)) /\
  EmitData.linkage_flags lk = Some (TAtom "export",fs) /\ flag = EmitData.has_readonly fs /\
  snd (EmitData.payload_items items 0 []) = [].

Definition cold_sites w W i c j q n := forall p u g flag,
  nth_error (code (files i)) p = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
  foreign i (ins0 "call" [plt (getter_symbol (name_text n))]) u = Some (j,q) ->
  data_binding w i j n g -> imported_data w n = Some (g,flag) ->
  no_relocations j n flag -> SelectHelper.miss u g -> provider_sites W i c j q p u.

Definition links_under (view : id -> world) := links_with view (fun w i D c =>
  forall j q n, getter_route i j q n -> getter_binding w i j n ->
    honest (rebind (view j) D) (rt (files j)) /\ provider_row w (view j) i j n /\
    cold_sites w (rebind (view j) D) i c j q n).
Definition links_at i := links_under (ImageViews.at_file V) i.
Definition image_links := forall i, links_at i.
Definition image_links_on (s : id -> bool) := forall i, s i = true -> links_at i.

(** If all value imports resolve outside the image, only the original
    function clause can apply. No ownership fact about a private row
    in an unentered file is needed. *)
Definition function_links := links_with (ImageViews.at_file V) (fun w i D _ =>
  forall j q n, getter_route i j q n ->
    (outside_name (program (files i)) n /\ function_ok (program (files j)) n = true /\ imported w n = true /\
      exists b, function_lower w n = Some b /\
        symbol_address (rt (files j)) (function_object_symbol (name_text n)) = Some (b-16)) ->
    honest (ImageViews.active_world V j D) (rt (files j))).

Lemma external_links i : data_at i -> function_links i -> links_at i.
Proof.
  intros External Old D c A w Entry.
  destruct (Old D c Entry) as (Library & Free & Space & Overflow & Direct & Bound & [Get Returns] & Thunk).
  split; [exact Library|]. split; [exact Free|]. split; [exact Space|]. split; [exact Overflow|].
  split; [exact Direct|]. split; [exact Bound|]. split; [|exact Thunk]. split; [|exact Returns]. intros j q n Route Binding.
  split.
  2: { split; [exact (external_owner i j q n w _ External Route)|].
       intros p u g flag _ _ [Value _]. destruct Route as (_ & _ & x & Sym & Hit).
       rewrite (External n Value x Sym) in Hit. discriminate. }
  destruct Binding as [(b & [Outside|[Value _]] & Ok & Import & Row & Symbol)|(g & Value & _)].
  { apply (Get j q n Route). split; [exact Outside|]. split; [exact Ok|]. split; [exact Import|]. now exists b. }
  all: destruct Route as (_ & _ & x & Sym & Hit); rewrite (External n Value x Sym) in Hit; discriminate.
Qed.

(** Each pending call records what its caller must recover. We check
    the exact machine state produced by the return instruction. The
    argument words and memory come from the original call, so a later
    return cannot choose a more convenient starting state. *)
Record suspended := Suspend {
  owner : id; resume : nat; saved : footprint; parent : function_call;
  accepts : machine -> Prop
}.

(** The caller reserves space for its return address, the saved RBX,
    the helper's return address and a spare word. *)
Definition room c u := let s := call_machine c in
  32 <= stack u <= stack s /\ stack u mod 16 = 0 /\ limit u = limit s /\ limit s <= stack u /\
  (stack s + 8 <= tls s \/ tls s + 24 <= stack u - 32) /\
  forall off, In off [8;16;24;32] -> accessible S64 (stack u - off) u = true.

Definition cold_result w i c l K ro u g flag t :=
  SelectCold.intact w (ImageOrigin.lender c) u t /\ frame_unchanged (registered_frame w) u t /\
  word_at t (top u + 8) = SelectHelper.passed u /\ lock_state w (bytes t) (tls (call_machine c)) = released /\
  SelectRuntime.published t g /\ reg64_at t RAX = payload_base g /\ reg64_at t RDX = payload_base g /\
  exists K' ro' arrays', SelectGetter.growth (Located.lc_mem l) K K' ro ro' /\
    SelectRetained.retained_on w (program (files i)) c l t K' ro' arrays' /\ K' (global_id (payload_base g)) /\
    ro' (global_id (payload_base g)) = flag.

(** The getter returns a function address or a published data address
    without changing the caller's memory outside the scratch area.
    On a cache miss, the caller supplies its roots and the provider
    must show that the object needs no relocations. A packet adapter
    remains the caller while its private body runs. *)
Inductive getter_request (w : world) (c : function_call) (i j : id) (n : name) (x : line) (u : machine)
    : (machine -> Prop) -> Prop :=
| getter_pair_request b : (function_binding w i j n b \/
    exists g, data_binding w i j n g /\ SelectRuntime.published u g /\ b = payload_base g) ->
    getter_request w c i j n x u (fun t => mapped t = mapped u /\
      (forall x, ~ (limit u - stack_slack <= x < stack u) -> bytes t x = bytes u x) /\
      kept_regs u t caller_saved /\ reg64_at t RAX = b /\ reg64_at t RDX = b)
(** If exactly one cache word is zero, the start helper fails an
    assertion in filc_runtime.c at lines 6742–6744 or 6761. The
    contract permits the helper to stop in that case. *)
| getter_cold_request l K ro arrays g flag :
    x = ins0 "call" [plt (getter_symbol (name_text n))] ->
    ImageOrigin.source w (program (files i)) c ->
    data_binding w i j n g -> imported_data w n = Some (g,flag) ->
    no_relocations j n flag -> SelectHelper.miss u g -> room c u ->
    SelectRetained.retained_on w (program (files i)) c l u K ro arrays ->
    SelectCold.entry_roots w c l K u ->
    getter_request w c i j n x u (cold_result w i c l K ro u g flag).

(** At a real crossing the service table identifies the provider even
    if the same symbol has several IR spellings. The caller's import
    and the provider's link map then give the old function request. *)
Lemma function_request_at i j q n D c u b l :
  let w := ImageViews.active_world V i D in
  services_at i -> links_at i -> entry w i c ->
  In l (code (files i)) -> local_call (code (files i)) l = None ->
  helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] -> getter_route i j q n ->
  outside_name (program (files i)) n -> function_ok (program (files j)) n = true ->
  function_lower w n = Some b ->
  getter_request w c i j n l u (fun t => mapped t = mapped u /\
    (forall x, ~ (limit u - stack_slack <= x < stack u) -> bytes t x = bytes u x) /\
    kept_regs u t caller_saved /\ reg64_at t RAX = b /\ reg64_at t RDX = b).
Proof.
  intros w Services Links Entry Member Local Form (_ & _ & x & Symbol & Hit) Outside Ok Row.
  apply getter_pair_request. left. split; [now left|]. split; [exact Ok|].
  split.
  { destruct (proj1 (proj2 Entry)) as [Fixed|Generic].
    - exact (proj1 (initial_import _ _ _ Fixed n Outside)).
    - exact (proj1 (PacketRoot.Generic.initial_import _ _ _ Generic n Outside)). }
  split; [exact Row|].
  destruct (Services _ _ Member Local Form) as [Miss|(k & r & z & Eq & Route & Bind)].
  { rewrite (Miss x Symbol) in Hit. discriminate. }
  destruct (Links D c Entry) as (_ & _ & _ & _ & _ & _ & [Providers _] & _).
  pose proof (proj1 (Providers k r z Route Bind)) as Honest.
  destruct Route as (_ & _ & y & Sym & There). rewrite <- Eq,Symbol in Sym. injection Sym as <-.
  rewrite Hit in There. injection There as <- <-. exact (proj1 (linked_functions _ _ Honest n b Row)).
Qed.

Variable start : id.
Variable first : function_call.

Definition receives_roots extra A B w D' F c k site xs m v := exists o t,
  delivered_open_with (LinkedIR.E_link_roots extra L) F (rebind w D') (env B) c k v o t /\
  LinkedIR.accepted (LinkedIR.E_link_roots extra L) (env A) site xs m o t.
Definition receives := receives_roots [].

Definition generic_receives_roots extra A B w D' F c k site xs m v :=
  let E := LinkedIR.E_link_roots extra L in let W := rebind w D' in
  exists o t, PacketRoot.packet_delivery E (fun K => returned_slots W F c v K t)
    F W (env B) c k v o t /\ LinkedIR.accepted E (env A) site xs m o t.
Definition generic_receives := generic_receives_roots [].

(** When a getter runs in another file, the caller still owns the stack
    space. We track which file supplies the instructions and which file
    owns the IR call separately. Returning restores both to the caller. *)
Inductive explains : list event -> list suspended -> id -> id -> footprint -> function_call -> Prop :=
| initial : explains [] [] start start (registered_frame (ImageViews.at_file V start)) first
| direct log rest i D origin p u j q site b xs m F thread D' name :
    let A := files i in let B := files j in let w := ImageViews.active_world V i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    explains log rest i i D origin -> overrides i name j q ->
    direct_ask w A origin site b xs m p u F thread D' name -> direct_route A B site b q ->
    explains (into i p u j q :: log)
      (Suspend i (S p) D origin (receives A B w D' F c k site xs m) :: rest) j j D' c
| push log rest i D origin p u j q site b xs m F thread D' :
    let A := files i in let B := files j in let w := ImageViews.active_world V i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    let receive := receives A B w D' F c k site xs m in
    explains log rest i i D origin -> ask w A origin site b xs m p u F thread D' ->
    routes L A B site b u -> label_pc (code B) (symbol_name b) = Some q ->
    explains (into i p u j q :: log) (Suspend i (S p) D origin receive :: rest) j j D' c
| generic_push log rest i D origin p u j q site b xs m F thread D' r :
    let A := files i in let B := files j in let w := ImageViews.active_world V i D in
    let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
    explains log rest i i D origin ->
    SelectLibrary.generic_ask w (program A) (addr A) (table A) origin site b xs m p u F thread D' ->
    getter_route i j r (site_name site) -> defines_packet B site -> generic_route A B site b q ->
    explains (into i p u j q :: log)
      (Suspend i (S p) D origin (generic_receives A B w D' F c k site xs m) :: rest) j j D' c
| get log rest i D origin p u j q n receive l :
    explains log rest i i D origin -> getter_route i j q n ->
    nth_error (code (files i)) p = Some l -> helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] ->
    getter_request (ImageViews.active_world V i D) origin i j n l u receive ->
    explains (into i p u j q :: log) (Suspend i (S p) D origin receive :: rest) j i D origin
| pop log rest frame j caller D c v :
    explains log (frame :: rest) j caller D c -> accepts frame v ->
    explains (back j (owner frame) (resume frame) v :: log) rest (owner frame) (owner frame) (saved frame) (parent frame).

(** To check just part of a program, we need to know that calls cannot
    escape to an unchecked file. We include the targets of overrides
    and getters. A return goes back to a file we already included. *)
Definition closed_scope (s : id -> bool) := s start = true /\ forall i, s i = true ->
  (forall name j q, overrides i name j q -> s j = true) /\
  (forall j q n, getter_route i j q n -> s j = true).

(** The proof must explain every raw execution, including the calls
    still in progress. The outer return address must miss the whole
    image. Otherwise a return to the host could enter an unrelated file.

    Several IR calls can explain the same machine state. A return must
    satisfy every pending caller's contract for that history. It cannot
    choose a different account of the arguments after seeing the result.
    For each account, one reachable IR state must justify all accesses
    at the current instruction.

    A function getter computes an address with [lea] and copies a
    register with [mov]. A warm data getter reads the two words that
    the provider reserved in its assembly. In either file [ret] reads
    the eight bytes that the caller pushed on its own stack. *)
Definition safe_execution : Prop :=
  forall log i p u, reaches start first log i p u -> let A := files i in
    recognised (code A) p /\ progress i p u /\
    (exists rest caller D c, explains log rest i caller D c) /\
    forall rest caller D c, explains log rest i caller D c ->
      (forall op suf args h x v, nth_error (code A) p = Some (Ins op suf args) ->
        step i p h (Ins op suf args) u = Some (done (Procedure (Returned x)),v) ->
        rest = [] /\ x = SelectReturn.caller_pc (call_machine first)) /\
      (forall op suf args h j q v, nth_error (code A) p = Some (Ins op suf args) ->
        step i p h (Ins op suf args) u = Some (next j q (Some (back i j q v)),v) ->
        exists frame tail, rest = frame :: tail /\ j = owner frame /\ q = resume frame /\ accepts frame v) /\
      exists ir, ir_reaches (LinkedIR.E_link L) (env (files caller)) c ir /\
      forall access, amd64_attempts (addr A) p u access ->
        owns PacketRoot.image_owned (rt A) (code A) c ir u access \/ capability_permits ir access.

Definition image_safety_on s : Prop := closed_scope s ->
  (forall i, s i = true -> built (files i)) -> (forall i, s i = true -> needs_dynamic (program (files i)) = false) ->
  LinkedRows.environments L -> placed -> image_linked -> external_free_on s -> value_links_on s ->
  direct_services_on s -> image_links_on s -> entry (ImageViews.at_file V start) start first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  safe_execution.

Definition image_safety : Prop :=
  (forall i, built (files i)) -> (forall i, needs_dynamic (program (files i)) = false) ->
  LinkedRows.environments L -> placed -> image_linked -> external_free -> value_links -> direct_services -> image_links ->
  entry (ImageViews.at_file V start) start first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  safe_execution.

(** Suppose a file calls only function getters in other files. If it
    never lists those functions as imported data, the linker checks
    the same callers as before. We still need to check the calls
    against the new service table to apply [ImageSafety.safe_on]. *)
Definition function_services i := forall l name, let A := files i in let w := ImageViews.at_file V i in
  In l (code A) -> local_call (code A) l = None -> helper_form l = ins0 "call" [plt name] ->
  (forall x, symbol_address (rt A) name = Some x -> locate x = None) \/
  (exists j q n, name = getter_symbol (name_text n) /\ getter_route i j q n /\
    outside_name (program A) n /\ function_ok (program (files j)) n = true /\ imported w n = true /\
    exists b, function_lower w n = Some b /\
      symbol_address (rt (files j)) (function_object_symbol (name_text n)) = Some (b-16)).

Lemma function_services_at i : function_services i -> services_at i.
Proof.
  intros Old l name A Member Local Form.
  destruct (Old _ _ Member Local Form) as [External|(j & q & n & Eq & Route & Outside & Ok & Import & b & Row)].
  - now left.
  - right. exists j,q,n. split; [exact Eq|]. split; [exact Route|]. left. exists b.
    split; [now left|]. split; [exact Ok|]. now split.
Qed.

Corollary external_safety_on s : image_safety_on s -> closed_scope s ->
  (forall i, s i = true -> built (files i)) -> (forall i, s i = true -> needs_dynamic (program (files i)) = false) ->
  LinkedRows.environments L -> placed -> image_linked -> external_free_on s -> external_data_on s ->
  (forall i, s i = true -> function_services i) -> (forall i, s i = true -> function_links i) ->
  entry (ImageViews.at_file V start) start first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None -> safe_execution.
Proof.
  intros Safe Closed Good Static Envs Place Linked Free Data Services Links.
  exact (Safe Closed Good Static Envs Place Linked Free (fun i H => external_value i (Data i H))
    (fun i H => function_services_at i (Services i H)) (fun i H => external_links i (Data i H) (Links i H))).
Qed.
End Image.

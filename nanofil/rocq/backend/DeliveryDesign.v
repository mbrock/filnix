(** A library function sees the argument packet and the return address.
    Its contract need not know which instruction sent the packet. The
    caller's binding determines which stack words the helper may borrow.
    No top theorem uses this route yet. *)
From Stdlib Require Import String List ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Gimso SelectRep SelectRuntime SelectContext SelectFramedSafety SelectImport SelectImportPacket
  SelectCrossEdge FunctionImage ImageViews LibraryMixed LibraryOffer OpenIR.
From Backend Require SelectFile SelectPacket SelectCrossMap SelectIndirectExit SelectOutsideForm
  LinkedIR BufferedOrigin SelectLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The entry accepts either the direct convention or a checked function
    object. The caller proves how the machine chose this particular key. *)
From Backend Require PrivateHeap.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition tag_ok r site := match Abi.call_signature (site_result site) (site_args site) with
  | Some tag => Z.eqb tag (signature r) | None => false end.
Definition entry w {rt code} (a : addresses rt code) ge (lib : manifest) md origin how
    site b xs m k u F :=
  let n := site_name site in let g := callee b in let inner := invoke b xs m u k in
  let child := call_machine inner in let args := site_args site in let base := get_reg S64 RSI u in
  (exists r, lib n = Some r /\ tag_ok r site = true /\ symbol_name b = key n r /\
    params r = map fst (fn_params g) /\ result r = fn_ret g /\
    fast_object w n = Some (signature r,destination r) /\
    external_at a (destination r) = Some (key n r) /\ entry_for a (destination r) (key n r) /\
    (base = 0 \/ (function_lower w n = Some base /\
      symbol_address rt (function_object_symbol (name_text n)) = Some (base-16) /\
      Amd64Step.accessible S64 base u = true /\ word_at u base = destination r))) /\
  find_fn ge n = None /\ external_target ge n = true /\ is_free_name n = false /\
  fn_name g = n /\ variadic_func g = false /\ fn_ret g = Abi.result_ret (site_result site) /\
  map fst (fn_params g) = map SelectPacket.arg_class args /\
  continuation F = k /\ limit child <= stack child + 2 * import_pop args + import_alloc args + 40 /\
  wire F = args_of g /\ valid_context w F inner /\ entered F w inner /\
  BufferedOrigin.fast w md origin how F inner.

Definition receive w ge site xs m F D inner k v := exists o t,
  LibraryOffer.delivery F (rebind w D) inner k v o t /\ (E_roots extra) ge site xs m o t.
Definition answer rt w ge site xs m F D inner k u service :=
  match call_helper rt service u with
  | Some v => receive w ge site xs m F D inner k v
  | None => exists why, helper_stop rt service u = Some why /\
      SelectFile.runtime_exception (RuntimeStop service why) u
  end.
Definition per_entry w {rt code} (a : addresses rt code) ge lib md origin how :=
  forall site b xs m k u F thread D, entry w a ge lib md origin how site b xs m k u F ->
  let inner := invoke b xs m u k in registered_at w thread inner F D ->
  answer rt w ge site xs m F D inner k u (symbol_name b).

(** Both kinds of caller need the same register and memory restoration.
    A library result supplies an external effect rather than an IR body. *)
Theorem receipt w ge site xs m F D b k u v o t :
  let inner := invoke b xs m u k in
  LibraryOffer.delivery F (rebind w D) inner k v o t -> (E_roots extra) ge site xs m o t ->
  SelectIndirectExit.returned_at F (rebind w D) inner k v site o t true.
Proof.
  intros inner (K & ro & arrays & _ & Rest) Safe.
  exists K,ro,arrays.
  destruct Rest as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  repeat (split; [assumption|]).
  exact (SelectLibrary.library_preserves (rebind w D) ge site _ m o t (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Safe)).
Qed.

Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable i : id.
Let A := files i.
Variable w : world.
Variable L : LinkedIR.links.
Variable origin : function_call.
Variable how : BufferedOrigin.binding.
Definition admitted p u site b xs m F thread D lib r :=
  let n := site_name site in let name := SelectOutsideForm.target n (signature r) in
  let k := address_of (addr A) (S p) in let inner := invoke b xs m u k in
  lib n = Some r /\ table A n = None /\ L (env A) n = None /\
  bound_outside files locate units relocate i name (destination r) /\
  nth_error (code A) p = Some (ins0 "call" [sym name]) /\ (S p < List.length (code A))%nat /\
  get_reg S64 RSI u = 0 /\ entry w (addr A) (env A) lib (program A) origin how site b xs m k u F /\
  registered_at w thread inner F D.

(** The cursor consumes this result without pushing a compiled frame. *)
Definition local_answer p l u (accept : machine -> Prop) := exists service,
  foreign files locate relocate i l u = None /\ outside_call files locate relocate i l = Some service /\
  forall h, let run := file_step (addr A) h p (routed_line files locate relocate i l) u in
    (exists v, run = Some (Go (S p),v) /\ accept v) \/
    (exists why, run = Some (Halt (RuntimeStop service why),u) /\
      SelectFile.runtime_exception (RuntimeStop service why) u).
End Image.
End PrivateRoots.

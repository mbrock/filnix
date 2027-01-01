(** The function object chooses the machine entry. A matching tag does
    not settle the IR types: the ABI gives W and L the same digit.

    The full inventory requires the library contract at every pointer
    site. We cannot yet discharge it for real libc when a second call to
    [__errno_location] or [__ctype_b_loc] returns the same pointer into
    library storage. We have not verified [strerror] or [getenv]. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectContext SelectGenericSend SelectIndirectLink
  SelectImport SelectFramedSafety OpenIR SelectCrossEdge FunctionImage ImageViews.
From Backend Require Catalog PointerCatalog Provider SelectLibrary ImageEnvironment SelectFreeIndirect SelectFile
  BufferedOrigin SelectVariadicDepth LinkedIR.
Import ListNotations.
Local Open Scope Z_scope.

Module I := ImageEnvironment.
(** The image determines the tag before the supplier chooses an adapter. *)
Definition object_tag w n := match fast_object w n with Some (sig,_) => sig | None => 0 end.

(** Only free has a registered deallocation adapter. We refuse zgc_free
    even if a future catalog supplies a declaration for it. *)
Definition lookup w n :=
  if name_eqb n zgc_free_name then None else
  let named := map (fun '(s,(k,ks,var,v)) => (s,(RClass k,ks,var,v))) Catalog.declarations in
  match find (fun r => name_eqb n (TAtom (fst r))) (named ++ PointerCatalog.extra)%list with
  | Some (_,(r,ks,var,_)) =>
      if var && negb (object_tag w n =? 0) then None else
      Some (mkFunc n (TAtom "export") r (map (fun k => (k,TAtom "p")) ks) [])
  | None => None end.
(** The first cut supports the adapter entry only. *)
Inductive arm := Adapter.

(** The library registers this [[fast-generic-convention|adapter]] for free. *)
Definition free_adapter := "pizlonated2ET1065"%string.

(** The comparison in the caller determines the entry. Equal tags
    must never fall back to the adapter. *)
Definition route (tag sig : Z) : option arm :=
  if tag =? sig then None else Some Adapter.

(** We reject an absent declaration and an outside fast hit before
    asking the loader for evidence about the adapter. *)
Definition misses w T d args :=
  match Abi.call_signature d args with
  | None => false
  | Some tag => forallb (fun r => match ImageEnvironment.provider r with
    | Some _ => true
    | None => match lookup w (ImageEnvironment.key r) with
      | None => false
      | Some _ => match route tag (object_tag w (ImageEnvironment.key r)) with Some _ => true | None => false end
      end end) (ImageEnvironment.functions T)
  end.

Section Library.
Variable base_effect : OpenIR.effect.

(** An indirect free releases the converted pointer. The caller observes
    the result that [free_return] constructs after a successful release. *)
Definition effect : OpenIR.effect := fun ge s xs m o t =>
  if is_free_name (site_name s) then
    exists p words, indirect_call_conv (free_signature (site_name s)) (site_result s) (site_args s) xs =
      Some (Converted [WPtr p] words) /\ ge_free ge (WPtr p) m = Some (ok,t)
  else base_effect ge s xs m o t.

(** The free handler must exhibit this core step. A normal external
    return cannot justify it because [checked_indirect_site] excludes free. *)
Lemma free_step : forall ge cfg s q base xs o t e w K ro c v body,
  let fr := c_frame cfg in let n := site_name s in
  fr_doomed fr = None ->
  fr_at fr = Exec (site_label s) (RawCall (site_result s) (Tmp q) (site_args s) :: site_rest s) (site_jump s) ->
  value_x ge (fr_env fr) F (Tmp q) = Some (WPtr (mkPtr base (Fn n))) ->
  function_check_res ge (mkPtr base (Fn n)) = Some ok -> find_fn ge n = None ->
  is_free_name n = true -> external_target ge n = true ->
  map_option (arg_x ge (fr_env fr)) (site_args s) = Some xs ->
  ge_free ge = free_res -> fn_ret (call_function c) = RVoid ->
  (match site_result s with CVoid | CResult _ (P | W | L | Double) => True | _ => False end) ->
  buffer_cell w K t ro c v (site_result s) body o ->
  effect ge s xs (c_mem cfg) o t -> returned_env (site_result s) o (fr_env fr) = Some e ->
  step_rel ge cfg (resume_external cfg s e t).
Proof.
  intros ge cfg s q base xs o t e w K ro c v body fr n Live At Value Check Absent Free Outside Args
    Linked Void Shape (x & lw & cap & _ & _ & Cell & Result) Effect Return.
  unfold effect in Effect. fold n in Effect. rewrite Free in Effect.
  destruct Effect as (p & words & Convert & Release). rewrite Linked in Release.
  rewrite Void in Cell. destruct body; try contradiction. destruct Cell as (-> & _ & ->).
  pose proof (SelectFreeIndirect.continued ge fr (c_mem cfg) q n base (site_result s) (site_args s) xs
    Value Args Check Absent Free Outside p words Convert ltac:(now rewrite Linked) t o e Release) as Next.
  specialize (Next ltac:(destruct (site_result s) as [|d k|]; [|destruct k|]; try contradiction; exact Result) Return).
  apply step_next. unfold Semantics.step. cbv zeta. fold fr. rewrite At, Live.
  rewrite Next. cbn [doomed_result]. now rewrite Live.
Qed.

(** The adapter loads the pointer and its lower from the first cell
    before entering free. Its incoming RDX still holds the packet size. *)
Definition free_stop n d args xs m u stop := n = free_name /\
  let lo := word_at u (tls u + thread_cc_inline_aux_buffer) in
  exists p words, indirect_call_conv (free_signature free_name) d args xs = Some (Converted [WPtr p] words) /\
    cell_at u u 0 (ptr_addr p) lo /\
    (stop = Exhausted \/ exists why, free_res (WPtr p) m = Some (RTrap why,m) /\
      (stop = FailedCheck lo (Some why) \/
       (stop = FailedFreeGlobal lo /\ SelectFile.free_global m u lo (ptr_addr p) why))).

Section Image.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world) (abort : string -> machine -> Provider.refusal -> Prop).
Let A := files i.
Let a := addr A.
Let ge := env A.
Let md := program A.
Context (n : name) (base : Z) (g : func) (generic : Z) (key : string).

(** A successful helper supplies the ordinary library reply. For a
    refusal the decoder uses the fixed prefix of the declaration. *)
Definition packet d args :=
  let b := Binding key g ge in
  forall origin how s xs m p u F thread D,
  let k := address_of a (S p) in let c := invoke b xs m u k in
  site_name s = n -> site_result s = d -> site_args s = args ->
  get_reg S64 RSI u = base -> represents_memory w u m -> SelectLibrary.target u = generic ->
  nth_error (code A) p = Some generic_line ->
  nth_error (code A) (S p) = Some (ins "test" "b" [imm 1;reg "al"]) ->
  limit u <= stack (call_machine c) - 24 + SelectVariadicDepth.promotion_depth args ->
  continuation F = k -> valid_context w F c ->
  BufferedOrigin.generic w md origin how F c (buffer_args args) ->
  entered_generic F w c (buffer_args args) -> registered_generic w thread c F D ->
  let need := 8 * Z.of_nat (List.length (fn_params g)) in
  match call_helper (rt A) key u with
  | Some _ => SelectLibrary.library_answer w a ge effect s b xs m p u F D
  | None => exists why, helper_stop (rt A) key u = Some why /\
      (Provider.stopped abort key u need why \/ free_stop n d args xs m u why)
  end.

(** The selected entry determines the service the caller may use. *)
Inductive service d args : arm -> Prop :=
| via_adapter : packet d args -> service d args Adapter.

(** Both kinds of object carry an adapter at offset eight. The fast
    adapter also calls the implementation through the first word. *)
Definition row (selected : arm) sig d args :=
  function_lower w n = Some base /\ fn_name g = n /\ find_fn ge n = None /\ external_target ge n = true /\
  symbol_address (rt A) (function_object_symbol (name_text n)) = Some (base-16) /\
  base+24 <= size_modulus S64 /\
  (if is_free_name n then n = free_name /\ g = free_signature n /\ key = free_adapter else True) /\
  FunctionImage.lookup files locate i generic = None /\ outside_entry a generic key /\
  (match d with CTuple _ => False | _ => True end) /\
  service d args selected /\
  match fast_object w n with
  | None => sig = 0 /\ generic_header w base generic /\
      (forall u m, represents_memory w u m -> Amd64Step.accessible S64 base u = true /\ word_at u base = 0)
  | Some (actual,entry) => sig = actual /\ sig <> 0 /\ sig <> Abi.never_signature /\
      variadic_func g = false /\
      Abi.signature (fn_ret g) (map fst (fn_params g)) = Some sig /\
      (forall u m, represents_memory w u m ->
        Amd64Step.accessible S64 base u = true /\ word_at u base = entry /\
        Amd64Step.accessible S64 (base+8) u = true /\ word_at u (base+8) = generic /\
        Amd64Step.accessible S64 (base+16) u = true /\ word_at u (base+16) = sig)
  end.
End Image.
End Library.

(** A successful adapter call to an ordinary outside function resumes
    the IR caller. The absence of a compiled link lets us use the
    library effect at depth zero. *)
Section Ordinary.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world) (abort : string -> machine -> Provider.refusal -> Prop).
Let A := files i.
Let a := addr A.
Let ge := env A.
Context (n : name) (base : Z) (g : func) (generic : Z) (key : string).
Theorem raw (L : LinkedIR.links) sig origin how cfg s xs p u F thread D v :
  row E_safe files locate i w abort n base g generic key Adapter sig (site_result s) (site_args s) ->
  L ge n = None -> site_name s = n -> checked_indirect_site ge cfg s ->
  map_option (arg_x ge (fr_env (c_frame cfg))) (site_args s) = Some xs ->
  get_reg S64 RSI u = base -> represents_memory w u (c_mem cfg) ->
  let k := address_of a (S p) in let c := invoke (Binding key g ge) xs (c_mem cfg) u k in
  nth_error (code A) p = Some generic_line ->
  nth_error (code A) (S p) = Some (ins "test" "b" [imm 1;reg "al"]) ->
  limit u <= stack (call_machine c) - 24 + SelectVariadicDepth.promotion_depth (site_args s) ->
  continuation F = k -> valid_context w F c ->
  BufferedOrigin.generic w (program A) origin how F c (buffer_args (site_args s)) ->
  entered_generic F w c (buffer_args (site_args s)) -> registered_generic w thread c F D ->
  call_helper (rt A) key u = Some v ->
  exists o t, SelectLibrary.library_delivery F (rebind w D) c k v s o t /\
    LinkedIR.accepted (LinkedIR.E_link L) ge s xs (c_mem cfg) o t /\
    forall e, returned_env (site_result s) o (fr_env (c_frame cfg)) = Some e ->
      open_step (LinkedIR.E_link L) ge cfg (resume_external cfg s e t).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Service & Header)
    Link Site Open Args Base Mem k c Line Test Space Cont Valid Source Enter Registered Call.
  assert (Dest : SelectLibrary.target u = generic).
  { unfold SelectLibrary.target. rewrite Base. destruct (fast_object w n) as [[actual entry]|].
    - destruct Header as (_ & _ & _ & _ & _ & Words). exact (proj1 (proj2 (proj2 (proj2 (Words u _ Mem))))).
    - destruct Header as (_ & (_ & Words) & _). exact (proj2 (proj2 (proj2 (Words u _ Mem)))). }
  destruct Service as [Packet].
  specialize (Packet origin how s xs (c_mem cfg) p u F thread D Site eq_refl eq_refl Base Mem Dest
    Line Test Space Cont Valid Source Enter Registered).
  unfold A in Call. cbn zeta in Packet. rewrite Call in Packet. unfold SelectLibrary.library_answer in Packet.
  cbn [symbol_name] in Packet. rewrite Call in Packet.
  destruct Packet as (o & t & Delivery & Effect & Boundary).
  assert (Ordinary : is_free_name (site_name s) = false).
  { destruct Open as (_ & q & b & _ & _ & _ & _ & _ & Ordinary). exact Ordinary. }
  unfold effect in Effect. rewrite Ordinary in Effect.
  assert (E : LinkedIR.E_link L ge s xs (c_mem cfg) o t).
  { exists O. cbn [LinkedIR.E_n LinkedIR.E_n_roots]. split; [now rewrite Site|exact Effect]. }
  exists o,t. split; [exact Delivery|]. split; [exact (conj E Boundary)|].
  intros e Return. eapply open_return; [now right|exact Args|exact E|exact Return].
Qed.
End Ordinary.

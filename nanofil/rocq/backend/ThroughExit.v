(** The caller must recover precisely the space the callee releases.
    If a new stack object were still live but absent from the cleanup
    list, it would survive the return and violate the linked call's
    lifetime guarantee. *)
From Stdlib Require Import List.
From Nanofil Require Import Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Procedure SelectTerms SelectRep SelectRuntime SelectRetained SelectContext
  SelectFramedSafety SelectImport SelectCrossProtect SelectFileExit.
From Backend Require LinkedIR LinkedExact LinkedRows SelectLocalFrame SelectCrossRestore History Ledger ExitHistory.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Lemma refund w m last child t : Ledger.account w m last -> invalidate_locals child last = Some t ->
  LinkedIR.rows m t -> History.carry w m last child.
Proof.
  intros (locals & [P Bank] & Rows & New) Pop [_ Born].
  split; [exact P|]. intros c ls Prior S High Stable lo k Start K R.
  destruct (Bank c ls Prior S High Stable lo k Start K R) as (A & B & C & D & Clear).
  repeat split; try assumption. intros x X b r At Life. destruct (Clear x X b r At Life) as [Hit|Away]; [|now right].
  left. rewrite map_app,in_app_iff in Hit |- *. destruct Hit as [Temp|Old]; [left|now right].
  assert (Dec : forall x y : option oid, {x=y}+{x<>y}).
  { decide equality. destruct (oid_eqb a o) eqn:Eq; [left; now apply oid_eqb_eq|right; now apply oid_eqb_neq]. }
  destruct (in_dec Dec (Some b) (map snd child)) as [Yes|No]; [exact Yes|].
  destruct (Rows _ Temp _ At Life) as [_ [e [_ ->]]].
  rewrite <- (proj1 (SelectLocalFrame.return_other _ _ _ _ No Pop)) in At.
  destruct (Born _ _ (proj1 (New _ Temp)) At); discriminate.
Qed.

Section Return.
Variable L : LinkedIR.links.
Local Abbreviation E := (LinkedIR.E_link_roots extra L).
Variable w : world.

(** The callee supplies one memory after cleanup. The machine delivers
    it to the caller, the linked IR accepts it, and the caller recovers
    its reservation in that same memory. *)
Theorem through md origin inner F thread D src dst site j v o last child m :
  LinkedRows.environments L -> L src (site_name site) = Some (dst,call_function inner) ->
  fn_name (call_function inner) = site_name site -> find_fn dst (site_name site) = Some (Semantics.Defined (call_function inner)) ->
  fn_ret (call_function inner) = Abi.result_ret (site_result site) ->
  map fst (fn_params (call_function inner)) = map SelectPacket.arg_class (site_args site) ->
  (exists tag, Abi.call_signature (site_result site) (site_args site) = Some tag) ->
  ready w md origin -> stack_space w origin -> SelectCrossProtect.slots_at origin v ->
  outer F = call_machine origin -> loan F = lent origin -> valid_context w F inner -> entered F w inner ->
  surviving (call_machine origin) (call_machine inner) -> registered_at w thread inner F D ->
  ExitHistory.trace w E m (call_memory inner) -> Ledger.account w (call_memory inner) last ->
  cleanup_result E (rebind w D) dst child inner (Returned j) v o last ->
  exists t, delivered_open_with E F (rebind w D) dst inner j v o t /\
    LinkedIR.accepted E src site (call_arguments inner) (call_memory inner) o t /\
    History.paid w (call_memory inner) t /\ ExitHistory.trace w E m t.
Proof.
  intros Envs Link Name Found Sig Params [tag Code] Ready Space Overflow Base Loan Context Enter Survive Reg Before Account [_ Done].
  destruct (Done j eq_refl) as (t & Given & Fit & Typed & Pop).
  pose proof (SelectCrossRestore.restore E w md origin inner F thread D dst j v o t Ready Space (fun _ => Overflow)
    Base Loan Context Enter Survive Reg Given) as Delivery.
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bytes & Objects & Empty & Args & _).
  destruct Given as (fr & fuel & ir & K & ro & arr & Frame & Neg & Path & Stack & Final & _ & Clean & _).
  assert (Effect : E src site (call_arguments inner) (call_memory inner) o t).
  { refine (LinkedIR.compiled_return_roots extra _ _ _ _ _ _ _ _ _ Link Name Found _).
    apply (proj2 (LinkedExact.exact_abi _ _ _ site _ _ _ _ tag Sig Params Code Args)).
    exists fr,fuel,ir,o. split; [exact Frame|]. split; [exact Neg|]. split; [exact Path|].
    split; [exact Stack|]. split; [exact Final|]. split; [exact Clean|].
    destruct (Typed _ Sig) as [ys Packet]. destruct (site_result site),o; try contradiction; reflexivity. }
  pose proof (LinkedRows.E_link_boundary_roots extra _ _ _ _ _ _ _ Envs Effect Bytes Empty Fit (Typed _ Sig)) as Bound.
  assert (Accepted : LinkedIR.accepted E src site (call_arguments inner) (call_memory inner) o t)
    by exact (conj Effect (fun _ => Bound)).
  pose proof (refund _ _ _ _ _ Account Pop (LinkedIR.lifetimes _ _ _ _ Bound)) as Carry.
  pose proof (History.finish _ _ _ _ _ Carry Pop) as Paid.
  exists t. exact (conj Delivery (conj Accepted (conj Paid (ExitHistory.returned w E _ _ _ _ _ _ _ Before Accepted Paid)))).
Qed.
End Return.
End PrivateRoots.

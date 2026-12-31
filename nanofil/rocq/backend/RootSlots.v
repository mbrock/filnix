(** A spilled operand belongs to the private [[frame]]. The adapter
    lends a larger stack region, so the same frame pointer and slot
    bounds justify each access under the public call. *)
From Stdlib Require Import List String ZArith Relations Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine
  Amd64Step Amd64Memory Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AllocatedHome Amd64StaticUsesLines Amd64ProcedureLoop Amd64File Located
  LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectMoves SelectFlight SelectDriver
  Amd64AuditCompiler Amd64Compiled SelectLayout SelectInv SelectLet SelectWindows Fuse LocatedTyped LocatedNeed Amd64Survives.
From Backend Require Import SelectRouting SelectLetRoute.
From Backend Require RegsProof LocatedCuts LocatedLive Amd64EmitFusion.
From Nanofil Require Validate.
From Backend Require Import SelectCompare SelectTerms.
From Backend Require RootCut RootReturn PacketTransfer Ledger OpenLocated.
From Backend Require Import RootAdvance RootLet.
From Backend Require RootPaths AdapterCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Sites.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).

Lemma run_let_homes_by {result : FileCall.exit_contract} (route : routing a) accept :
  (forall x, let_family accept x = true -> stays_on route (emitted x)) ->
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall x ord eb off idx d k o args,
    action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
    accept (context x) d k o args = true -> scalar_class k /\ resumes outputs md x = []) ->
  (forall (contract : FileCall.exit_contract) c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u,
    let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
    prepared_insts locs = [] -> accept rc d k o args = true -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
    In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
    (has_location rc d = true -> integer_destination pm rc c entry m u d) ->
    (forall classes n t, op_arg_classes o k = Some classes -> In (Tmp n,t) (combine args classes) ->
      scalar_class t -> has_location rc n = true -> integer_input ge pm rc c entry m st u n t) ->
    let i := Let d k o args in let lines := reinst_lines rc b (EPlain idx (PInst (FPlain i))) in
    lines <> [] /\ private_impl contract md c entry a ge lo lines
      (cursor f st locals cs b (i::locs ++ rest) j m fuel) u (after_let f locals cs b rest j m fuel)) ->
  handles (OutsideStep:=OutsideStep) w md outputs a ge result route (let_family accept).
Proof.
  intros Stay V Plain Keep Built Form Local.
  assert (Sites : let_sites_by w md outputs a ge route accept typed_use).
  { apply (home_sites_by w md outputs a ge route _ _ V Plain Keep Built). intros x ord eb off idx d k o args Act Ok.
    destruct (Form _ _ _ _ _ _ _ _ _ Act Ok) as [Kind Empty]. split; [exact Kind|]. split; [|exact Empty].
    intros f Valid n t. exact (typed_arg _ _ _ _ _ _ _ _ Kind Valid). }
  intros Origins x c inner sites l pc u rep test Ok Site Cut Inv Reach Account Leaf. specialize (Stay x Ok). unfold let_family in Ok.
  destruct (action x) as [| |ord eb off ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  pose proof Inv as [Ready _ _ Program Path _ _ Anchor _ Phase _ _ _].
  pose proof (ImageOrigin.initial _ _ _ Ready) as G. unfold ImageOrigin.source in G. rewrite test in G.
  assert (Here : phase w md outputs a inner l pc u \/ resume_suffix md outputs pc)
    by (destruct Phase as [[_ P]|[R _]]; auto).
  destruct (Sites x inner l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut Here (RootReturn.typed w md ge c l Program G Path)) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & Rep & Plan & Context & Member & Unique & Home & Input & Pos & Interior & Exit).
  unfold emitted in Stay,Pos,Interior,Exit. rewrite Act in Stay,Pos,Interior,Exit.
  destruct (RootPaths.frame _ _ _ _ _ _ _ _ test Anchor (bounds_at _ _ _ _ _ _ _ _ Rep)) as (_ & Bound & _).
  assert (Access : forall off z need, slot_access (context x) inner entry m u off z need ->
      slot_access (context x) (PacketTransfer.physical c) entry m u off z need).
  { intros p z need [[_ Slot] _]. apply slot_accessible; [exact Bound|exact Slot|].
    destruct (here _ _ _ _ _ _ _ _ Rep) as (pl & rc & _ & _ & Body).
    exact (proj1 (body_frame _ _ _ _ _ Body)). }
  destruct (Local (fun _ => result c) (PacketTransfer.physical c) entry _ _ idx _ st locals cs (eb_label eb) locs rest j m fuel _ _ _ _ u Skip Ok Plan Context Member Unique
    ltac:(intro Loc; specialize (Home Loc); unfold integer_destination in *; destruct (nm_find d _); [exact Home|];
      destruct Home as (p & P & H & A); exists p; exact (conj P (conj H (Access _ _ _ A))))
    ltac:(intros classes n t K Pair Kind Loc; specialize (Input n t (ex_intro _ classes (conj K (conj Pair Kind))) Loc);
      unfold integer_input in *; destruct (nm_find n _); [exact Input|];
      destruct Input as (p & P & H & A & Value); exists p; exact (conj P (conj H (conj (Access _ _ _ A) Value)))))
    as (Nonempty & Impl).
  exact (position_run OutsideStep w md outputs a ge route c inner test sites result rep Leaf x entry _ pc u _ _ Stay Origins Site Inv Reach Account Pos Nonempty Rep ltac:(discriminate) Impl Interior Exit).
Qed.
Lemma row (route : routing a) fam c :
  handles (OutsideStep:=OutsideStep) w md outputs a ge (ProviderDelivery.result OutsideStep w ge) route fam ->
  SelectRuntime.origin_links w rt -> PacketRoot.adapter c = true ->
  AdapterCases.handles OutsideStep w md outputs a ge route c [] (fun x _ => fam x = true).
Proof.
  intros Run Links Test x l pc u inner Site Cut _ Ok Current Path Account.
  refine (Run Links x c inner _ l pc u _ Test Ok Site Cut Current Path Account _).
  intros next j v At After Reach Bank. split; [reflexivity|]. split; [exact At|]. left. now exists inner.
Qed.
End Sites.
Print Assumptions run_let_homes_by.

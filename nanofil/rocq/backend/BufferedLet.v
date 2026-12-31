(** A scalar instruction reads the private [[frame]] but advances the
    public IR path. We recover its operands before following the lines
    that write the result and move to the next cut. *)
From Backend Require BufferedFrame BufferedCut BufferedAdvance FixedPublic FixedSender.
From Backend Require BufferedOrigin.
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
From Backend Require Import RootAdvance.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require Import RootLet.
From Backend Require SelectTyped.
Lemma typed w md ge c l how : program_ok md ge -> FixedSender.ready w md c how -> SelectLiveness.reached md ge c l -> located_operands (layout_of md) l.
Proof.
  intros (V & Plain & Reads & Env) Ready (fuel & init & first & Neg & Start & Reach).
  pose proof (FixedPublic.inputs _ _ _ _ V Ready) as I.
  refine (SelectTyped.open_operands md ge _ _ _ _ _ _ V Plain Reads (proj1 Env) (proj1 I) Start _ l Reach).
  intros state Run. apply state_operands; [exact V|].
  exact (SelectTyped.bindings_inputs md V ge c fuel init first Env I Start state Run).
Qed.
Section Sites.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line))) {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).
Definition handles (result : FileCall.exit_contract) (route : routing a) fam :=
  SelectRuntime.origin_links w rt -> forall (saved : function_call -> function_call -> Prop) (how : BufferedOrigin.binding) x c inner sites l pc u (rep : function_call -> lconfig -> nat -> machine -> Prop),
  BufferedOrigin.buffered c = true -> fam x = true -> site outputs md x l pc -> cuts outputs md pc = true ->
  BufferedCut.current w md outputs a ge saved how true sites [] c inner l pc u -> OpenLocated.open_reached OutsideStep md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) ->
  (forall next j v, (exists y, site outputs md y next j) -> BufferedCut.current w md outputs a ge saved how true sites [] c inner next j v ->
    OpenLocated.open_reached OutsideStep md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep c next j v) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) (cuts outputs md) rep c false l pc u.

Lemma run_let_by {result : FileCall.exit_contract} (route : routing a) accept :
  (forall x, let_family accept x = true -> stays_on route (emitted x)) ->
  let_sites_by w md outputs a ge route accept uniform_use ->
  (forall (contract : FileCall.exit_contract) c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u,
    let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
    prepared_insts locs = [] -> accept rc d k o args = true -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
    In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
    (forall r, nm_find d (rc_reg rc) = Some r -> pm_home pm d = HReg r /\
       (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc))) ->
    (forall t, In (Tmp t) args -> forall r, nm_find t (rc_reg rc) = Some r ->
      value_x ge (view pm st) (operand_class o k) (Tmp t) = Some (WInt (get_reg (integer_size (operand_class o k)) (home_register r) u))) ->
    let i := Let d k o args in let lines := reinst_lines rc b (EPlain idx (PInst (FPlain i))) in
    lines <> [] /\ private_impl contract md c entry a ge lo lines
      (cursor f st locals cs b (i::locs ++ rest) j m fuel) u (after_let f locals cs b rest j m fuel)) ->
  handles result route (let_family accept).
Proof.
  intros Stay Sites Local Origins saved how x c inner sites l pc u rep test Ok Site Cut Inv Reach Account Leaf. specialize (Stay x Ok). unfold let_family in Ok.
  destruct (action x) as [| |ord eb off ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  pose proof Inv as [Ready _ _ Program Path _ _ _ _ Phase _ _ _].
  assert (Here : phase w md outputs a inner l pc u \/ resume_suffix md outputs pc)
    by (destruct Phase as [[_ P]|[R _]]; auto).
  destruct (Sites x inner l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut Here (typed _ _ _ _ _ _ Program Ready Path)) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & Rep & Plan & Context & Member & Unique & Home & Input & Pos & Interior & Exit).
  unfold emitted in Stay,Pos,Interior,Exit. rewrite Act in Stay,Pos,Interior,Exit.
  destruct (Local (fun _ => result c) (PacketTransfer.physical c) entry _ _ idx _ st locals cs (eb_label eb) locs rest j m fuel _ _ _ _ u Skip Ok Plan Context Member Unique
    ltac:(intros r Reg; unfold has_location,integer_destination in Home; rewrite Reg in Home; apply Home; reflexivity)
    ltac:(intros n Use r Reg; specialize (Input n _ (conj Use eq_refl)); unfold has_location,integer_input in Input;
      rewrite Reg in Input; apply Input; reflexivity))
    as (Nonempty & Impl).
  replace (PacketTransfer.physical c) with (BufferedOrigin.lender c) in Impl by (unfold BufferedOrigin.lender; now rewrite test).
  exact (BufferedAdvance.lift_position OutsideStep w md outputs a ge route saved how c inner test sites result rep Leaf x entry _ pc u _ _ Stay Origins Site Inv Reach Account Pos Nonempty Rep ltac:(discriminate) Impl Interior Exit).
Qed.
End Sites.

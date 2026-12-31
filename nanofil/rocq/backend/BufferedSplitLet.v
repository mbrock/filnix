(** Both conversion paths leave the result in RAX. The final move
    places the value in a register or a slot of the private [[frame]]. *)
From Backend Require BufferedLet.
From Backend Require BufferedFrame BufferedCut BufferedAdvance FixedPublic FixedSender.
From Backend Require BufferedOrigin.
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Text Asm Plan Layout EmitInst Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64File Amd64Labels Amd64AllocatedHome Amd64StaticUsesLines Amd64Compiled SelectRoutes
  Amd64AuditCompiler Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectFragment SelectALU SelectLayout SelectDriver SelectInv SelectLet SelectRouting SelectCompare SelectMoves SelectSpill.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require Import SelectWindows.
From Backend Require ProviderLoan RootAdvance RootPaths RootLet RootReturn PacketTransfer BufferEntry.
Section Conversion.
Context {result : FileCall.exit_contract}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).
Let lo := layout_of md.
Let cut := cuts os md.
Let run c rep := run_by (ProviderLoan.restricted a route) (OutsideStep:=OutsideStep) FileCall.owned (fun _ => result c) ge lo cut (ProviderLoan.next a route OutsideStep result ge lo c cut rep) (PacketTransfer.physical c).
Lemma run_split_let accept : validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some os ->
  (forall x ord eb off idx d k o args,
    action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
    accept (context x) d k o args = true -> scalar_class k /\ resumes os md x = []) ->
  (forall c (local : routing a) (contract : FileCall.exit_contract) rep entry rc idx f st locals cs b locs rest j m fuel d k o args u,
    let pm := lo_place lo f in let i := Let d k o args in
    let l := cursor f st locals cs b (i::locs ++ rest) j m fuel in
    accept rc d k o args = true ->
    (forall n t, typed_use o k args n t -> has_location rc n = true -> integer_input ge pm rc c entry m st u n t) ->
    has_location rc d = true /\ (forall r, nm_find d (rc_reg rc) = Some r -> k = L /\ temp_is_w rc d = false) /\
    exists lines y, reinst_lines rc b (EPlain idx (PInst (FPlain i))) = lines ++ rstore_key rc "rax" (KTmp d) /\
      lines <> [] /\ wrap (integer_size k) y = y /\
      inst_step ge (frame_of lo (lc_frame l)) m i = Some (IContinue (put d (WInt y) (view pm st)) locals m) /\
      forall pc, let last := (pc + List.length lines)%nat in placed_at (output_lines os) pc lines ->
        (forall j, (pc < j < last)%nat -> cut j = false) ->
        (forall v, delivered u RAX y v -> run_by local (OutsideStep:=OutsideStep) FileCall.owned contract ge lo cut rep c (cut last) l last v) -> run_by local (OutsideStep:=OutsideStep) FileCall.owned contract ge lo cut rep c false l pc u) ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md os a ge result route (let_family accept).
Proof.
  intros V Plain Keep Built Form Local.
  assert (Sites : RootLet.let_sites_by w md os a ge route accept typed_use).
  { apply (RootLet.home_sites_by _ _ _ _ _ route _ _ V Plain Keep Built). intros x ord eb off idx d k o args Act Ok.
    destruct (Form _ _ _ _ _ _ _ _ _ Act Ok) as [Kind Empty]. split; [exact Kind|]. split; [|exact Empty].
    intros f Valid n t. exact (typed_arg _ _ _ _ _ _ _ _ Kind Valid). }
  intros Origins saved how x c inner sites l pc u rep Test Ok Site Cut Inv Public Account Leaf. unfold let_family in Ok.
  destruct (action x) as [| |ord eb off ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  pose proof Inv as [Ready _ _ Program Path _ _ Anchor _ Phase _ _ _].
  assert (PhaseAt : phase w md os a inner l pc u \/ resume_suffix md os pc)
    by (destruct Phase as [[_ P]|[R _]]; auto).
  destruct (Sites x inner l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut PhaseAt (BufferedLet.typed _ _ _ _ _ _ Program Ready Path)) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & State & Plan & Ctx & Member & Unique & Home & Input & Pos & Interior & Exit).
  destruct Site as (X & _ & Listing & _). pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  set (f := fn x) in *. set (rc := context x) in *. set (b := eb_label eb) in *.
  set (cur := cursor f st locals cs b (Let d k o args::locs ++ rest) j m fuel) in *.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as (Bound & _).
  assert (Loan : forall off z need, slot_access (context x) inner entry m u off z need ->
      slot_access (context x) (PacketTransfer.physical c) entry m u off z need).
  { intros p z need [[_ Slot] _]. apply slot_accessible; [exact Bound|exact Slot|].
    destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc0 & _ & _ & Body).
    exact (proj1 (body_frame _ _ _ _ _ Body)). }
  destruct (Local (PacketTransfer.physical c) (ProviderLoan.restricted a route) (fun _ => result c) (ProviderLoan.next a route OutsideStep result ge lo c cut rep) entry rc idx f st locals cs b locs rest j m fuel d k o args u Ok
    ltac:(intros n t Use Loc; specialize (Input n t Use Loc); unfold integer_input in *; destruct (nm_find n _); [exact Input|];
      destruct Input as (p & P & H & A & Value); exists p; exact (conj P (conj H (conj (Loan _ _ _ A) Value))))) as
    (Loc & Full & lines & y & Eq & Ne & Small & Eval & Execute).
  assert (Lines : emitted x = lines ++ rstore_key rc "rax" (KTmp d)) by (unfold emitted; rewrite Act; exact Eq).
  rewrite Lines in Here,Interior,Exit. destruct (placed_split _ _ _ _ Here) as [Body Store].
  set (mid := (pc + List.length lines)%nat) in *.
  specialize (Home Loc). unfold integer_destination in Home.
  assert (One : List.length (rstore_key rc "rax" (KTmp d)) = 1%nat).
  { unfold rstore_key. destruct (nm_find d _) eqn:D; [reflexivity|]. destruct Home as (delta & Slot & _).
    unfold slot_store,with_slot. now rewrite Slot. }
  rewrite length_app,One,Nat.add_assoc,Nat.add_1_r in Interior,Exit. fold mid in Interior,Exit.
  refine (ProviderLoan.transfer a route OutsideStep result ge lo c cut rep cut (fun _ h => h) false cur pc u _).
  refine (Execute pc Body _ _); [intros; apply Interior; lia|]. intros v [[Bytes [Map Other]] Value].
  assert (Less : (pc < mid)%nat) by (unfold mid; destruct lines; [contradiction|cbn; lia]).
  unfold cut. fold mid. rewrite Interior by lia.
  pose proof (here _ _ _ _ _ _ _ _ State) as Rep.
  assert (Save : forall s, body (lo_place lo f) rc s st u -> body (lo_place lo f) rc s st v)
    by (intro s; exact (preserve_body _ _ s _ _ _ (conj Bytes (conj Map Other)))).
  assert (Finish : forall next t, lreachable ge lo cur next ->
    (after_let f locals cs b rest j m fuel None next /\ active md entry next t) ->
    private_step ge lo entry cur u next t -> run c rep (cut (S mid)) next (S mid) t).
  { intros next t Reach [Next Active] Effect. destruct (Exit None next _ Reach Next eq_refl) as [[Cut' Begin] [Site' Frame]].
    unfold run,cut. rewrite Cut'. apply as_tree,SelectRun.leaf.
    unfold ProviderLoan.next,cut. rewrite Cut'. apply as_tree,SelectRun.leaf.
    destruct (BufferedAdvance.advance OutsideStep w md os a ge saved how c inner Test sites entry cur u next t pc (S mid)
      Origins Inv Public State (nth_error_In _ _ (proj1 (item_facts _ _ X))) ltac:(discriminate) Active Effect Frame Begin) as [Now Opened].
    apply Leaf; try assumption. now rewrite (proj1 (proj1 Effect)). }
  unfold rstore_key in Store. destruct (nm_find d (rc_reg rc)) as [r|] eqn:D.
  - destruct (Full r eq_refl) as [-> Wide]. rewrite Wide in Store. destruct Home as [Place Saved].
    destruct (write_result md entry ge f (lowered x) rc st locals cs b locs rest j m fuel d L o args u v r y
      Skip Plan Ctx (or_intror eq_refl) Member Unique Place Saved Rep Bytes Map Save Small Eval) as (next & Reach & Next & Effect).
    destruct (placed_cons _ _ _ _ Store) as [At _]. eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
    + exists (Basic (Ordinary (IMov S64 (SReg RAX) (home_register r)))). split; [destruct r; reflexivity|].
      intros p n need E. rewrite file_attempted_basic in E. discriminate.
    + intro h. rewrite <- Value in Next,Effect. destruct r; exists next; exact (conj Reach (Finish _ _ Reach Next Effect)).
  - destruct Home as (delta & Slot & Place & Access). unfold slot_store,with_slot in Store. rewrite Slot in Store.
    assert (BP : get_reg S64 RBP v = get_reg S64 RBP u) by (apply Other; [now left|discriminate]).
    destruct (store_result a (PacketTransfer.physical c) lo cur rc entry delta v (slot_access_after rc (PacketTransfer.physical c) entry m u v delta S64 Write (Loan _ _ _ Access) Bytes Map BP))
      as (op & suf & operands & E & Safe & Step). rewrite E in Store. destruct (placed_cons _ _ _ _ Store) as [At _].
    eapply routed_line; [exact At|apply ordinary_here; inversion E; discriminate|exact Safe|]. intro h. rewrite Step,BP,Value.
    destruct (write_slot_result md inner entry ge f (lowered x) rc st locals cs b locs rest j m fuel d k o args u v delta y
      Skip Plan Ctx (proj1 (Form _ _ _ _ _ _ _ _ _ Act Ok)) Member Unique Place Access Rep Bytes Map Save Small Eval)
      as (next & Reach & Next & Effect). exists next. split; [exact Reach|exact (Finish _ _ Reach Next Effect)].
Qed.
End Conversion.

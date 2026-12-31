(** A return from the bottom private frame must run the adapter's
    restore sequence. The source may still have erased locations to
    cross before it reaches the return. *)
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler
  Amd64Compiled Amd64LoopGuard Located Gimso SelectTerms SelectInv SelectDriver SelectRouting SelectCopy
  SelectFamilies SelectTrack SelectFragment SelectLayout SelectLiveness SelectWindows Fuse.
From Backend Require PacketRoot RootKind RootCut RootPosition RootEnd RootReturn RootLeave ProviderDelivery Ledger
  BufferEntry OpenLocated SelectOutermost.
Import ListNotations.
Local Open Scope list_scope.

From Backend Require BufferedEnd BufferedBase BufferedPop FixedActivation BufferedFrame.
From Backend Require Import Emit.
From Stdlib Require Import String. Local Open Scope list_scope.
Lemma uninterrupted md os x j : let rc := context x in
  BufferedEnd.checked x j -> emitted x = RootReturn.loads rc (fn_ret (fn x)) j ++
    rframe_pop rc ++ rsuccess rc Registers -> resumes os md x = [] /\ emitted x <> [].
Proof.
  intros rc Input Code. unfold resumes. rewrite Code. unfold BufferedEnd.checked in Input.
  destruct (fn_ret (fn x)) as [k| | |]; try contradiction;
    [destruct k|]; destruct j; try contradiction.
  all: lazymatch goal with
  | |- context [RootReturn.loads _ RVoid JRetVoid] =>
      cbn [RootReturn.loads app]; split; [apply SelectFamilies.exit_lines|intro Bad; apply app_eq_nil in Bad as [_ Bad]; discriminate]
  | |- context [RootReturn.loads _ (RClass P) (JRet ?src)] =>
      exact (SelectFamilies.pointer_lines md os rc src _ (SelectFamilies.exit_lines md os rc) (start os x))
  | |- context [RootReturn.loads _ (RClass Double) (JRet ?src)] =>
      destruct (return_move md os rc src Double "a"%string false eq_refl) as (i & Load & No);
      cbn [RootReturn.loads rret_value]; rewrite Load; cbn [app numbered]; rewrite No; split;
      [apply (SelectFamilies.exit_lines md os rc (S (S (start os x))))|discriminate]
  | |- context [RootReturn.loads _ (RClass ?k) (JRet ?src)] =>
      destruct (SelectFamilies.return_move md os rc src k "d"%string _ eq_refl) as (op & Move & Local);
      cbn [RootReturn.loads rret_value]; rewrite Move; cbn [app numbered]; rewrite Local;
      split; [apply (SelectFamilies.exit_lines md os rc (S (start os x)))|discriminate]
  end.
Qed.
Lemma narrow x r p j q label following : In (fn_ret (fn x)) [RVoid;RClass W;RClass L;RClass P;RClass Double] ->
  q = Abi.lower_jump r p j -> (exit_ok x q || wide_exit x q) = true ->
  BufferedEnd.checked x j /\ rejump_lines (context x) label following (EJumpPlain q) =
    RootReturn.loads (context x) (fn_ret (fn x)) j ++ rframe_pop (context x) ++ rsuccess (context x) Registers.
Proof.
  intros Allowed J Form. apply orb_true_iff in Form as [Ok|Wide].
  2: { destruct (wide_jump [] true true _ _ _ _ _ J Wide) as [(half & src & Q & Ret & Sig & Input)|
       [(v & z & k & h & _ & _ & Sig & _)|(front & half & src & z & _ & _ & Sig & _)]];
       rewrite Sig in Allowed; try destruct half; simpl in Allowed; try (intuition discriminate).
       rewrite Q, Ret. unfold BufferedEnd.checked. rewrite Sig. now split. }
  destruct (exit_jump _ _ _ _ _ J Ok) as [[-> ->]|[(src & -> & -> & Sig & Good)|(half & src & -> & -> & Sig & Good)]].
  - unfold exit_ok in Ok. unfold BufferedEnd.checked. destruct (fn_ret (fn x));try discriminate. now split.
  - unfold BufferedEnd.checked. rewrite Sig. exact (conj Good eq_refl).
  - unfold BufferedEnd.checked. rewrite Sig. destruct half; exact (conj Good eq_refl).
Qed.

(** After the result loads, the private epilogue returns to the adapter. *)
Theorem outer E w md os rt (a : addresses rt (output_lines os)) (mode : routing a) ge rep c inner x st locals b j m fuel u how sites xs
    (test : FixedActivation.fixed_buffer c = true) :
  let l := at_inst (fn x) st locals [] b xs j m fuel in let pc := start os x in let rc := context x in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) -> fn x = call_function c ->
  BufferedEnd.checked x j -> emitted x = RootReturn.loads rc (fn_ret (fn x)) j ++ rframe_pop rc ++ rsuccess rc Registers ->
  placed_at (output_lines os) pc (emitted x) -> stays_on mode (emitted x) ->
  local_path ge (layout_of md) [] l (at_inst (fn x) st locals [] b [] j m fuel) ->
  BufferedBase.current w md os a how ge sites [] c inner l pc u ->
  OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) m ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge) ge (layout_of md) (cuts os md) rep c false l pc u.
Proof.
  intros l pc rc Pieces X Fn Input Code Here Local Path State Actual Account.
  destruct (uninterrupted md os x j Input Code) as [Empty Nonempty].
  destruct (BufferedEnd.boundary_from E w md os rt a mode ge rep c inner x st locals b j m fuel u how sites xs test
    Pieces X Fn Input Path State Actual Account) as (resume & Uncut & Run).
  subst rc. rewrite <- Code in Run.
  refine (RootPosition.segment E md os a mode ge c _ rep _ _ pc l u Nonempty Here Local
    (straight md os Pieces x _ X eq_refl Empty) Run _).
  intros dst next v k (-> & -> & Finish) Target. change (k = resume) in Target. now rewrite Target,Uncut.
Qed.

(** Only the public result kinds can leave the bottom [[frame]]. The fixed adapter accepts a Double in XMM0 as well as integer, pointer and void returns. *)
Theorem bottom E w md os rt (a : addresses rt (output_lines os)) (mode : routing a) ge rep c inner x l pc u how sites
    (test : FixedActivation.fixed_buffer c = true) :
  force_pieces (module_code_allocated md) = Some os -> site os md x l pc -> lc_callers l = [] ->
  fam_return x = true -> stays_on mode (emitted x) -> BufferedBase.current w md os a how ge sites [] c inner l pc u ->
  OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge) ge (layout_of md) (cuts os md) rep c false l pc u.
Proof.
  intros Pieces (X & Fn & List & Match) Bottom Ok Stay Now Actual Bank.
  pose proof Now as [_ _ _ _ Path _ _ Anchor Control _ _ _ _].
  pose proof test as T. unfold FixedActivation.fixed_buffer in T. apply andb_true_iff in T as [_ N]. apply negb_true_iff in N.
  unfold BufferedBase.anchor,BufferedFrame.anchor in Anchor. rewrite N in Anchor.
  destruct Anchor as [[Ready _] _]. destruct (BufferedPop.bounds _ _ _ _ Ready) as [Allowed _]. unfold BufferedPop.kinds in Allowed.
  assert (Entry : fn x = call_function c) by (rewrite <- Fn; exact (SelectOutermost.entry_function _ _ _ _ Path Bottom)).
  rewrite <- Entry in Allowed. specialize (Control Bottom). destruct Control as (Doom & Locals & _).
  destruct (exit_spec x Ok) as (n & eb & q & Act & Jump & Form).
  unfold matches in Match. rewrite Act in Match.
  destruct l as [[f st locals doom pt] cs m fuel]. cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals,Bottom.
  subst f doom cs. destruct pt as [|name [pred|]|]; try contradiction.
  destruct Match as (-> & b & pre & post & B & E0 & Aligned & Prefix & Empty & Point).
  injection Point as -> -> ->.
  pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
  unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
  apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
  assert (Erased : prepared_insts (flat_map source post ++ residual b (pre ++ post)) = []).
  { unfold prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
  pose proof (executing os (SelectDriver.index x) (fn x) (lowered x) (context x) n b eb (pre ++ post) [] B E0) as Pos.
  rewrite app_nil_r in Pos. specialize (Pos Aligned). cbn [flat_map app] in Pos.
  unfold group_lines,SelectLayout.jump_lines in Pos. rewrite <- Body,Jump,length_app in Pos.
  cbn [List.length] in Pos. rewrite Nat.add_succ_r in Pos.
  assert (Here : placed_at (output_lines os) (start os x) (emitted x)).
  { unfold start,emitted. rewrite Act,Jump, <- Name. exact (position_lines _ _ _ _ _ List _ _ _ Pos). }
  set (xs := flat_map source post ++ residual b (pre ++ post)) in *.
  pose proof (local_locations ge (layout_of md) [] (fn x) st locals [] (b_label b) xs [] (b_jump b) m fuel Erased) as Skip.
  rewrite app_nil_r in Skip.
  destruct (narrow x _ _ _ _ (eb_label eb) (SelectEdges.following (lowered x) n) Allowed J Form) as [Input Code].
  refine (outer E w md os rt a mode ge rep c inner x st locals (b_label b) (b_jump b) m fuel u how sites xs test
    Pieces X Entry Input _ Here Stay Skip Now Actual Bank).
  unfold emitted. now rewrite Act,Jump.
Qed.

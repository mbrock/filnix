(** A [[getter]] returns the address and lower word of a global.
    Lowering keeps the name of the global and the position of its
    copy even when earlier instructions fuse. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitInst Regs
  Amd64StaticUsesLines Amd64Survives Amd64EmitAllocation Amd64Lowering Amd64Compiled
  Located LocatedAllocation SelectDriver SelectSpill SelectLayout SelectWindows
  SelectAccessSource SelectGetterForm SelectCold SelectFunctionGet SelectAllocForm
  SelectFamilies SelectNoLower SelectFlightInputs Amd64Frame.
From Backend Require LocatedSlots LocatedSharedCaps LocatedBindings SelectCursorForm
  SelectPointerCopyItems SelectJumpInput SelectObligations SelectPollLayout
  Amd64WordCompiler Amd64EmitFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition global k := match k with GetLocal n | GetExternal n | GetWeak n => n end.
Definition get idx k d := EPlain idx (PAbi [AOrigin; AGetter k d]).

Lemma chunk xs idx k d : selected_chunk xs (get idx k d) -> xs = [Let d P Copy [Global (global k)]].
Proof.
  intro C. inversion C as [ys j pi Plan|a b reads j p q e A B Flight]; subst.
  - destruct Plan as (fi & sy & payload & reads & F & L).
    apply SelectCursorForm.plain. enough (fi = FPlain (Let d P Copy [Global (global k)])) by congruence.
    unfold lower_inst in L. repeat match type of L with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate.
    all: try match type of L with context [small_copy ?sy ?n ?r ?args] =>
      destruct (small_copy sy n r args) as [filter|]; [destruct filter|]; discriminate end.
    injection L as <- <-. unfold getter_target. destruct (_ && _), (nm_mem s (sy_weak sy)); reflexivity.
  - unfold try_fuse_flight in Flight. repeat match type of Flight with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate.
Qed.

(** Each preceding plan instruction consumes its own number of
    source instructions. Locations consume no positions. *)
Lemma position xs es off idx k d : covers selected_chunk xs es ->
  nth_error es off = Some (get idx k d) ->
  nth_error xs (preceding (firstn off es)) = Some (Let d P Copy [Global (global k)]).
Proof.
  intro Cover. revert off. induction Cover as [|ys e rest tail Pick More IH]; intros [|off] At; try discriminate.
  - injection At as ->. now rewrite (chunk _ _ _ _ Pick).
  - cbn [firstn]. unfold preceding. cbn [fold_right]. rewrite <- (selected_length _ _ Pick),nth_error_app2 by lia.
    rewrite Nat.add_comm,Nat.add_sub.
    exact (IH off At).
Qed.

Lemma source_copy sy f pl n eb off idx k d : lower_function sy f = Some pl ->
  nth_error (allocated_blocks pl) n = Some eb -> nth_error (eb_insts eb) off = Some (get idx k d) ->
  exists b, nth_error (fn_blocks f) n = Some b /\
    nth_error (filter unlocated (b_insts b)) (preceding (firstn off (eb_insts eb))) = Some (Let d P Copy [Global (global k)]).
Proof.
  intros Low Block At. pose proof (lower_aligned _ _ _ Low) as Al.
  assert (Match : exists b gs, nth_error (fn_blocks f) n = Some b /\ aligned pl b eb gs).
  { clear Low. revert n Block. induction Al as [|x y xs ys [gs A] Rest IH]; intros [|n] Block; try discriminate.
    - injection Block as ->. exists x,gs. now split.
    - exact (IH n Block). }
  destruct Match as (b & gs & Here & _ & _ & Body & Code & _ & _ & Groups).
  exists b. split; [exact Here|]. rewrite Code in At |- *.
  pose proof (position _ _ _ _ _ _ (intervals_cover _ Groups) At) as Found.
  assert (Prep : forall xs, prepared_insts xs = map prepared_check (filter unlocated xs)).
  { induction xs as [|i xs IH]; [reflexivity|]. destruct i; cbn [filter unlocated map]; rewrite <- IH; reflexivity. }
  rewrite Prep,nth_error_map in Found. rewrite Body,filter_app,nth_error_app1.
  - destruct (nth_error (filter unlocated (flat_map source gs)) _) as [i|]; [|discriminate]. cbn [option_map] in Found. injection Found as Eq.
    unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || now rewrite Eq.
  - apply nth_error_Some. intro E. rewrite E in Found. discriminate.
Qed.

(** Even a weak getter emits a call on its non-null path. The
    compiler therefore links the caller's frame in all three cases. *)
Lemma reaches rc bs eb idx k d : In eb bs -> In (get idx k d) (eb_insts eb) ->
  lines_reach_safepoint (reblocks_lines_acc rc bs []) = true.
Proof.
  intros B I. destruct (emitted_instruction rc _ [] _ _ B I) as (pre & post & ->).
  unfold lines_reach_safepoint. rewrite !existsb_app. apply orb_true_iff. right. apply orb_true_iff. left.
  apply existsb_exists. exists (ins0 "call" [match k with GetLocal s => sym (getter_symbol (name_text s))
    | GetWeak s | GetExternal s => plt (getter_symbol (name_text s)) end]). split; [|reflexivity].
  destruct k; cbn [get reinst_lines rpinst_lines flat_map raction_lines app]; unfold rgetter_call;
    repeat rewrite in_app_iff; cbn [In]; repeat rewrite in_app_iff; cbn [In]; intuition congruence.
Qed.

Lemma linked sy f pl rc eb idx k d : allocated_context sy f pl = Some rc ->
  In eb (allocated_blocks pl) -> In (get idx k d) (eb_insts eb) -> rc_framed rc = true.
Proof.
  unfold allocated_context. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. intros C B I. injection C as <-.
  exact (reaches _ _ _ _ _ _ B I).
Qed.

(** Both a getter and an allocation define a pointer. Its address
    and lower word must have separate homes in the caller. *)
Lemma result md x eb op d : valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function (module_symbols md) (fn x) = Some (lowered x) ->
  allocated_context (module_symbols md) (fn x) (lowered x) = Some (context x) ->
  In eb (allocated_blocks (lowered x)) -> In op (eb_insts eb) -> In d (einst_defs op) ->
  In (d,P) (temp_defs (fn x)) -> result_ok x d = true.
Proof.
  intros V M Low C B I Writes Def.
  assert (Kept : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. now exists op. }
  destruct (SelectJumpInput.home md _ x V M Low C _ _ Def eq_refl Kept) as [Word Root].
  specialize (Root eq_refl). unfold root_slot in Root.
  destruct (pm_lower _ _) as [|dest|] eqn:D; try discriminate.
  pose proof (LocatedBindings.inventory_in _ _ Def) as Inv.
  destruct (SelectPointerCopyItems.payload md x V M Low C _ _ _ _ Inv D Word) as (Kd & Td & out & Out & Sep).
  pose proof (proj2 (LocatedSharedCaps.lower_slot_home _ _ _ _ _ D)) as Slot.
  destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & Numbers & _ & Pass & Eq).
  pose proof (proj1 (Amd64EmitFrame.assigned_home _ _ _ _ _ _ _ _ _ (rc_framed (context x)) d P V M Low Numbers Pass Def eq_refl)) as Kind.
  rewrite <- Eq in Kind. unfold result_ok,temp_is_w. cbn zeta. rewrite Slot,Kind,Kd,Td.
  unfold address_ok. unfold locate in Out. destruct (nm_find d (rc_reg _)); [reflexivity|].
  destruct (slot _ _) eqn:S in Out; [|discriminate]. injection Out as <-. rewrite S. exact Sep.
Qed.

Definition linkage_ok md k := match k with
  | GetLocal n => getter_ok md n || function_ok md n
  | GetExternal n => plt_ok md n
  | GetWeak _ => false end.

(** The selector still checks the target and the displacement of
    the origin word. Neither condition affects which copy the
    getter implements or where the caller saves its result. *)
Theorem structural md os x n eb off idx k d :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (get idx k d) ->
  (fam_get md x = true <-> linkage_ok md k = true /\ cx_base (rc_cx (context x)) <= 2147483656).
Proof.
  intros V Built Member Act.
  apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & u & At & _ & Low & C & _ & _ & -> & Need).
  cbn [action] in Act. subst u.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-.
  set (x := Item i f pl rc (Instruction n eb off (get idx k d))).
  destruct (source_copy _ _ _ _ _ _ _ _ _ Low Block Op) as (b & Here & Src).
  assert (Copy : copy_at b eb off d (global k) = true).
  { unfold copy_at. now rewrite Src,!term_eqb_refl. }
  assert (Def : In (d,P) (temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in Here|].
    apply in_or_app. right. apply in_flat_map. apply nth_error_In,filter_In in Src as [InS _].
    eexists. split; [exact InS|now left]. }
  apply nth_error_In in At,Block,Op.
  pose proof (result md x eb _ d V At Low C Block Op (or_introl eq_refl) Def) as Result.
  assert (Call : call_result_ok x d = true <-> cx_base (rc_cx rc) <= 2147483656).
  { unfold call_result_ok. rewrite Result. cbn [x fn lowered context andb].
    rewrite (SelectPollLayout.structural _ _ _ _ _ V At Low C),(linked _ _ _ _ _ _ _ _ C Block Op). tauto. }
  unfold fam_get,getter_family,fam_function_get. cbn [x action fn get context]. rewrite Here.
  destruct k; cbn [global linkage_ok] in Copy |- *.
  2: { split; [discriminate|intros [Bad _]; discriminate]. }
  all: now rewrite Copy,andb_true_r,andb_true_iff,Call.
Qed.

(** When the frame fits the target, only the linkage check remains.
    The selector has no rule for the null path of a weak getter. *)
Theorem enumerated borrowed enabled md os x n eb off idx k d :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (get idx k d) ->
  frame_encodable (rc_cx (context x)) -> linkage_ok md k = true ->
  family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Fits Link.
  assert (Ok : fam_get md x = true).
  { apply (structural _ _ _ _ _ _ _ _ _ V Built Member Act). split; [exact Link|].
    apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & u & At & _ & Low & C & _ & _ & -> & _).
    pose proof (Amd64EmitFrame.base_bounds _ _ (SelectPollLayout.ready _ _ _ _ _ V (nth_error_In _ _ At) Low C)).
    unfold frame_encodable in Fits. cbn [context] in Fits |- *. lia. }
  unfold family_with. rewrite Ok. repeat rewrite orb_true_r. reflexivity.
Qed.

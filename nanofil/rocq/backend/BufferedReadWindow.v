(** A local declaration and an access each occupy one group of
    emitted lines. We find the matching instructions in the IR
    [[block]] and the first instruction after the group. *)
From Backend Require BufferedBase BufferedSegment BufferedAdvance FixedPublic FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved BufferedLet.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Machine Amd64Procedure
  Amd64AuditCompiler Amd64File Amd64Compiled Amd64StaticUsesLines Amd64EmitListing Amd64LoopGuard
  Located LocatedAllocation Gimso SelectRep SelectFile SelectDriver SelectLayout SelectWindows
  SelectInv SelectCopy SelectFragment.
From Backend Require RootCut.
Import ListNotations.
Local Open Scope Z_scope.

Lemma instruction_window {how : BufferedOrigin.binding} w md os {rt} (a : addresses rt (output_lines os)) ge {sites outer} x c l pc u ord eb k op :
  let last := (start os x + length (emitted x))%nat in
  force_pieces (module_code_allocated md) = Some os -> action x = Instruction ord eb k op ->
  resumes os md x = [] -> site os md x l pc -> BufferedBase.current w md os a how ge sites [] outer c l pc u ->
  exists entry st locals cs b pre g post extra rest m fuel,
    pc = start os x /\ l = at_inst (fn x) st locals cs (b_label b) (source g ++ extra ++ rest) (b_jump b) m fuel /\
    frame_ready l /\ active_frame w md os a c entry l u /\
    nth_error (fn_blocks (fn x)) ord = Some b /\ aligned (lowered x) b eb (pre ++ g :: post) /\
    flat_map chosen pre = firstn k (eb_insts eb) /\ chosen g = [op] /\ interval g /\ prepared_insts extra = [] /\
    b_insts b = flat_map source pre ++ source g ++ extra ++ rest /\
    placed_at (output_lines os) pc (emitted x) /\ (forall j, (pc < j < last)%nat -> cuts os md j = false) /\
    ordinary_cut os md last /\ (forall next, lf_fn (lc_frame next) = fn x ->
      lf_at (lc_frame next) = Exec (b_label b) rest (b_jump b) -> exists y, site os md y next last).
Proof.
  intros last Built Act Empty (X & Fn & Listing & Match) Inv. unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb k op (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [H|[Bad _]]; [exact H|now rewrite Empty in Bad]. }
  clear Match. destruct Here as [Start Site].
  destruct Inv as [_ _ _ _ _ _ _ _ _ [[_ Phase]|[Resume _]] _ _ _].
  2: { subst pc. destruct Resume as (y & Y & At & Bound). pose proof (resume_bound os md _ _ At).
       destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia. }
  destruct Phase as [inner fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry Active] _|l pc u r z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & _ & Neg & _).
    cbn [lc_frame lc_fuel lf_fn lf_at lf_doomed] in Fn,Doom,Neg,Site. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    pose proof Aligned as (_ & _ & Body & _ & _ & _ & Groups). apply Forall_app in Groups as [_ Groups].
    apply Forall_cons_iff in Groups as [One _].
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by now rewrite <- app_assoc.
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as (Cut & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Tail in Point. subst pt.
    rewrite flat_map_app,<- app_assoc in Body. cbn [flat_map] in Body. rewrite <- app_assoc,Tail in Body.
    exists entry,st,locals,cs,b,pre,g,post,extra,rest,m,fuel.
    do 12 (split; [assumption || reflexivity|]). split.
    + intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. exact Range.
    + unfold last,start,emitted. rewrite Act. rewrite flat_map_app,Prefix,flat_map_app,length_app in Cut,Site'.
      cbn [flat_map] in Cut,Site'. rewrite Pick,app_nil_r in Cut,Site'. cbn [flat_map] in Cut,Site'.
      rewrite app_nil_r,Nat.add_assoc in Cut,Site'. now split.
  - subst pc. destruct Resume as (y & Y & At & Bound). pose proof (resume_bound os md _ _ At).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

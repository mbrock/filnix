(** The allocator gives both operands of a [[flight]] a home, even
    when the pointer that supplies the [[lower]] is a third operand.
    When the entire calculation disappears, we prove that the result
    already occupies the right register and lower slot. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitInst Regs
  Amd64StaticUsesLines Amd64Survives Amd64EmitAllocation Amd64Lowering Amd64Compiled
  Located LocatedAllocation SelectDriver SelectSpill SelectFamilies
  SelectLoadForm SelectOffset SelectCarry SelectFlightInputs SelectNoLower SelectAdjust
  Amd64Word EmitOps SelectSilentFlight.
From Backend Require LocatedSharedCaps LocatedBindings SelectOrigin
  SelectCopyItems SelectJumpInput SelectObligations SelectFused.
From Backend Require SelectPointerCopyItems SelectOffsetForms SelectPairForms RegsProof Amd64Frame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Ltac lines Load Save := repeat first
  [ reflexivity | apply Load | apply Save
  | rewrite forallb_app; apply andb_true_iff; split
  | match goal with |- forallb _ (match ?v with _ => _ end) = _ => destruct v end ].

(** The address calculation may use a scratch register before or after
    the first load. Neither order transfers control to a helper. *)
Lemma quiet rc d o a b lw : o = Add \/ o = Sub ->
  forallb no_local (rflight_lines rc d o [a;b] lw) = true.
Proof.
  intro Op.
  assert (Load : forall v dst low, forallb no_local (rload_into rc v false dst low) = true).
  { intros [n|z|g] dst low; unfold rload_into.
    - destruct (nm_find _ _) as [r|].
      + destruct (String.eqb _ _); reflexivity.
      + unfold with_slot. destruct (slot _ _); reflexivity.
    - unfold load_const_reg. cbn zeta. repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
    - reflexivity. }
  assert (Save : forall v, forallb no_local (rload rc v L "c") = true).
  { intros []; unfold rload; cbn [class_half]; try reflexivity.
    - destruct (nm_find _ _); [reflexivity|]. unfold with_slot. destruct (slot _ _); reflexivity.
    - unfold load_const_reg. repeat match goal with |- context [if ?v then _ else _] => destruct v end; reflexivity. }
  assert (Addr : forall dst full, forallb no_local (rflight_addr_into rc o [a;b] dst full) = true).
  { intros dst full. destruct Op as [->| ->]; cbn [rflight_addr_into].
    - assert (Comm : forall x y low, forallb no_local (ralu_comm_into rc "add" false x y dst full low) = true).
      { intros x y low. unfold ralu_comm_into. cbn iota zeta.
        match goal with |- context [if ?c then _ else _] => destruct c end; destruct dst; cbn iota zeta; lines Load Save. }
      destruct (flight_arg_val a), (flight_arg_val b); unfold radd_into; cbn iota zeta; lines Load Save; apply Comm.
    - destruct (flight_arg_val a), (flight_arg_val b); unfold rsub_into; cbn iota zeta; lines Load Save. }
  assert (Lower : forallb no_local (match lw with LowerOf p => rlower_load rc p "rcx"
    | LowerNone => [ins "xor" "l" [reg "ecx"; reg "ecx"]] end) = true).
  { destruct lw as [|[n|z|g]]; try reflexivity. unfold rlower_load,lower_load,slot_load,with_slot.
    destruct (slot _ _); reflexivity. }
  unfold rflight_lines. destruct (nm_find _ _), (shared_lower _ _ _);
    repeat rewrite forallb_app; rewrite Addr; repeat rewrite (proj2 (SelectPointerCopyItems.store _ _ _)); try rewrite Lower; reflexivity.
Qed.

Definition operands x d args lw :=
  let rc := context x in
  exists a y p q, args = [a;y] /\ locate rc (flight_arg_val a) = Some p /\
    locate rc (flight_arg_val y) = Some q /\
    (forall v, In v args -> adjust_ok x d Unchanged v v lw = true) /\ forall t,
    adjust_ok x d t a y lw = offset_ok rc t a y (nm_find d (rc_reg rc)) p q.

Section File.
Context (md : Syntax.module) (x : plan_item).
Let rc := context x.
Let sy := module_symbols md.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc (fn x)) md.
Hypothesis Low : lower_function sy (fn x) = Some (lowered x).
Hypothesis C : allocated_context sy (fn x) (lowered x) = Some rc.

(** Both inputs survive allocation. The destination's lower word is
    distinct from every spilled address, including the result itself.
    The lower donor need not supply either address. *)
Lemma complete eb idx d o args lw : (o = Add \/ o = Sub) -> In eb (allocated_blocks (lowered x)) ->
  In (EPlain idx (PInst (FPlain (Flight d o args lw)))) (eb_insts eb) ->
  operands x d args lw.
Proof.
  intros Op B I. destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Flight d o args lw).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Eq. }
  subst raw. pose proof (validated_inst _ _ _ _ V M Here Src) as U.
  assert (Shape : exists a y, args = [a;y]).
  { destruct Op as [->| ->]; destruct args as [|a [|y [|w vs]]]; try discriminate; eauto. }
  destruct Shape as (a & y & ->).
  cbn [valid_inst] in U. rewrite !andb_true_iff in U. destruct U as [[_ Args] Donor].
  assert (Def : In (d,P) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Here|]. apply in_or_app. right.
    apply in_flat_map. exists (Flight d o [a;y] lw). split; [exact Src|now left]. }
  assert (Kept : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact I|now left]. }
  destruct (SelectJumpInput.home md sy x V M Low C _ _ Def eq_refl Kept) as [Word Root].
  specialize (Root eq_refl). unfold root_slot in Root.
  destruct (pm_lower _ _) as [|dest|] eqn:D; try discriminate.
  pose proof (LocatedBindings.inventory_in _ _ Def) as Inv.
  destruct (SelectPointerCopyItems.payload md x V M Low C _ _ _ _ Inv D Word) as (Kd & Td & out & Out & Sep).
  pose proof (proj2 (LocatedSharedCaps.lower_slot_home _ _ _ _ _ D)) as Slot.
  assert (Read : forall n k, k = P \/ k = L -> valid_use (temp_defs (fn x)) k (Tmp n) = true ->
    In n (inst_uses (Flight d o [a;y] lw)) ->
    word_input x k (Tmp n) = true /\ (k = P -> root_slot x n = true)).
  { intros n k Kind Use Used. unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
    destruct (lookup_some_in _ _ _ _ E) as (q & Name & InT). apply name_eqb_true in Name. subst q.
    assert (Same : h = k) by (destruct Kind as [->| ->]; destruct h; discriminate || reflexivity).
    subst h. assert (Class : proof_class k = false) by (destruct Kind as [->| ->]; reflexivity).
    apply (SelectJumpInput.home md sy x V M Low C _ _ InT Class).
    exact (SelectCopyItems.material _ _ _ _ _ _ _ _ Low B I Used (LocatedBindings.inventory_in _ _ InT) Class). }
  assert (Don : donor_ok x lw = true).
  { destruct lw as [|[n|z|g]]; try reflexivity; try discriminate.
    destruct (Read n P (or_introl eq_refl) Donor) as [Wn Rn].
    { unfold inst_uses,value_temps. apply in_flat_map. exists (Tmp n). split; [apply in_or_app; right; now left|now left]. }
    specialize (Rn eq_refl). unfold root_slot in Rn. destruct (pm_lower (placement_of x) n) as [|s|] eqn:H; try discriminate.
    destruct (LocatedSharedCaps.lower_slot_home _ _ _ _ _ H) as [_ S].
    destruct (SelectPointerCopyItems.payload md x V M Low C _ _ _ _ Inv D Wn) as (Kn & Tn & _). unfold donor_ok. now rewrite Kn,Tn,S. }
  assert (Input : forall v, In v [a;y] -> arg_ok x v = true /\
    exists p, locate rc (flight_arg_val v) = Some p /\ avoids dest p = true).
  { intros v Used. apply forallb_forall with (x:=v) in Args; [|exact Used].
    assert (Use : forall n, flight_arg_val v = Tmp n -> In n (inst_uses (Flight d o [a;y] lw))).
    { intros n E. unfold inst_uses,value_temps. apply in_flat_map. exists (Tmp n). split; [|now left].
      apply in_or_app. left. apply in_map_iff. exists v. split; [destruct v; exact E|exact Used]. }
    destruct v as [[n|z|g]|[n|z|g]]; try discriminate;
      try (split; [reflexivity|exists (Literal z); now split]).
    - destruct (SelectPointerCopyItems.payload md x V M Low C _ _ _ _ Inv D
        (proj1 (Read n L (or_intror eq_refl) Args (Use n eq_refl)))) as (K & T & A).
      split; [unfold arg_ok; cbn [flight_arg_val]; now rewrite K,T|exact A].
    - destruct (SelectPointerCopyItems.payload md x V M Low C _ _ _ _ Inv D
        (proj1 (Read n P (or_introl eq_refl) Args (Use n eq_refl)))) as (K & T & A).
      split; [unfold arg_ok; cbn [flight_arg_val]; now rewrite K,T|exact A]. }
  destruct (Input a (or_introl eq_refl)) as (A & p & At & First).
  destruct (Input y (or_intror (or_introl eq_refl))) as (Y & q & To & Second).
  exists a,y,p,q. split; [reflexivity|]. split; [exact At|]. split; [exact To|]. split.
  { intros v Used. destruct (Input v Used) as (Ok & s & L & Avoid).
    unfold adjust_ok. fold rc in Slot,Out |- *. cbn zeta.
    now rewrite L,Out,Slot,Kd,Td,Don,Ok,Sep,Avoid. }
  intro t.
  unfold adjust_ok. fold rc in Slot,Out |- *. cbn zeta.
  now rewrite At,To,Out,Slot,Kd,Td,Don,A,Y,Sep,First,Second.
Qed.
End File.

(** The generic two-operand emitter always appends an arithmetic
    instruction. Only a special case for zero can leave no address
    instructions, and then the surviving operand stays in place. *)
Lemma erased rc d o a b lw : (o = Add \/ o = Sub) -> rflight_lines rc d o [a;b] lw = [] ->
  exists v, source_arg o [a;b] = Some v /\ In v [a;b] /\ shared rc d v lw.
Proof.
  unfold rflight_lines. intros Op E. destruct (nm_find d _) as [r|] eqn:D.
  2: { apply app_eq_nil in E as [_ E]. apply app_eq_nil in E as [_ S].
       now destruct (proj1 (SelectPointerCopyItems.store _ _ _) S). }
  apply app_eq_nil in E as [L E].
  assert (Lower : shared_lower (rc_cx rc) lw d = true).
  { destruct (shared_lower _ _ _); [reflexivity|]. apply app_eq_nil in L as [_ S].
    now destruct (proj1 (SelectPointerCopyItems.store _ _ _) S). }
  assert (Copy : forall v, rload_into rc (flight_arg_val v) false (hreg64 r) (hreg32 r) = [] -> shared rc d v lw).
  { intros v Load. destruct (SelectPointerCopyItems.address _ _ _ Load) as (n & V & R).
    split; [exact Lower|]. exists n,r. auto. }
  assert (Comm : forall x y, ralu_comm_into rc "add" false x y (Some r) (hreg64 r) (hreg32 r) <> []).
  { intros x y. unfold ralu_comm_into. cbn iota zeta.
    match goal with |- context [if ?c then _ else _] => destruct c end; cbn iota zeta;
      destruct (val_uses_hreg _ _ _); intro H; apply app_eq_nil in H as [_ H];
      try destruct (direct_src_operand _ _ _); try discriminate; apply app_eq_nil in H as [_ H]; discriminate. }
  destruct Op as [->| ->]; cbn [rflight_addr_into] in E; unfold source_arg,zero;
    destruct (flight_arg_val a) as [u|n|] eqn:A, (flight_arg_val b) as [v|m|] eqn:B;
    unfold radd_into,rsub_into in E; cbn iota zeta in E;
    repeat first [discriminate E | solve [exfalso; exact (Comm _ _ E)]
      | apply app_eq_nil in E as [_ E]
      | match type of E with
        | (if ?c then _ else _) = _ => destruct c eqn:?
        | (match ?c with _ => _ end) = _ => destruct c eqn:?
        end ].
  all: match goal with H : (?z =? 0) = true |- _ => apply Z.eqb_eq in H; subst z end;
    match goal with H : integer_immediate false ?k = Some 0 |- _ =>
      assert (Z : wrap S64 k = 0) by (symmetry; exact (RegsProof.imm32_congruent _ _ _ H)) end.
  all: try match type of Z with wrap S64 (- ?k) = 0 =>
    assert (Pos : wrap S64 k = 0) by (replace k with (- -k) by ring; rewrite <- wrap_opp,Z; reflexivity); rewrite Pos end.
  all: rewrite ?Z; first [exists a; split; [reflexivity|]; split; [now left|apply Copy; now rewrite A]
                            |exists b; split; [reflexivity|]; split; [right; now left|apply Copy; now rewrite B]].
Qed.

(** An address move may disappear while the lower word still needs
    to move. We use the silent rule only when both parts vanish. *)
Theorem enumerated borrowed enabled md os x n eb off idx d o args lw :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Flight d o args lw)))) ->
  Amd64Frame.frame_encodable (rc_cx (context x)) -> (o = Add \/ o = Sub) ->
  SelectOffsetForms.distinct (context x) o args (nm_find d (rc_reg (context x))) = true ->
  family_with borrowed enabled md x = true.
Proof.
  intros V Built Member Act Frame Op Dist.
  assert (Facts : SelectPairForms.bounded (context x) /\ operands x d args lw).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & u & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst u.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & inst & Inst & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    set (item := Item i f pl rc (Instruction n eb off (EPlain idx (PInst (FPlain (Flight d o args lw)))))).
    split; [exact (SelectCopyItems.displacement md _ item V (nth_error_In _ _ At) Low C Frame)|].
    exact (complete md item V (nth_error_In _ _ At) Low C eb idx d o args lw Op
      (nth_error_In _ _ Block) (nth_error_In _ _ Inst)). }
  destruct Facts as (Bound & a & b & p & q & -> & A & B & Copy & Homes).
  assert (Covered : fam_adjust x = true \/ fam_silent x = true).
  { destruct (emitted x) eqn:Lines.
    - right. assert (Empty : rflight_lines (context x) d o [a;b] lw = []).
      { unfold emitted in Lines. now rewrite Act in Lines. }
      destruct (erased _ _ _ _ _ _ Op Empty) as (v & Pick & Used & Lower & src & r & Arg & Src & Dst).
      unfold fam_silent. rewrite Act,Pick. unfold SelectSilentFlight.accepts. cbn zeta.
      now rewrite (Copy _ Used),Lower,Arg,Src,Dst,RegsProof.hreg_eqb_refl,Lines.
    - left. assert (Calls : SelectFused.no_calls x = true).
      { unfold SelectFused.no_calls,SelectFused.allowed_calls,emitted. rewrite Act. now apply quiet. }
      unfold fam_adjust,active_lines. rewrite Act,Lines,Calls.
      destruct Op as [->| ->]; rewrite Homes,andb_true_r; apply SelectOffsetForms.checked; auto. }
  unfold family_with. destruct Covered as [H|H]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

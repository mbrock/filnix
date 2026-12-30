(** A [[flight]] can reuse either address operand and can share a
    [[lower]] slot with the pointer that supplies its [[capability]].
    When no pointer supplies the lower word, the processor writes
    zero. The located machine records both result words in one step. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AllocatedHome Amd64StaticUsesLines
  Amd64File Amd64Compiled Amd64AuditCompiler Amd64Survives Located LocatedAllocation LocatedTyped LocatedNeed
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectDriver SelectRouting SelectLetRoute SelectInv SelectLet SelectCompare
  SelectALU SelectSpill SelectOffset SelectCarry SelectLoadForm SelectLoad SelectFlightInputs SelectNoLower SelectLayout SelectWindows.
From Backend Require Amd64EmitFusion LocatedCuts SelectFused SelectAccessSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition adjust d t x y lw := Flight d (adjust_op t) (adjust_args t x y) lw.
Definition adjust_ok item d t x y lw :=
  let rc := context item in
  match locate rc (flight_arg_val x), locate rc (flight_arg_val y), locate rc (Tmp d),
        slot (rc_cx rc) (KLower (KTmp d)) with
  | Some p, Some q, Some out, Some dest =>
    kept item d && temp item d P && donor_ok item lw && arg_ok item x && arg_ok item y &&
    avoids dest out && avoids dest p && avoids dest q && offset_ok rc t x y (nm_find d (rc_reg rc)) p q
  | _,_,_,_ => false end.

Definition active_lines item := match emitted item with [] => false | _ => SelectFused.no_calls item end.

Definition fam_adjust item := match action item with
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Flight d o args lw)))) =>
    match o,args with
    | Add,[x;y] => adjust_ok item d Increase x y lw
    | Sub,[x;y] => adjust_ok item d Decrease x y lw
    | Copy,[x] => adjust_ok item d Unchanged x x lw
    | _,_ => false end && active_lines item
  | _ => false end.

Lemma adjustment item : fam_adjust item = true -> exists ord eb off idx d t x y n,
  action item = Instruction ord eb off (EPlain idx (PInst (FPlain (adjust d t x y n)))) /\
  adjust_ok item d t x y n = true /\ active_lines item = true /\ (t = Unchanged -> y = x).
Proof.
  unfold fam_adjust. repeat match goal with |- (match ?v with _ => _ end) = true -> _ => destruct v; try discriminate end.
  rewrite andb_true_iff. intros [Ok Lines].
  repeat match type of Ok with (match ?v with _ => _ end) = true => destruct v; try discriminate end.
  all: match type of Ok with adjust_ok _ ?d ?t ?x ?y ?n = _ =>
    do 4 eexists; exists d,t,x,y,n; split; [reflexivity|split; [exact Ok|split; [exact Lines|congruence]]] end.
Qed.

Lemma adjust_step md ge f st mid last locals cs b locs rest j m fuel d t x y n z cap :
  let lo := layout_of md in let pm := lo_place lo f in let i := adjust d t x y n in
  let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  prepared_insts locs = [] -> In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  changes st mid (pm_lower pm d) -> mid (pm_lower pm d) = CCap cap ->
  changes mid last (pm_home pm d) -> last (pm_home pm d) = CWord (WInt z) -> pm_home pm d <> pm_lower pm d ->
  inst_step ge (frame_of lo (lc_frame l)) m i = Some (IContinue (put d (WPtr (mkPtr z cap)) (view pm st)) locals m) ->
  local_path ge lo [d] l (cursor f last locals cs b rest j m fuel).
Proof.
  intros lo pm i l Skip Member Unique Lower Root Home Word Sep Eval.
  eapply rt_trans; [|exact (local_locations ge lo [d] f last locals cs b locs rest j m fuel Skip)].
  set (ptr := WPtr (mkPtr z cap)). apply rt_step. split; [|split; [reflexivity|split; [reflexivity|auto]]].
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
    (c':=mkConfig (Semantics.mkFrame f (put d ptr (view pm st)) locals None (Exec b (locs ++ rest) j))
      (callers_of lo cs) m fuel); try apply loses_same; try reflexivity.
  - apply step_next. cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem lc_frame lc_mem lf_at lf_doomed].
    match goal with |- context [inst_step ge ?fr ?mem ?op] =>
      change (inst_step ge fr mem op = Some (IContinue (put d ptr (view pm st)) locals m)) in Eval end.
    now rewrite Eval.
  - change (writes pm [d] (view pm st) (put d ptr (view pm st)) st last). split.
    + intros k ty InT Write. rewrite lookup_put_name in *. destruct (name_eqb k d) eqn:Eq.
      * apply name_eqb_true in Eq. subst k. rewrite (Unique ty InT). unfold read_temp. now rewrite Word,Home,Root by congruence.
      * apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
    + intros h Free. specialize (Free d P Member (or_introl (or_introl eq_refl))).
      unfold occupies in Free. rewrite Home, Lower by tauto. reflexivity.
Qed.

Lemma adjust_impl {result : FileCall.exit_contract} md {rt code} (a : addresses rt code) ge item c s st locals cs b locs rest j m fuel d t x y n u :
  let f := fn item in let rc := context item in let lo := layout_of md in let pm := lo_place lo f in
  let i := adjust d t x y n in let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  let lines := rflight_lines rc d (adjust_op t) (adjust_args t x y) n in
  Abi.lower_function (Abi.module_symbols md) f = Some (lowered item) ->
  allocated_context (Abi.module_symbols md) f (lowered item) = Some rc ->
  prepared_insts locs = [] -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  adjust_ok item d t x y n = true -> (t = Unchanged -> y = x) -> lines <> [] ->
  frame_slots pm rc s u -> operand_reads pm st i ->
  private_impl result md c s a ge lo lines l u (after_let f locals cs b rest j m fuel).
Proof.
  intros f rc lo pm i l lines Plan Ctx Skip Unique Ok Unary NE Free Reads Bounds (pl & ctx & P0 & C0 & Body) post.
  change (Abi.lower_function (Abi.module_symbols md) f = Some pl) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) f (lowered item) = Some ctx) in C0. rewrite Ctx in C0. injection C0 as <-.
  change (body pm rc s st u) in Body.
  assert (Pm : pm = allocated_placement (fn item) (lowered item) (context item)).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  unfold adjust_ok in Ok. fold rc in Ok. cbn zeta in Ok.
  destruct (locate rc (flight_arg_val x)) as [p|] eqn:X; [|discriminate].
  destruct (locate rc (flight_arg_val y)) as [q|] eqn:Y; [|discriminate].
  destruct (locate rc (Tmp d)) as [out|] eqn:Out; [|discriminate].
  destruct (slot _ (KLower (KTmp d))) as [dest|] eqn:Dst; [|discriminate].
  rewrite !andb_true_iff in Ok. destruct Ok as [[[[[[[[Kd D] Donor] A] B] Sep] Px] Qy] Test].
  assert (Member : In (d,P) (pm_temps pm)) by (rewrite Pm; exact (temp_member _ _ _ D)).
  assert (Low : pm_lower pm d = HSlot dest).
  { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home. fold (kept item d). fold rc. now rewrite Kd,Dst. }
  pose proof (Free d P dest Member (or_intror (conj eq_refl (eq_sym Low)))) as Dest.
  assert (Home : output_home pm rc s u d /\ pm_home pm d <> HSlot dest).
  { unfold output_home. unfold locate in Out. assert (Place : pm_home pm d = match key_pm_loc rc (KTmp d) with
      | Some (PmReg r) => HReg r | Some (PmSlot k) => HSlot k | _ => HGhost d false end).
    { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. fold (kept item d). now rewrite Kd. }
    unfold key_pm_loc in Place. destruct (nm_find d _) as [r|] eqn:Reg.
    - split; [exact (conj Place (saved_destination _ _ _ _ _ _ Ctx Reg))|congruence].
    - destruct (slot _ (KTmp d)) as [off|] eqn:Slot; [|discriminate]. injection Out as <-.
      cbn [option_map] in Place. split; [exists off; split; [reflexivity|exact (conj Place (Free d P off Member (or_introl (eq_sym Place))))]|].
      apply negb_true_iff,Z.eqb_neq in Sep. congruence. }
  destruct Home as [Home Apart]. pose proof Body as R. pose proof Free as F. rewrite Pm in R,F,Reads.
  destruct (lower_trace a c lo l item s st u ge d dest t x y n Bounds R F Reads Donor Dst Dest)
    as (cap & bits & Cap & Origin & Lower).
  destruct (flight_value item c s u st i Bounds R F Reads ge m x p A X) as [Left ValX].
  { intros name Eq. apply Amd64EmitFusion.value_names. apply in_or_app. left. destruct t,x; now left. }
  destruct (flight_value item c s u st i Bounds R F Reads ge m y q B Y) as [Right ValY].
  { intros name Eq. apply Amd64EmitFusion.value_names. apply in_or_app. left. destruct t;
      [right|right|specialize (Unary eq_refl); subst x]; destruct y; now left. }
  rewrite <- Pm in ValX,ValY,Cap,Origin,Lower.
  pose proof (pair_trace md a c l f (lowered item) rc s st u n d bits dest cap t x y p q locals cs b rest j m fuel
    Plan Ctx Bounds Body Home Apart Dest Lower X Y Left Right Px Qy Test) as Run.
  fold lines in Run. destruct lines; [contradiction|]. intros pc _. eapply trace_fragment; [exact NE|exact Run|].
  intros v (mid & last & Change & New & Write & Word & Rep & Map & Private & Same & Slots).
  assert (Path : local_path ge lo [d] l (cursor f last locals cs b rest j m fuel)).
  { rewrite <- Low in Change,New,Apart. refine (adjust_step md ge f st mid last locals cs b locs rest j m fuel d t x y n _ cap
      Skip Member Unique Change New Write Word Apart _).
    unfold pm,lo in ValX,ValY,Cap. destruct t; cbn -[flight_arg_x flight_cap view lo_place read_input];
      rewrite ValX,?ValY,Cap; reflexivity. }
  exists (cursor f last locals cs b rest j m fuel). split; [exact (local_run _ _ _ _ _ Path)|].
  split; [split; [split; [reflexivity|now exists last]|exact Rep]|]. split.
  2: { exists [d]. split; [exact Path|]. split.
       { split; [reflexivity|]. split; [symmetry; exact (skip_declarations _ rest Skip)|].
         intros e Al Away. apply Slots; [|exact Al|].
         - intros ->. apply (Away d P Member). right. now split.
         - intro Eq. apply (Away d P Member). now left. }
       pose proof (eq_trans (Write _ (not_eq_sym Apart)) New) as Result.
       destruct Origin as [[Null Zero]|(src & from & val & InN & Use & Read & Source & Cell & Bits)].
       - split.
         { intros e Al Away. destruct (Z.eq_dec e dest) as [->|Ne].
           - right. now exists d,cap.
           - left. apply Slots; [exact Ne|exact Al|]. intro Eq. exact (Away d P Member (eq_sym Eq)). }
         intros name e k Slot Al Root. change (pm_lower pm name = HSlot e) in Slot.
         change (last (HSlot e) = CCap k) in Root.
         destruct (Z.eq_dec e dest) as [->|Ne]; [right;right;split;congruence|].
         left. split; [intros [->|[]]; congruence|]. apply Slots; congruence.
       - rewrite Bits in Same. eapply copied_slots with (src:=src) (off:=from) (dest:=dest) (cap:=cap);
           [exact InN|exact Use|exact Read|exact Source|exact Cell|exact Member|exact Low|exact Result| |exact Same|exact Slots].
         intros k Bad. pose proof (eq_trans (eq_sym Word) Bad) as Clash. discriminate. }
    split; [reflexivity|]. split; [reflexivity|]. split; [|exact (conj Map (conj eq_refl Private))].
    change (inherits st last). intros h k At Nonnull. destruct (integer_inherits _ _ _ L _ Write Word h k At Nonnull) as [r E].
    destruct (home_dec r (HSlot dest)) as [->|Ne]; [|exists r; now rewrite <- Change].
    destruct Origin as [[Null _]|(src & from & val & _ & _ & _ & _ & Cell & _)]; [congruence|exists (HSlot from); congruence].
Qed.

(** No instruction in the address calculation calls a helper. The
    next cut therefore follows the last move, even when the source
    contains location markers between the two instructions. *)
Theorem run_adjust_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  validated md -> force_pieces (module_code_allocated md) = Some os ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md os a ge allow_locals route (result:=result) fam_adjust.
Proof.
  intros V Built Typed Origins item c l pc u Ok Site Cut Machine Inv.
  destruct (adjustment _ Ok) as (ord & eb & off & idx & d & t & x & y & n & Act & Check & Lines & Unary).
  assert (Empty : resumes os md item = []).
  { apply SelectFused.no_returns. unfold active_lines in Lines. destruct (emitted item); [discriminate|exact Lines]. }
  assert (NE : emitted item <> []) by (unfold active_lines in Lines; destruct (emitted item); discriminate).
  pose proof Site as (X & Fn & List & Match). pose proof Inv as [Ready Outside Origin Path Replay Map Phase _].
  unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os item /\ instruction_at item ord eb off (EPlain idx (PInst (FPlain (adjust d t x y n)))) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|]. now rewrite Empty in R. }
  clear Match. destruct Here as [Start At].
  destruct Phase as [inner fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry State] _|l pc u r z Resume _ _|].
  4: { destruct At as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct At as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,At. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
    destruct At as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & Shape).
    change (source g = [adjust d t x y n]) in Shape. pose proof Aligned as (Name & _ & Body & Ops & _).
    destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
    assert (Next : aligned (lowered item) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md item X List ord b eb (pre ++ [g]) post B E Next)
      as (Cut' & locs & rest & Tail & Skip & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Shape,Tail,Name in Point. cbn [app] in Point. subst pt.
    assert (End : (start os item + List.length (emitted item))%nat =
      (S (List.length (before_block os (index item) (fn item) (lowered item) (context item) ord)) +
       List.length (flat_map (reinst_lines (context item) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    refine (run_position_by w md os a ge allow_locals route item c entry _ _ u (emitted item)
      (after_let (fn item) locals cs (eb_label eb) rest (b_jump b) m fuel) _ Origins Site Inv Pos NE State ltac:(discriminate) _ _ _).
    + unfold emitted. rewrite Act. cbn [reinst_lines rpinst_lines adjust].
      unfold rflight_lines. cbn zeta. destruct (nm_find d _), (shared_lower _ _ _), t, n;
        cbn [adjust_op adjust_args rflight_addr_into];
        repeat first [apply append_stays | apply add_stays | apply sub_stays | apply into_stays
          | apply slot_stays | apply SelectAccessSetup.lower_stays
          | apply ins_stays; [discriminate|] | solve [intros line []]].
    + unfold emitted in NE |- *. rewrite Act in NE |- *.
      refine (adjust_impl md a ge item c entry st locals cs (eb_label eb) locs rest (b_jump b) m fuel d t x y n u
        Plan Ctx Skip _ Check Unary NE _ (Typed _ _ Ready Path)).
      * intros k K. unfold layout_of in K. rewrite allocated_inventory in K.
        apply (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) K).
        apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|].
        apply in_or_app. right. apply in_flat_map. exists (adjust d t x y n). split; [|now left].
        rewrite Body,flat_map_app. apply in_or_app. left. apply in_or_app. right. cbn [flat_map]. rewrite Shape. now left.
      * intros name k slot T H. cbn [layout_of allocated_layout lo_place] in T,H. unfold function_placement in T,H.
        rewrite Plan,Ctx in T,H. exact (slots _ _ _ _ _ _ _ _ State _ _ name k slot Plan Ctx T H).
    + intros j Range. apply (window_interior os md item (start os item) j Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. exact Range.
    + intros dst next j _ [-> [st' ->]] Dest. cbn [destination] in Dest. subst j. rewrite End.
      split; [exact Cut'|]. split; [apply Site'; [reflexivity|now rewrite Name]|].
      split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
  - subst pc. destruct Resume as (other & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md item other Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

Theorem run_adjust {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :
  validated md -> force_pieces (module_code_allocated md) = Some os ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md os a ge allow_locals hs (result:=result) fam_adjust.
Proof. exact (run_adjust_by w md os a ge (FileRun a hs)). Qed.

End CallerMode.

Module AdjustExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "adjust"(P %"p", L %"index") -> (RClass P) {
  @"entry": %"a" = %"p" +p %"index";
            %"b" = %"a" +p #4294967297;
            (Flight (TAtom "c") Sub [FAddress (Tmp (TAtom "b")); FValue (Const 3)] (LowerOf (Tmp (TAtom "b"))));
            (Flight (TAtom "d") Copy [FValue (Tmp (TAtom "index"))] (LowerOf (Tmp (TAtom "c"))));
            (Flight (TAtom "e") Copy [FAddress (Tmp (TAtom "d"))] LowerNone);
            (Flight (TAtom "f") Add [FAddress (Tmp (TAtom "e")); FValue (Const 9)] (LowerOf (Const 0))) => ret %"f"
} }; IFunc ir_fn{ "export" "from_bits"(L %"bits") -> (RClass P) {
  @"entry": (Flight (TAtom "p") Add [FAddress (Const 0); FValue (Tmp (TAtom "bits"))] (LowerOf (Const 0))) => ret %"p"
} }].
End AdjustExample.

Example selected_adjustments : Validate.valid AdjustExample.program = Some true /\
  match force_pieces (module_code_allocated AdjustExample.program) with Some _ => True | None => False end /\
  List.length (filter fam_adjust (items AdjustExample.program)) = 7%nat.
Proof. vm_compute. repeat split. Qed.

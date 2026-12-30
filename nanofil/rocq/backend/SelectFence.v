(** A fence advances the processor by one line without changing the
    registers or memory. The located machine also steps over any source
    locations that the compiler discarded in the same [[block]]. *)

From Stdlib Require Import List String Relations Arith ZArith Lia.
From Nanofil Require Import Syntax Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Fuse Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler Amd64Survives Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectDriver SelectRouting SelectInv SelectCompare SelectALU SelectLayout SelectWindows.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition fence i := match i with
  | Fence | AsmFixed (FxLfence | FxSfence | FxPause) [] [] => true
  | _ => false end.

Definition fam_fence x := match action x with
  | Instruction _ _ _ (EPlain _ (PInst (FPlain i))) => fence i
  | _ => false end.

Lemma fence_source g idx op : fence op = true -> interval g -> chosen g = [EPlain idx (PInst (FPlain op))] ->
  exists lead trail, source g = lead ++ op :: trail /\ prepared_insts lead = [] /\ prepared_insts trail = [].
Proof.
  unfold interval. intros Ok Cover Pick. rewrite Pick in Cover.
  inversion Cover as [|chunk item rest ops Chunk Tail Eq]; subst. inversion Tail; subst.
  rewrite (plain_chunk _ _ _ Chunk),app_nil_r in Eq.
  destruct (split_locations (source g)) as (lead & xs & Src & Skip & Head).
  rewrite Src in Eq. unfold prepared_insts in Eq,Skip. rewrite flat_map_app,Skip in Eq.
  destruct xs as [|i xs]; [discriminate|].
  assert (Step : prepared_insts (i::xs) = prepared_check i :: prepared_insts xs) by (destruct i; try contradiction; reflexivity).
  change ([op] = prepared_insts (i::xs)) in Eq. rewrite Step in Eq. injection Eq as First Last.
  assert (I : i = op).
  { subst op. unfold prepared_check in *. repeat match goal with
    | |- _ = (match ?v with _ => _ end) => destruct v end; try discriminate; reflexivity. }
  subst i. exists lead,xs. split; [exact Src|]. split; [exact Skip|now symmetry].
Qed.

Lemma fence_reach ge lo f st locals cs b lead trail rest j m fuel op :
  fence op = true -> prepared_insts lead = [] -> prepared_insts trail = [] ->
  local_path ge lo [] (cursor f st locals cs b (lead ++ op :: trail ++ rest) j m fuel)
    (cursor f st locals cs b rest j m fuel).
Proof.
  intros Ok Head Tail. eapply rt_trans; [eapply local_locations; exact Head|].
  eapply rt_trans; [|eapply local_locations; exact Tail]. apply rt_step.
  unfold fence in Ok. repeat match type of Ok with (match ?v with _ => _ end) = _ => destruct v end; try discriminate.
  all: split; [|split; [reflexivity|split; [reflexivity|intros n _ []]]].
  all: eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=config_of lo (cursor f st locals cs b (trail ++ rest) j m fuel));
    try apply loses_same; try reflexivity; [apply step_next; reflexivity|apply writes_same].
Qed.

Theorem run_fence_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  force_pieces (module_code_allocated md) = Some os -> linked_preserving_by w md os a ge allow_locals route (result:=result) fam_fence.
Proof.
  intros Built Origins x c l pc u Ok Site Cut Machine Inv. unfold fam_fence in Ok.
  destruct (action x) as [| |ord eb off e| |] eqn:Act; try discriminate.
  destruct e as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate.
  assert (Line : exists op, emitted x = [ins0 op []] /\ op <> "call"%string /\
    uninterrupted (outside_code (output_lines os)) (ins0 op []) = true /\
    file_decode (output_lines os) (ins0 op []) = Some (Extra Mfence)).
  { unfold emitted. rewrite Act. unfold fence in Ok.
    repeat match type of Ok with (match ?v with _ => _ end) = _ => destruct v end; try discriminate.
    all: eexists; split; [reflexivity|split; [discriminate|split; reflexivity]]. }
  destruct Line as (op & Lines & NotCall & Straight & Decode).
  assert (Empty : resumes os md x = []) by (apply no_resumes; rewrite Lines; now constructor).
  pose proof Site as (X & Fn & Listing & Match). pose proof Inv as [_ _ _ _ _ _ Phase _].
  unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off (EPlain idx (PInst (FPlain i))) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|]. now rewrite Empty in R. }
  clear Match. destruct Here as [Start At].
  destruct Phase as [inner fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry State]|l pc u r z Resume _ _|].
  4: { destruct At as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct At as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,At. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
    destruct At as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    pose proof Aligned as (Name & _ & _ & _ & _ & _ & All). apply Forall_app in All as [_ All].
    destruct (fence_source _ _ _ Ok (Forall_inv All) Pick) as (lead & trail & Shape & Head & Last).
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as (Cut' & locs & rest & Tail & Skip & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Shape,Tail,Name,<- app_assoc in Point.
    cbn [app] in Point. rewrite app_assoc in Point. subst pt.
    assert (End : start os x + List.length (emitted x) =
      S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g])))).
    { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    refine (run_position_by w md os a ge allow_locals route x c entry _ _ u (emitted x)
      (after_let (fn x) locals cs (eb_label eb) rest (b_jump b) m fuel) _ Origins Site Inv Pos _ State ltac:(discriminate) _ _ _).
    + rewrite Lines. intros line [<-|[]] v. now apply ordinary_here.
    + rewrite Lines. discriminate.
    + rewrite Lines. intros _ Active postcondition j Placed. cbn [fragment_with].
      split; [eexists; split; [exact Decode|intros; discriminate]|]. intro h.
      rewrite (extra_decoded a h j _ _ u Decode). cbn [extra_step].
      assert (EmptyTail : prepared_insts (trail ++ locs) = []) by
        (unfold prepared_insts in *; now rewrite flat_map_app,Last,Skip).
      pose proof (fence_reach ge (layout_of md) (fn x) st locals cs (eb_label eb) lead (trail ++ locs)
        rest (b_jump b) m fuel i Ok Head EmptyTail) as Path'.
      exists (cursor (fn x) st locals cs (eb_label eb) rest (b_jump b) m fuel). split.
      * exact (local_run _ _ _ _ _ Path').
      * left. split; [reflexivity|]. split.
        -- split; [split; [reflexivity|now exists st]|exact Active].
        -- split; [|exists []; split; [exact Path'|split; [|now apply fixed_slots]]].
           2: { split; [reflexivity|]. split; [|now apply unchanged_words].
                symmetry. unfold pending_locals. cbn [cursor lc_frame lf_at].
                rewrite (skip_declarations _ _ Head). destruct i; try discriminate;
                  exact (skip_declarations _ rest EmptyTail). }
           unfold private_effect. repeat split; try reflexivity. intros home cap Cell _. now exists home.
    + rewrite Lines. cbn [List.length]. intros; lia.
    + intros dst next j _ [-> [st' ->]] Dest. cbn [destination] in Dest. subst j. rewrite End.
      split; [exact Cut'|]. split; [apply Site'; [reflexivity|now rewrite Name]|].
      split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
  - subst pc. destruct Resume as (other & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x other Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

Theorem run_fence {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :
  force_pieces (module_code_allocated md) = Some os -> linked_preserving w md os a ge allow_locals hs (result:=result) fam_fence.
Proof. exact (run_fence_by w md os a ge (FileRun a hs)). Qed.

Import IRNotation.
Local Open Scope Z_scope.
Example selected_fence : let file := [IFunc ir_fn{ "export" "barrier"() -> (RClass W) {
  @"entry": (Fence) => ret #1
} }] in Validate.valid file = Some true /\
  match force_pieces (module_code_allocated file) with Some _ => True | None => False end /\
  existsb fam_fence (items file) = true.
Proof. vm_compute. repeat split. Qed.
End CallerMode.

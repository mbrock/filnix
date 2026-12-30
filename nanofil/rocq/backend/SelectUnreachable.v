(** When the IR reaches an unreachable jump, the processor branches
    to the function's own error [[block]]. The call to filc_error
    stops execution before the invalid opcode that follows it. *)

From Stdlib Require Import List String ZArith Relations Lia Bool.
From Nanofil Require Import Syntax Values Memory Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import SelectRouting Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Located LocatedAllocation SelectRep SelectFile Gimso EmitInst SelectFragment
  Emit Amd64Compiled Amd64StaticUsesLines Amd64Survives Amd64Labels Amd64AuditCompiler Amd64EmitListing
  SelectLayout SelectDriver SelectWindows SelectExternal SelectReport SelectPanic SelectInv SelectStack SelectHomes SelectEdges.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition fam_unreachable x := match action x with
  | Terminator _ eb => match eb_jump eb with
    | EJumpPlain (PJump JUnreachable) => has_unreachable (pl_blocks (lowered x)) && link_ok (context x)
    | _ => false end
  | _ => false end.

Definition error_lines msg loc := [ins "lea" "q" [rip msg;reg "rdi"];
  ins "lea" "q" [rip loc;reg "rsi"]; ins0 "call" [plt "filc_error"]].

Lemma error_run {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc l u msg loc p q md :
  FileCall.admitted md c -> (limit (call_machine c) <= stack u <= stack (call_machine c))%Z ->
  label_pc code "filc_error" = None -> symbol_address rt msg = Some p -> symbol_address rt loc = Some q ->
  lfinal ge lo l Unreachable -> fragment result a c ge lo (fun _ _ _ => False) (error_lines msg loc) pc l u.
Proof.
  intros [table Ready] Range External Msg Loc Final. unfold error_lines. cbn [fragment_with].
  split; [eexists; split; [reflexivity|intros; discriminate]|]. intro h.
  assert (M : forall v j, file_step a h j (ins "lea" "q" [rip msg;reg "rdi"]) v = Some (Go (S j),set_reg S64 RDI p v))
    by (intros; lazy -[symbol_address set_reg]; now rewrite Msg).
  rewrite M. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  split; [eexists; split; [reflexivity|intros; discriminate]|]. intro h'.
  assert (N : forall v j, file_step a h' j (ins "lea" "q" [rip loc;reg "rsi"]) v = Some (Go (S j),set_reg S64 RSI q v))
    by (intros; lazy -[symbol_address set_reg]; now rewrite Loc).
  rewrite N. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  assert (D : file_decode code (ins0 "call" [plt "filc_error"]) = Some (Extra (Report Unreachable))).
  { unfold file_decode. cbn [local_call helper_form ins0 plt]. now rewrite External. }
  split.
  { eexists. split; [exact D|]. intros addr n need Touch. injection Touch as <- <- <-. left.
    eapply return_slot; [exact Ready|].
    change (limit (call_machine c) - 1072 <= stack u <= stack (call_machine c))%Z. lia. }
  intro h''. rewrite (reporter_stop a h'' _ _ _ _ D).
  exists l. split; [apply rt_refl|exact Final].
Qed.

Section File.
Context (md : Syntax.module) (os : list (list (list line))) {rt} (a : addresses rt (output_lines os))
  (Built : force_pieces (module_code_allocated md) = Some os) (Unique : unique_labels (output_lines os) = true).

Lemma handler x : In x (items md) -> has_unreachable (pl_blocks (lowered x)) = true ->
  let rc := context x in let cx := rc_cx rc in let name := cx_name cx in
  let msg := unreachable_message_label name in let loc := origin_label name "n" in
  let lines := rpanic_link rc ++ error_lines msg loc in
  exists pc p q r, label_pc (output_lines os) (special_label cx "unreachable") = Some pc /\
    symbol_address rt msg = Some p /\ symbol_address rt loc = Some q /\ symbol_address rt (origin_label name "c") = Some r /\
    placed_at (output_lines os) pc lines /\ (forall j, pc <= j < pc + List.length lines -> cuts os md j = false).
Proof.
  intros X Has rc cx name msg loc lines.
  destruct (item_facts _ _ X) as (At & Plain & Plan & Ctx & _). apply nth_error_In in At.
  pose proof (linked_tail _ _ _ a _ _ _ Built At Plain Plan Ctx) as Link.
  assert (Both : forall which, In which ["c";"n"] -> exists p, symbol_address rt (origin_label name which) = Some p).
  { intros which W. apply Link. unfold allocated_tail,origins. cbn zeta. rewrite !symbolic_labels_app.
    do 7 (apply in_or_app; right). apply in_or_app. left. apply in_or_app. right.
    destruct W as [<-|[<-|[]]].
    - apply in_or_app. left. right. now left.
    - apply in_or_app. right. apply in_or_app. left. right. now left. }
  destruct (Both "c" (or_introl eq_refl)) as [r C]. destruct (Both "n" (or_intror (or_introl eq_refl))) as [q N].
  assert (Message : exists p, symbol_address rt msg = Some p).
  { apply Link. unfold allocated_tail,unreachable_message. cbn zeta. rewrite Has,!symbolic_labels_app.
    do 8 (apply in_or_app; right). now left. }
  destruct Message as [p M]. destruct (proj1 (tail_listing os md x Built X)) as [post File].
  assert (Split : exists pre rest, allocated_tail (fn x) (lowered x) rc = pre ++ label (special_label cx "unreachable") :: lines ++ rest).
  { unfold allocated_tail,runreachable_block. cbn zeta. rewrite Has, <- !app_assoc.
    match goal with |- exists _ _, (?h ++ ?b ++ ?d ++ ?e ++ _) = _ => exists (h ++ b ++ d ++ e) end.
    eexists. unfold lines,error_lines. rewrite <- !app_assoc. reflexivity. }
  destruct Split as (pre & rest & Split). unfold rc in Split. rewrite Split in File.
  match type of File with _ = ?prefix ++ _ => set (beginning := prefix ++ pre) end.
  rewrite <- (app_assoc pre) in File. rewrite app_assoc in File. fold beginning in File.
  cbn [app] in File. rewrite <- !app_assoc in File.
  exists (S (List.length beginning)),p,q,r. split; [eapply label_pc_at; [exact Unique|exact File]|].
  split; [exact M|]. split; [exact N|]. split; [exact C|]. split.
  - rewrite File. replace (S (List.length beginning)) with (List.length (beginning ++ [label (special_label cx "unreachable")]))
      by (rewrite length_app; cbn [List.length]; lia).
    pose proof (placed_in_piece (beginning ++ [label (special_label cx "unreachable")]) lines (rest ++ post)) as Place.
    rewrite <- app_assoc in Place. exact Place.
  - intros j Range. apply (tail_interior os md x Built X). rewrite Split. unfold beginning in Range.
    rewrite !length_app in Range |- *. cbn [List.length]. rewrite !length_app. lia.
Qed.
End File.

Theorem run_unreachable {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  run_family_by w md os a ge allow_locals mode (result:=result) fam_unreachable.
Proof.
  intros Built Unique x c l pc u Ok (X & Fn & Listing & Match) Cut Machine [Ready _ _ _ _ _ Phase _].
  unfold fam_unreachable in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j end; try discriminate.
  apply andb_true_iff in Ok as [Has Link]. unfold matches in Match. rewrite Act in Match.
  destruct Phase as [inner fr st cs fuel pc u Fr Load Seed _ _|l pc u Control [s State]|l pc u r z Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & _).
    cbn [lc_frame lf_doomed lf_fn lf_at] in Fn,Match,Doom. subst f doom.
    destruct pt as [|name [pred|]|]; try contradiction.
    destruct Match as (-> & b & pre & post & B & E & Aligned & Prefix & Empty & Point).
    injection Point as -> -> ->. pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
    unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
    assert (Same : b_jump b = JUnreachable).
    { destruct (b_jump b); cbn [Abi.lower_jump] in J;
        repeat match type of J with context [match ?q with _ => _ end] => destruct q end; congruence. }
    assert (Locs : prepared_insts (flat_map source post ++ residual b (pre ++ post)) = []).
    { apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
      unfold prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
    destruct (terminator _ _ _ _ _ Listing _ _ _ _ B E Aligned) as (_ & Here & _).
    unfold jump_pc,group_lines,jump_lines in Here. rewrite length_app, <- Body,Name,Jump in Here.
    cbn [List.length] in Here. rewrite Nat.add_succ_r in Here.
    set (rc := context x) in *. set (dst := special_label (rc_cx rc) "unreachable").
    assert (At : nth_error (output_lines os) (start os x) = Some (ins0 "jmp" [sym dst])).
    { unfold start. rewrite Act. pose proof (Here O (ins0 "jmp" [sym dst]) eq_refl) as Hit. now rewrite Nat.add_0_r in Hit. }
    destruct (handler md os a Built Unique x X Has) as (pc & p & q & r & Target & Msg & Loc & Origin & Place & Interior).
    eapply routed_line; [exact At|apply ordinary_here; discriminate|eexists; split; [reflexivity|intros; discriminate]|]. intro h.
    assert (Go : file_step a h (start os x) (ins0 "jmp" [sym dst]) u = Some (Go pc,u)).
    { change (option_map (fun j => (Go j,u)) (label_pc (output_lines os) dst) = Some (Go pc,u)). unfold dst,rc. now rewrite Target. }
    unfold ins0 in Go. rewrite Go.
    pose proof (skip_locations ge (layout_of md) (fn x) st locals cs (b_label b) _ [] (b_jump b) m fuel Locs) as Skip.
    rewrite app_nil_r in Skip. eexists. split; [exact Skip|].
    destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
    pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
    destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc' & P & R & Active).
    cbn [lc_frame lf_fn] in P,R. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-.
    set (lines := rpanic_link (context x) ++ error_lines (unreachable_message_label (cx_name (rc_cx (context x))))
      (origin_label (cx_name (rc_cx (context x))) "n")) in *.
    assert (Nonempty : lines <> []) by (unfold lines; intro Bad; apply app_eq_nil in Bad; destruct Bad as [_ Bad]; discriminate).
    rewrite (Interior pc ltac:(destruct lines; [contradiction|cbn [List.length]; lia])).
    replace false with (match lines with [] => cuts os md pc | _ => false end) by (destruct lines; [contradiction|reflexivity]).
    refine (placed_by mode FileCall.owned result ge (layout_of md) (cuts os md) _ c
      (fun _ _ _ => False) _ _ _ lines pc _ _ (rt_refl _ _ _) Place eq_refl _ _).
    + intros dst' m' v j Path Bad. contradiction.
    + intros j Bounds. apply Interior. lia.
    + apply SelectRun.instruction_fragment_lift.
      { apply Forall_forall. intros line InLine. destruct (In_nth_error _ _ InLine) as [k AtLine].
        pose proof (Place k line AtLine) as Placed. unfold lines in InLine. apply in_app_iff in InLine as [PrefixLine|Error].
        - unfold rpanic_link,slot_load,with_slot in PrefixLine. destruct (rc_framed _); [contradiction|].
          destruct (slot _ _); cbn in PrefixLine; repeat destruct PrefixLine as [<-|PrefixLine]; try contradiction;
            try exact I; intros state; apply (ordinary_here mode); discriminate.
        - destruct Error as [<-|[<-|[<-|[]]]]; intro state; try (apply (ordinary_here mode); discriminate).
          eapply (runtime_here mode); [exact Placed|now apply (runtime_external md _ _ Built)|reflexivity]. }
      eapply link_run; [exact Link|exact (body_frame _ _ _ _ _ Active)|exact Area|now split|exact TLS|exact Origin|].
      intros j v SP _ _ _ _. eapply error_run; [exact (SelectRuntime.ready_file _ _ _ Ready)| |now apply (runtime_external md _ _ Built)|exact Msg|exact Loc|].
      { rewrite SP. eapply SelectReturn.frame_stack with (s:=s); [now split|exact (body_frame _ _ _ _ _ Active)|exact Area]. }
      exists st. split; [apply loses_same|]. rewrite Same. reflexivity.
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _].
    destruct Resume as (other & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x other Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

Import IRNotation.
Example leaf_error : let file := [IFunc ir_fn{ "export" "stop"() -> (RClass W) {
  @"entry": => unreachable
} }] in Validate.valid file = Some true /\
  match force_pieces (module_code_allocated file) with Some _ => True | None => False end /\
  existsb (fun x => fam_unreachable x && negb (rc_framed (context x))) (items file) = true.
Proof. vm_compute. repeat split. Qed.
End CallerMode.

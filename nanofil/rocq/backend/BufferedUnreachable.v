(** An unreachable jump stops the private body and its public adapter
    together. The reporter needs only the space for its return address. *)
From Stdlib Require Import List String ZArith Relations Lia Bool.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import SelectUnreachable.
From Backend Require Import SelectRouting Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Located LocatedAllocation SelectRep SelectFile Gimso EmitInst SelectFragment
  Emit Amd64Compiled Amd64StaticUsesLines Amd64Survives Amd64Labels Amd64AuditCompiler Amd64EmitListing
  SelectLayout SelectDriver SelectWindows SelectExternal SelectReport SelectPanic SelectInv SelectStack SelectHomes SelectEdges.
From Backend Require ProviderLoan PacketTransfer BufferEntry RootUnreachable BufferedOrigin BufferedBase
  BufferedFrame FixedPublic BufferedSegment.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The reporter cannot return to the adapter, so any continuation suffices. *)
Theorem unreachable {how : BufferedOrigin.binding} {E : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  unique_labels (output_lines os) = true -> force_pieces (module_code_allocated md) = Some os ->
  forall x outer inner sites l pc u (rep : function_call -> lconfig -> nat -> machine -> Prop),
  BufferedOrigin.buffered outer = true -> fam_unreachable x = true -> site os md x l pc ->
  BufferedBase.current w md os a how ge sites [] outer inner l pc u ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge (layout_of md) (cuts os md) rep outer false l pc u.
Proof.
  intros Unique Built x outer c sites l pc u rep Test Ok (X & Fn & Listing & Match)
    [Facts _ _ _ _ _ _ Anchor _ Phase _ _ _].
  pose proof (proj1 (FixedPublic.limits _ _ _ _ Facts Test)) as Low.
  refine (ProviderLoan.transfer a route E (BufferedBase.checked E w ge) ge (layout_of md) outer
    (cuts os md) rep (cuts os md) (fun _ H => H) false l pc u _).
  set (mode := ProviderLoan.restricted a route).
  unfold fam_unreachable in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j end; try discriminate.
  apply andb_true_iff in Ok as [Has Link]. unfold matches in Match. rewrite Act in Match.
  destruct Phase as [[_ Phase]|[Resume _]].
  2: { destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _].
       destruct Resume as (other & Y & R & Bound). pose proof (resume_bound os md _ _ R).
       destruct (file_apart os md x other Built X Y) as [->|[A|A]]; unfold finish in *; lia. }
  destruct Phase as [inner fr st cs fuel pc u Fr Load Seed _ _|l pc u Control [s State]|l pc u r z Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & _).
    cbn [lc_frame lf_doomed lf_fn lf_at] in Fn,Match,Doom. subst f doom.
    destruct pt as [|name [pred|]|]; try contradiction.
    destruct Match as (-> & b & pre & post & B & Block & Aligned & Prefix & Empty & Point).
    injection Point as -> -> ->. pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
    unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
    assert (Same : b_jump b = JUnreachable).
    { destruct (b_jump b); cbn [Abi.lower_jump] in J;
        repeat match type of J with context [match ?q with _ => _ end] => destruct q end; congruence. }
    assert (Locs : prepared_insts (flat_map source post ++ residual b (pre ++ post)) = []).
    { apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
      unfold prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
    destruct (terminator _ _ _ _ _ Listing _ _ _ _ B Block Aligned) as (_ & Here & _).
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
    destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (conj High Limit)) as [Within _].
    pose proof (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor) as (_ & _ & Thread & _). rewrite Thread in TLS.
    destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc' & P & R & Active).
    cbn [lc_frame lf_fn] in P,R. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-.
    set (lines := rpanic_link (context x) ++ error_lines (unreachable_message_label (cx_name (rc_cx (context x))))
      (origin_label (cx_name (rc_cx (context x))) "n")) in *.
    assert (Nonempty : lines <> []) by (unfold lines; intro Bad; apply app_eq_nil in Bad; destruct Bad as [_ Bad]; discriminate).
    rewrite (Interior pc ltac:(destruct lines; [contradiction|cbn [List.length]; lia])).
    replace false with (match lines with [] => cuts os md pc | _ => false end) by (destruct lines; [contradiction|reflexivity]).
    refine (placed_by mode FileCall.owned (fun _ => BufferedBase.checked E w ge outer) ge (layout_of md) (cuts os md) _ (PacketTransfer.physical outer)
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
      eapply link_run; [exact Link|exact (body_frame _ _ _ _ _ Active)|exact Area|exact Within|exact TLS|exact Origin|].
      intros j v SP _ _ _ _. eapply RootUnreachable.error_run; [exact Low| |now apply (runtime_external md _ _ Built)|exact Msg|exact Loc|].
      { rewrite SP. eapply SelectReturn.frame_stack with (s:=s); [exact Within|exact (body_frame _ _ _ _ _ Active)|exact Area]. }
      exists st. split; [apply loses_same|]. rewrite Same. reflexivity.
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _].
    destruct Resume as (other & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x other Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

(** The dispatcher accepts the same failure for a fixed or variadic caller. *)
Theorem row {how : BufferedOrigin.binding} {E : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  unique_labels (output_lines os) = true -> force_pieces (module_code_allocated md) = Some os ->
  forall x c inner l pc u, BufferedOrigin.buffered c = true -> fam_unreachable x = true -> site os md x l pc ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a route) [] c inner l pc u ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge) ge (layout_of md) (cuts os md)
    (BufferedBase.either w md os a how E ge route c) c false l pc u.
Proof.
  intros. apply BufferedSegment.provider. eapply unreachable; eassumption.
Qed.

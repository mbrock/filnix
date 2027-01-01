(** A buffered return tells us how the caller receives its results.
    The callee's plan rules out the register continuations, and the
    caller's original instruction supplies both destination names.
    We use the same instruction to identify the saved site on entry. *)
From Stdlib Require Import List Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout EmitObject Emit Regs Fuse Amd64Word Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64Compiled
  Amd64Survives Amd64EmitAllocation Located LocatedAllocation Gimso SelectRep SelectFile
  SelectFragment SelectTerms SelectStack SelectCall SelectInv SelectRouting SelectLayout
  SelectDriver SelectWindows SelectCopy Amd64StaticUsesLines SelectReturn Amd64AuditInterface.
From Backend Require Import SelectLiveness Amd64LoopGuard SelectEdges.
From Backend Require SelectOutermost SelectForwardKeep SelectRetained SelectLocalState SelectSavedEpilogue SelectSavedWindow SelectRun.
From Backend Require LocatedBranch LocatedBindings ResultRow SelectDirect SelectFamilies
  SelectResult SelectImportLane SelectSavedLayout SelectSavedExit SelectSavedSuspend SelectRuntime.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** A saved site keeps the actual source block. Looking up the call
    there lets us use the validator's check of the result classes. *)
Lemma destinations md x g n args rs lf l : validated md -> In (IFunc g) md ->
  buffered_site md x g n args rs lf l -> In P (map snd rs).
Proof.
  intros V G (idx & tag & ch & payload & reads & block & eb & b & pre & group & post & off & _ & X & _ & B & _ &
    Aligned & _ & _ & _ & Found & Lower).
  pose proof (nth_error_In _ _ (proj1 (item_facts _ _ X))) as Member.
  assert (Here : In (Call (CTuple rs) (Global (fn_name g)) args) (b_insts b)).
  { rewrite (proj1 (proj2 (proj2 Aligned))). apply in_or_app. left. apply in_flat_map.
    exists group. split; [apply in_or_app; right; now left|exact Found]. }
  pose proof (proj1 (forallb_forall _ _) (proj1 (proj2 (LocatedBindings.block_checks _ _ _ V Member
    (nth_error_In _ _ B)))) _ Here) as Valid.
  destruct (SelectSavedLayout.shape _ _ _ _ _ _ _ _ _ _ V G Valid Lower) as (d & e & i & j & Eq & Large & _).
  injection Eq as ->. destruct Large as [H|[H|[H|[]]]]; injection H as <- <- _; simpl; auto.
Qed.

(** Only a nested call has a pending result. At a buffered exit the
    ordinary frame determines its shape without a separate check of
    the caller stack at run time. *)
Lemma pending_tuple {rt os} (a : addresses rt (output_lines os)) w md outer base g lf pd cs n :
  validated md -> In (IFunc g) md -> return_protocol (fn_ret g) = Some (Buffer n) ->
  returns_to w md os a outer base g ((lf,pd)::cs) ->
  exists rs, pd = mkPending (CTuple rs) None /\ In P (map snd rs).
Proof.
  intros V G Buf Cont.
  destruct (proj1 (ResultRow.large_result md g n V G) Buf) as (ks & Ty & Large).
  destruct Cont as [Direct|[[_ Adapter]|[Thunk|[Promoted|Saved]]]].
  - destruct Direct as (inner & rc & d & pc & _ & _ & _ & _ & Match & _).
    rewrite Ty in Match. destruct Match as [Eq|[[Eq _]|[Eq _]]]; try discriminate.
    destruct d as [[[x|]|x]|p x|x y]; try discriminate. injection Eq as ->.
    destruct Large as [H|[H|[H|[]]]]; discriminate.
  - destruct Adapter as (inner & rc & d & pc & par & before & ls & _ & _ & _ & _ & _ & _ & Window & _).
    unfold adapter_window in Window. destruct (generic_result _) in Window.
    destruct Window as (_ & _ & res & done & retok & exc & finish & last & _ & _ & Kind & _).
    rewrite Ty in Kind. simpl in Kind. intuition discriminate.
  - destruct Thunk as (inner & rc & d & pc & par & before & ls & e & mid & out & alloc & pop & _ & _ & _ & _ & Eq & _).
    rewrite Ty in Eq. destruct d as [[x|]|x]; discriminate.
  - destruct Promoted as (inner & rc & d & pc & par & before & ls & _ & _ & _ & _ & _ & _ & _ & Window & _).
    unfold promoted_window in Window. destruct (generic_result _) in Window.
    destruct Window as (res & done & retok & exc & finish & last & _ & _ & Kind & _).
    rewrite Ty in Kind. simpl in Kind. intuition discriminate.
  - destruct Saved as (k & _ & c & pc & parent & before & l & x & v & ls & args & rs & _ & _ & _ & _ & _ & _ &
      Fn & Eq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Site).
    exists rs. split; [exact Eq|]. rewrite Fn in Site. exact (destinations _ _ _ _ _ _ _ _ V G Site).
Qed.

(** The allocated jump identifies both the plan block and the two
    operands of the source return. The alignment relates this very
    block to the source, even if another block emits the same words. *)
Lemma body md x b eb groups sent : validated md -> In x (items md) ->
  In eb (allocated_blocks (lowered x)) -> aligned (lowered x) b eb groups ->
  eb_jump eb = EJumpPlain (PReturnBuffer sent) ->
  exists blk n v z, In blk (pl_blocks (lowered x)) /\ pb_jump blk = PReturnBuffer sent /\
    pl_return (lowered x) = Buffer n /\ b_jump b = JRets [v;z] /\
    lower_jump (fn_ret (fn x)) (Buffer n) (b_jump b) = PReturnBuffer sent.
Proof.
  intros V X E (_ & _ & _ & _ & _ & End & _) Jump.
  destruct (item_facts _ _ X) as (Member & _ & Plan & _). apply nth_error_In in Member.
  unfold ending in End. rewrite Jump in End. destruct End as [J _].
  rewrite allocated_blocks_map in E. apply in_map_iff in E as (blk & <- & Block).
  pose proof (LocatedBranch.branch_choice (plan_read_counts_acc (pl_blocks (lowered x)) nm_empty) blk) as Choice.
  rewrite Jump in Choice. assert (Row : pb_jump blk = PReturnBuffer sent) by (inversion Choice; reflexivity).
  destruct (ResultRow.row_in_plan _ _ _ _ _ _ V Member Plan Block Row) as (ks & n & v & z & Ret & Large & Buf & _).
  assert (Ty : pl_ret (lowered x) = fn_ret (fn x)).
  { unfold lower_function in Plan. repeat match type of Plan with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Plan as <-; reflexivity. }
  rewrite Ty,Buf in J. enough (exists a d, b_jump b = JRets [a;d]) as (a & d & Eq)
    by (exists blk,n,a,d; auto 6).
  rewrite Ret in J. destruct (b_jump b) as [?|? ? ?|?|vs| |]; cbn [lower_jump] in J; try discriminate.
  destruct (_ && _)%bool eqn:T in J; [|discriminate]. apply andb_prop in T as [T _].
  apply Z.eqb_eq in T. rewrite !Zlength_correct in T.
  destruct vs as [|a [|d [|]]]; try (destruct Large as [H|[H|[H|[]]]]; injection H as <- <-; cbn in T; lia).
  now exists a,d.
Qed.

(** A buffered terminator cannot return from the outermost call.
    Its public interface would require a register result. We step
    past any trailing source locations before following the saved
    address to the caller's result copies. *)
Theorem nested {rt os} (a : addresses rt (output_lines os)) (mode : routing a)
    (result : FileCall.exit_contract) (outside : OpenIR.effect) w md ge allow outer x l pc u block eb sent hs :
  force_pieces (module_code_allocated md) = Some os -> SelectRuntime.origin_links w rt ->
  site os md x l pc -> action x = Terminator block eb -> eb_jump eb = EJumpPlain (PReturnBuffer sent) ->
  inv_by w md os a ge allow mode outer l pc u ->
  pc = start os x /\ placed_at (output_lines os) pc (emitted x) /\
  exists ret label v z lf rs cs m' t events target next,
    lreachable ge (layout_of md) l ret /\ lf_at (lc_frame ret) = Exec label [] (JRets [v;z]) /\
    lc_callers l = (lf,mkPending (CTuple rs) None)::cs /\ In P (map snd rs) /\
    invalidate_locals (lf_locals (lc_frame l)) (lc_mem l) = Some m' /\
    run_from rt hs (emitted x) 0%Z None u = Some (Returned target,t,events) /\
    line_at a target = Some next /\
    (forall current, SelectSavedEpilogue.path a outer (layout_of md) current (emitted x) u) /\
    run_by mode (OutsideStep:=outside) FileCall.owned result ge (layout_of md) (cuts os md)
      (region_post m' (rep os md (inv_by w md os a ge allow mode))) outer false ret next t.
Proof.
  intros Built Origins (X & Fn & Listed & Match) Act Jump
    [Ready External Origin Path Replay Back Phase Roots Program Live Bank].
  unfold matches in Match. rewrite Act in Match.
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [base Frame] _|l pc u r d Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct l as [[f st locals doom pt] callers m fuel].
    pose proof (proj1 Control) as Doom. cbn [lc_frame lf_fn lf_at lf_doomed] in Match,Fn,Doom.
    subst f doom. destruct pt as [|name [pred|]|]; try contradiction.
    destruct Match as (-> & b & pre & post & B & E & Aligned & _ & Nil & At). injection At as -> -> ->.
    split; [reflexivity|]. split.
    { pose proof Aligned as (Name & _ & _ & Body & _).
      destruct (terminator _ _ _ _ _ Listed _ _ _ _ B E Aligned) as (_ & Here & _).
      unfold jump_pc,group_lines,jump_lines in Here. rewrite length_app, <- Body,Name in Here.
      cbn [List.length] in Here. rewrite Nat.add_succ_r in Here. unfold start,emitted. rewrite Act. exact Here. }
    destruct (body _ _ _ _ _ _ (proj1 Program) X (nth_error_In _ _ E) Aligned Jump)
      as (blk & n & v & z & Block & Row & Buf & Eq & J).
    destruct (item_facts _ _ X) as (G & _ & Plan & Alloc & _). apply nth_error_In in G.
    pose proof (ResultRow.plan_return _ _ _ Plan) as Protocol. rewrite Buf in Protocol.
    destruct callers as [|[lf pd] cs].
    { assert (Entry : call_function outer = fn x) by
        (symmetry; exact (SelectOutermost.entry_function _ _ _ _ Path eq_refl)).
      destruct (SelectRuntime.ready_at _ _ _ Ready) as [[_ (spec & env & Interface & _)] _].
      unfold function_interface in Interface. rewrite Entry,Plan,Buf in Interface. discriminate. }
    destruct (pending_tuple a w md outer base (fn x) lf pd cs n (proj1 Program) G Protocol
      (continuation _ _ _ _ _ _ _ _ Frame)) as (rs & -> & Ptr).
    set (xs := flat_map source post ++ residual b (pre ++ post)) in *.
    assert (Empty : prepared_insts xs = []).
    { pose proof Aligned as (_ & _ & _ & _ & _ & End & Groups).
      unfold ending in End. rewrite Jump in End. destruct End as [_ Tail].
      apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Nil in Groups.
      unfold xs,prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
    rewrite Eq in Path,Replay,Frame,Roots,Control,Live,Bank,J |- *.
    pose proof (local_locations ge (layout_of md) [] (fn x) st locals ((lf,mkPending (CTuple rs) None)::cs)
      (b_label b) xs [] (JRets [v;z]) m fuel Empty) as Strip. rewrite app_nil_r in Strip.
    pose proof Program as (V & Plain & Reads & Env).
    destruct Roots as (K & ro & arr & Kept & Out & Cells & Parents & Pages & Lock).
    destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K ro u V Plain Reads Env Ready Path Strip Cells)
      as [Reached Current].
    pose proof (replay_local _ _ _ _ _ _ _ Program Ready Replay Strip) as Replayed.
    unfold SelectLocalState.live,SelectLocalState.used_to in Live.
    cbn [lc_frame lf_at SelectLocalState.remaining] in Live.
    pose proof (skip_declarations xs [] Empty) as Decl. rewrite app_nil_r in Decl. rewrite Decl in Live.
    destruct (SelectSavedExit.resume a mode result outside w md ge allow outer base (fn x) lf rs cs n u m fuel
      (lowered x) (SelectDriver.context x) blk sent st locals (b_label b) v z hs (SelectEdges.following (lowered x) block)
      Built G Ptr Plan Alloc Buf Block Row J Origins Program Ready External Origin Reached Replayed Back
      ltac:(destruct Control as (D & L & N & _); repeat split; auto; discriminate)
      ltac:(destruct Frame; constructor; assumption)
      ltac:(exists K,ro,arr; split; [destruct Kept; constructor; assumption|];
        split; [exact Out|]; split; [exact Current|]; split; [exact Parents|]; now split) Live Bank)
      as (m' & t & events & target & next & Done).
    eexists. exists (b_label b),v,z,lf,rs,cs,m',t,events,target,next.
    split; [exact (local_run _ _ _ _ _ Strip)|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Ptr|]. unfold emitted. rewrite Act,Jump,<- (proj1 Aligned). exact Done.
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _].
    now elim (SelectFamilies.fresh_cut md os Built x X).
Qed.

(** ## The return address lies inside the call item *)

(** The processor can reach a cut before the caller has copied its
    results. At that cut we supply the proof of the suffix itself.
    The next ordinary cut then has the usual located invariant. *)
Section Return.
Context {rt os} (a : addresses rt (output_lines os)) (mode : routing a)
    (result : FileCall.exit_contract) (outside : OpenIR.effect) (w : SelectRuntime.world)
    (md : Syntax.module) (ge : genv) (allow : bool).
Let lo := layout_of md.
Let state := rep os md (inv_by w md os a ge allow mode).
Let run := run_by mode (OutsideStep:=outside) FileCall.owned result ge lo (cuts os md).

Theorem progress outer x l pc u block eb sent :
  force_pieces (module_code_allocated md) = Some os -> SelectRuntime.origin_links w rt ->
  site os md x l pc -> action x = Terminator block eb -> eb_jump eb = EJumpPlain (PReturnBuffer sent) ->
  inv_by w md os a ge allow mode outer l pc u ->
  placed_at (output_lines os) pc (emitted x) /\ emitted x <> [] /\ stays_on mode (emitted x) /\
  (forall j, pc < j < pc + List.length (emitted x) -> cuts os md j = false) /\
  fragment result a outer ge lo (fun dst ret t => exists next m', dst = Some (Resume next) /\
    invalidate_locals (lf_locals (lc_frame l)) (lc_mem l) = Some m' /\
    run (region_post m' state) outer false ret next t) (emitted x) pc l u.
Proof.
  intros Built Origins Site Act Jump Inv.
  destruct (nested a mode result outside w md ge allow outer x l pc u block eb sent (fun _ _ => false)
    Built Origins Site Act Jump Inv) as (-> & Here & ret & label & v & z & lf & rs & cs & m' & t & events & target & next &
      Strip & _ & _ & _ & Pop & Run & Address & Path & Continue).
  specialize (Path l). pose proof (SelectSavedEpilogue.quiet a outer lo l mode md _ _ eq_refl Path) as Quiet.
  split; [exact Here|]. split; [intro Nil; rewrite Nil in Run; discriminate|].
  split; [intros i I; exact (proj2 (proj1 (Forall_forall _ _) Quiet i I))|].
  split.
  - intros j J. apply (SelectSavedWindow.interior a mode md x [] (emitted x) Built (proj1 Site) eq_refl Quiet j).
    unfold finish. cbn [List.length]. lia.
  - refine (SelectSavedEpilogue.replay a outer lo l ge _ _ _ Path _ _ _ _ _ _ _ _ Run Address Strip _).
    exists next,m'. auto.
Qed.

Definition boundary c l pc u := state c l pc u \/ run state c false l pc u.

(** A saved suffix ends at the ordinary invariant. It cannot defer
    the same obligation again, since its proof mentions only state. *)
Lemma lift c l pc u : run state c false l pc u -> run boundary c false l pc u.
Proof.
  intro More. apply as_tree in More. apply as_tree.
  exact (SelectRun.carry_path a outside outside _ _ _ _ _ _ _ _ _ _ l _ _ _ _
    (fun _ _ _ _ _ e => e) (fun _ _ _ _ e => or_introl e) (fun _ _ _ _ _ e => e) More (rt_refl _ _ _)).
Qed.

Lemma advance c l pc u : (state c l pc u -> run boundary c false l pc u) ->
  boundary c l pc u -> run boundary c false l pc u.
Proof. intros Ordinary [Here|More]; [now apply Ordinary|now apply lift]. Qed.

Theorem routed outer x l pc u block eb sent :
  force_pieces (module_code_allocated md) = Some os -> SelectRuntime.origin_links w rt ->
  site os md x l pc -> action x = Terminator block eb -> eb_jump eb = EJumpPlain (PReturnBuffer sent) ->
  inv_by w md os a ge allow mode outer l pc u -> run boundary outer false l pc u.
Proof.
  intros Built Origins Site Act Jump Inv.
  destruct (progress _ _ _ _ _ _ _ _ Built Origins Site Act Jump Inv) as (Here & Nonempty & Local & Interior & Steps).
  replace false with (match emitted x with [] => cuts os md pc | _ => false end) by
    (destruct (emitted x); [contradiction|reflexivity]).
  refine (placed_local mode outer ge lo (cuts os md) boundary _ _ l _ _ _ _ _ Local (rt_refl _ _ _) Here eq_refl Interior Steps).
  intros dst ret t j _ (next & m' & -> & _ & More) Target. change (j = next) in Target. subst j.
  apply forget_regions_from in More. destruct (cuts os md next).
  - apply local_leaf. now right.
  - now apply lift.
Qed.
End Return.

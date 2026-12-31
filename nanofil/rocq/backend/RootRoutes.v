(** A branch may poll after the comparison but before the next cut.
    The comparison uses the private stack. We keep the public execution
    at each jump so that the [[poll]] can call the runtime. *)
From Stdlib Require Import String List Bool Relations ZArith Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64Labels Amd64File Located Gimso SelectRep SelectFile SelectDriver SelectCompare SelectJump SelectGoto RegsProof Amd64AllocatedHome.
From Backend Require Import SelectRouting.
From Backend Require Import SelectRoutes SelectFragment SelectSpill.
From Backend Require BufferEntry PacketTransfer.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The physical call has no incoming stack arguments. Every permission
    it uses therefore survives when we restore the adapter's buffer. *)
Lemma permit {rt code} (a : addresses rt code) lo c l u line :
  permitted FileCall.owned a lo (PacketTransfer.physical c) l u line ->
  permitted BufferEntry.owned a lo c l u line.
Proof.
  intros (o & Decode & Allow). exists o. split; [exact Decode|].
  intros p n r Touch. destruct (Allow p n r Touch) as [[S|[T|[(_ & i & Bad & _)|Rest]]]|Other];
    [left; now left|left; right; now left|contradiction|left; right; right; now right|now right].
Qed.
Section Moves.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (inv : function_call -> lconfig -> nat -> machine -> Prop) (c : function_call) (l : lconfig).
Context {result : FileCall.exit_contract}.
Let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut inv c false l.

(** Each register move preserves the public stack and the buffer. *)
Lemma move_lines_by lines pc u s last : forallb move_ok lines = true -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  tracks s u -> pm_exec_lines (fun _ => 0) s lines = Some last ->
  (forall v, unchanged u v -> tracks last v -> run (pc + List.length lines)%nat v) -> run pc u.
Proof.
  revert pc u s. induction lines as [|line tail IH]; intros pc u s Check Here Interior Agree Exec End.
  - injection Exec as <-. rewrite Nat.add_0_r in End. apply End; [repeat split|exact Agree].
  - cbn [forallb] in Check. apply andb_true_iff in Check as [Ok Rest].
    destruct (move_agrees a line Ok) as (effect & [Safe Step] & Track).
    cbn [pm_exec_lines] in Exec. destruct (pm_exec_line _ _ _) as [next|] eqn:E; [|discriminate].
    destruct (Track s u next Agree E) as [Same New].
    pose proof (Here O _ eq_refl) as At. rewrite Nat.add_0_r in At.
    destruct line as [| |op suf args|]; try discriminate. eapply routed_line; [exact At|apply ordinary_here; intro Eq; subst op; destruct suf, args as [|x [|y [|z rest]]]; try discriminate; destruct y; discriminate|apply permit,Safe|].
    intro h. rewrite (proj1 (Step h pc u)). exists l. split; [apply rt_refl|].
    cbn [List.length] in Interior,End. rewrite (Interior (S pc) ltac:(lia)).
    eapply IH; [exact Rest| |intros; apply Interior; lia|exact New|exact Exec|].
    + intros k line Pos. rewrite Nat.add_succ_l, <- Nat.add_succ_r. exact (Here (S k) _ Pos).
    + intros v More Final. rewrite Nat.add_succ_r in End. apply End; [|exact Final].
      unfold unchanged in *. intuition congruence.
Qed.

(** The scheduler's simultaneous assignment reads every source from
    the original snapshot, even when two registers trade values. *)
Theorem parallel_moves_by ms lines pc u : checked_moves ms lines = true -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, unchanged u v -> (forall r, get_reg S64 (home_register r) v =
    simul_pmoves (fun _ => 0) (pm_mach_env (snapshot u)) ms (PmReg r)) ->
    run (pc + List.length lines)%nat v) -> run pc u.
Proof.
  unfold checked_moves. rewrite !andb_true_iff. intros [[Ok Check] Eq] Here Interior End.
  apply same_moves_eq in Eq. subst lines. pose proof (independent_wf _ u Ok) as Wf.
  destruct (compile_pmoves_sound (fun _ => 0) _ _ Wf) as (last & Exec & _ & Simul).
  eapply move_lines_by; [exact Check|exact Here|exact Interior| |exact Exec|].
  - intros [r| |]; reflexivity.
  - intros v Same Final. apply End; [exact Same|]. intro r. rewrite <- (Simul (PmReg r) ltac:(discriminate)).
    symmetry. exact (Final (PrHReg r)).
Qed.
End Moves.
Local Open Scope nat_scope.
Section Routes.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (inv : function_call -> lconfig -> nat -> machine -> Prop) (c : function_call) (l : lconfig).
Context {result : FileCall.exit_contract}.
Let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut inv c.

(** A [[poll]] on the chosen arm can call the runtime. We extend the
    machine execution through the conditional jump so that the helper
    sees a reachable call even when the jump skips the other arm. *)
Definition onward_by pc u := reaches mode c pc u ->
  exists next, lreachable ge lo l next /\ run (cut pc) next pc u.

(** The flags decide whether execution continues at the label or at the next line. *)
Lemma jump_flags_by pc u cc suffix name dst : cond_code cc = Some suffix ->
  nth_error code pc = Some (ins0 ("j" ++ suffix)%string [sym name]) -> label_pc code name = Some dst ->
  reaches mode c pc u -> onward_by (if condition_holds (test_for cc) (flags u) then dst else S pc) u -> run false l pc u.
Proof.
  intros Code At Label Reach Next. eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
  - exists (Basic (Jump (Some (test_for cc)) name)). split.
    + destruct cc; try discriminate; injection Code as <-; reflexivity.
    + intros p n need Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h.
    assert (Step : file_step a h pc (ins0 ("j" ++ suffix)%string [sym name]) u =
      option_map (fun j => (Go j,u)) (resume_pc code (S pc)
        (if condition_holds (test_for cc) (flags u) then Some name else None))).
    { destruct cc; try discriminate; injection Code as <-; reflexivity. }
    unfold ins0 in Step. destruct (condition_holds _ _); [unfold resume_pc in Step; rewrite Label in Step|];
      rewrite Step; apply Next; (eapply reach_step; [exact Reach|exact At|apply ordinary_here; discriminate|exact Step]).
Qed.

(** The fallthrough arm starts immediately after the conditional jump. *)
Lemma conditional_by pc u cc suffix name dst tail : cond_code cc = Some suffix ->
  placed_at code pc (jump_if cc name ++ tail) -> label_pc code name = Some dst -> reaches mode c pc u ->
  (placed_at code (S pc) tail -> onward_by (if condition_holds (test_for cc) (flags u) then dst else S pc) u) ->
  run false l pc u.
Proof.
  intros Code Here Label Reach Next. unfold jump_if in Here. rewrite Code in Here.
  destruct (placed_cons _ _ _ _ Here) as [At Rest]. exact (jump_flags_by pc u cc suffix name dst Code At Label Reach (Next Rest)).
Qed.

(** A direct jump can finish the located edge on the conditional
    instruction itself. Otherwise the arm starts inside the window
    and ends with a jump or with the next block's label. *)
Definition arm_by base stop u moves name dst fall :=
  label_pc code name = Some dst /\
  (moves = [] -> onward_by dst u) /\
  forall pc (skip : bool), base < pc -> (skip = true -> fall = true) ->
    placed_at code pc (moves ++ if skip then [] else [ins0 "jmp" [sym name]]) ->
    (if skip then pc + List.length moves = stop else pc + List.length moves < stop) -> onward_by pc u.

(** The emitter can invert the condition to avoid a jump. When both
    arms have moves, a local label separates their schedules. *)
Lemma route_by pc u rc b next t f cc suffix jt jf :
  let yes := redge_moves rc b t "t" in let no := redge_moves rc b f "f" in
  let lines := rselected_branch rc cc t f b next in let stop := pc + List.length lines in
  reaches mode c pc u -> unique_labels code = true -> cond_code cc = Some suffix -> placed_at code pc lines ->
  label_pc code (edge_name rc t) = Some jt -> label_pc code (edge_name rc f) = Some jf ->
  (condition_holds (test_for cc) (flags u) = true -> arm_by pc stop u yes (edge_name rc t) jt (to_next t next)) ->
  (condition_holds (test_for cc) (flags u) = false -> arm_by pc stop u no (edge_name rc f) jf (to_next f next)) ->
  run false l pc u.
Proof.
  intros yes no lines stop Reach Unique Code Here T F TrueArm FalseArm.
  assert (Neg : exists s, cond_code (negated cc) = Some s /\
    condition_holds (test_for (negated cc)) (flags u) = negb (condition_holds (test_for cc) (flags u))).
  { destruct cc; try discriminate; eexists; split; try reflexivity; cbn [negated test_for condition_holds]; now rewrite negb_involutive. }
  destruct Neg as (s & N & Flip).
  assert (Len : forall q r name tail, cond_code q = Some r -> List.length (jump_if q name ++ tail) = S (List.length tail)).
  { intros q r name tail C. unfold jump_if. rewrite C. reflexivity. }
  unfold stop,lines,rselected_branch in Here,TrueArm,FalseArm. fold yes no in Here,TrueArm,FalseArm.
  fold (edge_name rc t) (edge_name rc f) in Here,TrueArm,FalseArm.
  destruct yes as [|y ys], no as [|z zs].
  - destruct (to_next t next) eqn:Fall; cbn [andb] in Here,TrueArm,FalseArm.
    + rewrite <- (app_nil_r (jump_if _ _)) in Here. eapply conditional_by; [exact N|exact Here|exact F|exact Reach|].
      intros Rest. rewrite Flip. destruct (condition_holds _ _) eqn:H.
      * destruct (TrueArm eq_refl) as (_ & _ & Path). apply (Path (S pc) true); [lia|auto|exact Rest|].
        unfold jump_if. rewrite N. cbn [List.length]. lia.
      * exact (proj1 (proj2 (FalseArm eq_refl)) eq_refl).
    + eapply conditional_by; [exact Code|exact Here|exact T|exact Reach|]. intros Rest. destruct (condition_holds _ _).
      * exact (proj1 (proj2 (TrueArm eq_refl)) eq_refl).
      * destruct (FalseArm eq_refl) as (_ & _ & Path). rewrite (Len _ _ _ _ Code) in Path.
        destruct (to_next f next); [apply (Path (S pc) true)|apply (Path (S pc) false)];
          try discriminate; try reflexivity; try exact Rest; cbn [List.length app]; lia.
  - rewrite andb_false_r in Here,TrueArm,FalseArm. cbn [andb] in Here,TrueArm,FalseArm.
    eapply conditional_by; [exact Code|exact Here|exact T|exact Reach|]. intros Rest. destruct (condition_holds _ _).
    + exact (proj1 (proj2 (TrueArm eq_refl)) eq_refl).
    + destruct (FalseArm eq_refl) as (_ & _ & Path). rewrite (Len _ _ _ _ Code) in Path.
      destruct (to_next f next); [apply (Path (S pc) true)|apply (Path (S pc) false)];
        try discriminate; try reflexivity; try exact Rest; try (rewrite app_nil_r; exact Rest); rewrite ?length_app; cbn [List.length]; lia.
  - rewrite andb_false_r in Here,TrueArm,FalseArm. cbn [andb] in Here,TrueArm,FalseArm.
    eapply conditional_by; [exact N|exact Here|exact F|exact Reach|]. intros Rest. rewrite Flip. destruct (condition_holds _ _).
    + destruct (TrueArm eq_refl) as (_ & _ & Path). rewrite (Len _ _ _ _ N) in Path.
      destruct (to_next t next); [apply (Path (S pc) true)|apply (Path (S pc) false)];
        try discriminate; try reflexivity; try exact Rest; try (rewrite app_nil_r; exact Rest); rewrite ?length_app; cbn [List.length]; lia.
    + exact (proj1 (proj2 (FalseArm eq_refl)) eq_refl).
  - rewrite !andb_false_r in Here,TrueArm,FalseArm. cbn [andb] in Here,TrueArm,FalseArm.
    unfold jump_if in Here. rewrite N in Here. destruct (placed_cons _ _ _ _ Here) as [At Rest].
    destruct (placed_split _ _ _ _ Rest) as [Moves Tail].
    destruct (placed_cons _ _ _ _ Tail) as [Jump More]. destruct (placed_cons _ _ _ _ More) as [Label Last].
    eapply jump_flags_by; [exact N|exact At|exact (local_target _ _ _ Unique Label)|exact Reach|].
    rewrite Flip. destruct (condition_holds _ _).
    + destruct (TrueArm eq_refl) as (_ & _ & Path). rewrite (Len _ _ _ _ N) in Path.
      apply (Path (S pc) false); [lia|discriminate| |rewrite length_app; cbn [List.length app]; lia].
      intros k op Pos. destruct (Nat.lt_ge_cases k (List.length (y::ys))) as [Lt|Ge].
      * apply Moves. now rewrite nth_error_app1 in Pos.
      * rewrite nth_error_app2 in Pos by lia. destruct (k - List.length (y::ys)) eqn:E; [|destruct n; discriminate].
        injection Pos as <-. now replace k with (List.length (y::ys)) by lia.
    + destruct (FalseArm eq_refl) as (_ & _ & Path). rewrite (Len _ _ _ _ N) in Path.
      cbn [negb]. destruct (to_next f next); [apply (Path _ true)|apply (Path _ false)];
        try discriminate; try reflexivity; try exact Last; try (rewrite app_nil_r; exact Last); rewrite ?length_app; cbn [List.length app]; lia.
Qed.

(** The last move can fall through a label or reach a jump that
    skips the other arm. Neither path changes the values that the
    moves just wrote. *)
Lemma scheduled_arm_by base stop u moves name dst fall (post : machine -> Prop) :
  label_pc code name = Some dst ->
  (forall j, base < j < stop -> cut j = false) ->
  (fall = true -> cut stop = false /\ nth_error code stop = Some (label name) /\ dst = S stop) ->
  (moves = [] -> post u) ->
  (forall pc, placed_at code pc moves -> (forall j, pc < j <= pc + List.length moves -> cut j = false) ->
    (forall v, post v -> run false l (pc + List.length moves) v) -> run false l pc u) ->
  (forall v, post v -> exists next, lreachable ge lo l next /\ run (cut dst) next dst v) ->
  arm_by base stop u moves name dst fall.
Proof.
  intros Label Inside Fall Empty Moves End. split; [exact Label|]. split.
  - intros Nil _. now apply End,Empty.
  - intros pc skip Start Taken Here Range _. destruct (placed_split _ _ _ _ Here) as [Placed Tail].
    assert (Open : forall j, pc <= j <= pc + List.length moves -> cut j = false).
    { intros j Bound. destruct skip; [|apply Inside; lia]. destruct (Nat.eq_dec j stop) as [->|Ne];
        [exact (proj1 (Fall (Taken eq_refl)))|apply Inside; lia]. }
    exists l. split; [apply rt_refl|]. rewrite (Open pc ltac:(lia)).
    eapply (Moves pc Placed); [intros; apply Open; lia|].
    intros v Done. specialize (End v Done). clear Done. destruct skip.
    + destruct (Fall (Taken eq_refl)) as (_ & At & ->). rewrite Range. destruct End as (next & Path & Done).
      eapply routed_label; eassumption.
    + destruct (placed_cons _ _ _ _ Tail) as [At _]. eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
      * exists (Basic (Amd64AuditDecode.Jump None name)). split; [reflexivity|].
        intros p n need Touch. rewrite file_attempted_basic in Touch. discriminate.
      * intro h. assert (Step : file_step a h (pc + List.length moves) (ins0 "jmp" [sym name]) v = Some (Go dst,v)).
        { change (option_map (fun j => (Go j,v)) (label_pc code name) = Some (Go dst,v)). now rewrite Label. }
        unfold ins0 in Step. rewrite Step. exact End.
Qed.

(** When the condition jumps directly to a block, its schedule is
    empty. The scheduler theorem still describes the simultaneous
    assignment, including moves it removed as redundant. *)
Lemma move_arm_by base stop u moves name dst fall ms :
  label_pc code name = Some dst -> checked_moves ms moves = true ->
  (forall j, base < j < stop -> cut j = false) ->
  (fall = true -> cut stop = false /\ nth_error code stop = Some (label name) /\ dst = S stop) ->
  (forall v, unchanged u v -> (forall r, get_reg S64 (home_register r) v =
    simul_pmoves (fun _ => 0%Z) (pm_mach_env (snapshot u)) ms (PmReg r)) ->
    exists next, lreachable ge lo l next /\ run (cut dst) next dst v) ->
  arm_by base stop u moves name dst fall.
Proof.
  intros Label Check Inside Fall End.
  refine (scheduled_arm_by base stop u moves name dst fall (fun v => unchanged u v /\
    forall r, get_reg S64 (home_register r) v = simul_pmoves (fun _ => 0%Z) (pm_mach_env (snapshot u)) ms (PmReg r))
    Label Inside Fall _ _ _).
  - intro Empty. unfold checked_moves in Check. rewrite !andb_true_iff in Check.
    destruct Check as [[Ok _] Same]. apply same_moves_eq in Same.
    destruct (compile_pmoves_sound (fun _ => 0%Z) _ _ (independent_wf ms u Ok)) as (last & Exec & _ & Sim).
    rewrite <- Same,Empty in Exec. injection Exec as <-. split; [now repeat split|].
    intro r. rewrite <- (Sim (PmReg r) ltac:(discriminate)). reflexivity.
  - intros pc Here InsideMoves Next. eapply parallel_moves_by; [exact Check|exact Here|exact InsideMoves|]. intros. now apply Next.
  - intros v [Same Sim]. now apply End.
Qed.
End Routes.

(** The last instruction in a comparison can advance the IR past
    several bindings. We carry machine reachability to the branch. *)
Lemma finish_trace_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut inv c l pc u lines post :
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut inv c in
  stays_on mode lines ->
  lines <> [] -> trace a (PacketTransfer.physical c) lo l lines u post -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, post v -> (reaches mode c pc u -> reaches mode c (pc + List.length lines)%nat v) ->
    exists next, lreachable ge lo l next /\ run false next (pc + List.length lines)%nat v) -> run false l pc u.
Proof.
  intros run. revert pc u. induction lines as [|[| |op suf args|] lines IH]; intros pc u Local Nonempty Exec Here Open End; try contradiction.
  destruct (placed_cons _ _ _ _ Here) as [At More]. destruct Exec as [Access Step].
  eapply routed_line; [exact At|exact (Local _ (or_introl eq_refl) u)|apply permit; exact Access|]. intro h. destruct (Step h pc) as (v & Next & Rest).
  rewrite Next. cbn [List.length] in Open,End. rewrite (Open (S pc) ltac:(lia)).
  destruct lines as [|op' lines].
  - cbn [List.length] in End. rewrite Nat.add_1_r in End. apply End; [exact Rest|]. intro Start. eapply reach_step; [eassumption|eassumption|exact (Local _ (or_introl eq_refl) u)|eassumption].
  - exists l. split; [apply rt_refl|]. apply (IH _ _ (fun x H => Local x (or_intror H)) ltac:(discriminate) Rest More); [intros; apply Open; lia|].
    rewrite Nat.add_succ_r in End. intros last Done Reach. apply End; [exact Done|].
    intro Start. apply Reach. eapply reach_step; [eassumption|eassumption|exact (Local _ (or_introl eq_refl) u)|eassumption].
Qed.

(** An empty schedule already puts the machine at the poll test. *)
Lemma run_trace_from_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut inv c l pc u lines post :
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut inv c in
  stays_on mode lines ->
  trace a (PacketTransfer.physical c) lo l lines u post -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, post v -> (reaches mode c pc u -> reaches mode c (pc + List.length lines)%nat v) ->
    run false l (pc + List.length lines)%nat v) -> run false l pc u.
Proof.
  intros run Local Trace Here Open End. destruct lines; [rewrite Nat.add_0_r in End; apply End; auto|].
  eapply finish_trace_by; [exact Local| |exact Trace|exact Here|exact Open|]; [discriminate|].
  intros v Done Reach. exists l. split; [apply rt_refl|exact (End v Done Reach)].
Qed.

(** A plain jump needs only the values that the moves wrote. *)
Lemma run_trace_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut inv c l pc u lines post :
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut inv c in
  stays_on mode lines ->
  trace a (PacketTransfer.physical c) lo l lines u post -> placed_at code pc lines ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, post v -> run false l (pc + List.length lines)%nat v) -> run false l pc u.
Proof.
  intros run Local Trace Here Open End. eapply run_trace_from_by; [exact Local|exact Trace|exact Here|exact Open|].
  intros v Done _. exact (End v Done).
Qed.

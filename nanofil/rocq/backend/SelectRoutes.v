(** A conditional branch can send either arm through a sequence of
    [[phi]] moves. When both arms need moves, the first jump names
    a local label inside the terminator. We locate that label and
    give the selected arm just the lines that it executes. *)

From Stdlib Require Import String List Bool Relations ZArith Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64Labels Amd64File Located Gimso SelectRep SelectFile SelectDriver SelectCompare SelectJump SelectGoto RegsProof Amd64AllocatedHome.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma placed_cons code pc op lines : placed_at code pc (op :: lines) ->
  nth_error code pc = Some op /\ placed_at code (S pc) lines.
Proof.
  intro Here. split.
  - specialize (Here 0 op eq_refl). now rewrite Nat.add_0_r in Here.
  - intros k l At. rewrite Nat.add_succ_l, <- Nat.add_succ_r. exact (Here (S k) l At).
Qed.

Lemma placed_split code pc left right : placed_at code pc (left ++ right) ->
  placed_at code pc left /\ placed_at code (pc + List.length left) right.
Proof.
  intro Here. split; intros k op At.
  - apply Here. rewrite nth_error_app1; [exact At|apply nth_error_Some; congruence].
  - rewrite <- Nat.add_assoc. apply Here. rewrite nth_error_app2 by lia. now rewrite Nat.add_sub_swap,Nat.sub_diag by lia.
Qed.

(** When a sequence ends with a call, its successor is the line
    the processor selects on return, even if a label shares its address. *)
Lemma placed_return {rt code} (a : addresses rt code) pc lines :
  placed_at code pc lines -> pc + List.length lines < List.length code ->
  (exists prefix suf args, lines = prefix ++ [Ins "call" suf args]) ->
  line_at a (address_of a (pc + List.length lines)) = Some (pc + List.length lines).
Proof.
  intros Here Bound (prefix & suf & args & ->).
  destruct (placed_split _ _ _ _ Here) as [_ Tail]. destruct (placed_cons _ _ _ _ Tail) as [At _].
  rewrite length_app in Bound |- *. cbn [List.length] in Bound |- *.
  rewrite Nat.add_1_r,Nat.add_succ_r in Bound |- *. exact (Amd64File.returns_to _ _ a _ _ _ At Bound).
Qed.

Lemma local_target code pc name : unique_labels code = true -> nth_error code pc = Some (label name) ->
  label_pc code name = Some (S pc).
Proof.
  intros Unique At. apply nth_error_split in At as (pre & post & File & <-). eapply label_pc_at; eassumption.
Qed.

Section Routes.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (inv : function_call -> lconfig -> nat -> machine -> Prop) (c : function_call) (l : lconfig).
Context {result : FileCall.exit_contract}.
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut inv c.

(** A [[poll]] on the chosen arm can call the runtime. We extend the
    machine execution through the conditional jump so that the helper
    sees a reachable call even when the jump skips the other arm. *)
Definition onward_by pc u := reaches mode c pc u ->
  exists next, lreachable ge lo l next /\ run (cut pc) next pc u.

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

(** In a single file every instruction follows the file machine.
    We use its schedule and its original reachability test. *)
Definition onward {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut inv c l {result : FileCall.exit_contract} :=
  @onward_by OutsideStep rt code a (FileRun a hs) ge lo cut inv c l result.
Definition jump_flags {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut inv c l {result : FileCall.exit_contract} :=
  @jump_flags_by OutsideStep rt code a (FileRun a hs) ge lo cut inv c l result.
Definition conditional {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut inv c l {result : FileCall.exit_contract} :=
  @conditional_by OutsideStep rt code a (FileRun a hs) ge lo cut inv c l result.
Definition arm {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut inv c l {result : FileCall.exit_contract} :=
  @arm_by OutsideStep rt code a (FileRun a hs) ge lo cut inv c l result.
Definition route {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut inv c l {result : FileCall.exit_contract} :=
  @route_by OutsideStep rt code a (FileRun a hs) ge lo cut inv c l result.
Definition scheduled_arm {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut inv c l {result : FileCall.exit_contract} :=
  @scheduled_arm_by OutsideStep rt code a (FileRun a hs) ge lo cut inv c l result.
Definition move_arm {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut inv c l {result : FileCall.exit_contract} :=
  @move_arm_by OutsideStep rt code a (FileRun a hs) ge lo cut inv c l result.

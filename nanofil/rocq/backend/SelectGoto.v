(** Swapping two registers takes care. Copying the first into the
    second destroys a value we still need. We show that the machine
    instructions on a jump give each [[phi]] the value its source
    held before any copies began. *)

From Stdlib Require Import List String ZArith Relations Bool Lia.
From Nanofil Require Import Semantics.
From Backend Require Import Asm Plan Layout Emit Regs RegsProof Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64AuditDecode Amd64AllocatedHome Amd64File Located Gimso SelectRep SelectFile SelectMoves SelectCompare.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition physical r := match r with
  | PrHReg q => home_register q | PrRax => RAX | PrRcx => RCX end.

Definition spelling half r := match r with
  | PrHReg q => hreg_at q half | PrRax => reg_name "a" half | PrRcx => reg_name "c" half end.

Definition read_id half name := match pm_reg_id_at half name with
  | Some r => String.eqb name (spelling half r) | None => false end.

Definition move_ok l := match l with
  | Ins op (Some suf) [src;OReg d] =>
    let half := String.eqb suf "l" in
    String.eqb op "mov" && (half || String.eqb suf "q") && read_id half d &&
      match src with
      | OReg s => read_id half s
      | OImm (ELit (LInt n)) => immediate_fits (width half) n
      | _ => false end
  | _ => false end.

(** The scheduler reads RCX when it breaks a cycle. RAX can carry
    scratch data, but neither scratch register can hold a phi result. *)
Definition snapshot u := mkPmMach (fun r => get_reg S64 (home_register r) u)
  (get_reg S64 RCX u) (get_reg S64 RAX u)
  (fun off => read_at S64 (bytes u) (get_reg S64 RBP u - off)).

Definition tracks s u := forall r, pm_get_reg s r = get_reg S64 (physical r) u.

Definition unchanged u v := bytes v = bytes u /\ mapped v = mapped u /\
  get_reg S64 RBP v = get_reg S64 RBP u /\ stack v = stack u.

Lemma update_tracks s u r half x : tracks s u ->
  let v := set_reg (width half) (physical r) (wrap (width half) x) u in
  unchanged u v /\ tracks (pm_set_reg s r (wrap (width half) x)) v.
Proof.
  intros Agree v. unfold v. rewrite zero_upper. split.
  - unfold unchanged,stack. rewrite !get_set_reg_other by (destruct r as [q| |]; try destruct q; discriminate).
    repeat split; reflexivity.
  - intro q. destruct (gpr_eqb (physical q) (physical r)) eqn:Same.
    + assert (Eq : q = r) by (destruct q as [p| |],r as [t| |]; try destruct p; try destruct t; congruence || discriminate || reflexivity).
      subst q. rewrite get_set_reg_same by easy. rewrite wrap_wider by (destruct half; cbn; lia).
      destruct r as [p| |]; try destruct p; reflexivity.
    + rewrite get_set_reg_other by (intro Eq; rewrite Eq,gpr_eqb_refl in Same; discriminate).
      rewrite <- Agree. destruct q as [p| |],r as [t| |]; try destruct p; try destruct t; discriminate || reflexivity.
Qed.

Lemma read_spelling half name : read_id half name = true -> exists r, name = spelling half r.
Proof.
  unfold read_id. destruct (pm_reg_id_at half name) as [r|]; [|discriminate].
  intro Eq. exists r. now apply String.eqb_eq.
Qed.

Lemma parse_spelling half r : pm_reg_id_at half (spelling half r) = Some r.
Proof. destruct r; [apply pm_reg_id_hreg_at|apply pm_reg_id_rcx|apply pm_reg_id_rax]. Qed.

(** Both machines truncate the source to the operand width. A 32-bit
    write then clears the upper half of the destination register. *)
Lemma move_agrees {rt code} (a : addresses rt code) line : move_ok line = true ->
  exists effect, register_line a line (fun _ => effect) /\
    (forall s u s', tracks s u -> pm_exec_line (fun _ => 0) s line = Some s' ->
      unchanged u (effect u) /\ tracks s' (effect u)).
Proof.
  destruct line as [| |op [suf|] [|src [|[|d| | | | | | | | | |] [|]]]|]; try discriminate.
  unfold move_ok. set (half := String.eqb suf "l"). rewrite !andb_true_iff. intros [[[Op Size] Dst] Src].
  apply String.eqb_eq in Op. subst op.
  assert (Suffix : suf = class_suffix half).
  { unfold half in *. destruct (String.eqb suf "l") eqn:E; [now apply String.eqb_eq|apply String.eqb_eq; exact Size]. }
  destruct (read_spelling _ _ Dst) as [dest ->]. rewrite Suffix.
  destruct src as [[[n|]|]|name| | | | | | | | | | ]; try discriminate.
  2: { destruct (read_spelling _ _ Src) as [from ->].
    exists (fun u => set_reg (width half) (physical dest) (get_reg (width half) (physical from) u) u). split.
    + apply ordinary_register with (i:=IMov (width half) (SReg (physical from)) (physical dest)); try reflexivity.
      destruct half,from as [p| |],dest as [q| |]; try destruct p; try destruct q; reflexivity.
    + intros s u s' Agree Run.
      assert (Step : s' = pm_set_reg s dest (wrap (width half) (pm_get_reg s from))).
      { assert (Eval : pm_exec_line (fun _ => 0) s (Ins "mov" (Some (class_suffix half))
                  [OReg (spelling half from); OReg (spelling half dest)]) =
                match option_map (fun id => wrap (width half) (pm_get_reg s id))
                        (pm_reg_id_at half (spelling half from)) with
                | Some x => option_map (fun id => pm_set_reg s id x) (pm_reg_id_at half (spelling half dest))
                | None => None end) by (destruct half; reflexivity).
        rewrite Eval, !parse_spelling in Run. now injection Run. }
      rewrite Step, Agree. unfold get_reg. rewrite wrap_narrower by (destruct half; cbn; lia).
      apply update_tracks. exact Agree. }
  - exists (fun u => set_reg (width half) (physical dest) (wrap (width half) n) u). split.
    + apply ordinary_register with (i:=IMov (width half) (SImm n) (physical dest)); try reflexivity.
      destruct half,dest as [q| |]; try destruct q; unfold width in Src; lazy -[immediate_fits]; now rewrite Src.
    + intros s u s' Agree Run.
      assert (Step : s' = pm_set_reg s dest (wrap (width half) n)).
      { assert (Eval : pm_exec_line (fun _ => 0) s (Ins "mov" (Some (class_suffix half))
                  [OImm (ELit (LInt n)); OReg (spelling half dest)]) =
                  option_map (fun id => pm_set_reg s id (wrap (width half) n))
                  (pm_reg_id_at half (spelling half dest))) by (destruct half; reflexivity).
        rewrite Eval, parse_spelling in Run. now injection Run. }
      rewrite Step. now apply update_tracks.
Qed.

(** The scheduler can omit a self-copy when the source is already
    zero-extended. We cannot assume that for a W home. We check
    the emitted instructions against a schedule that makes no such
    assumption and reject a mismatch. *)
Fixpoint independent ms := match ms with
  | [] => true
  | m :: rest => match pmv_dst m,pmv_src m with
    | PmReg _,PsConst _ => true
    | PmReg _,PsLoc (PmReg _) => negb (pmv_src_w m)
    | _,_ => false end && negb (existsb (fun q => pm_loc_eqb (pmv_dst m) (pmv_dst q)) rest) && independent rest
  end.

Lemma independent_wf ms u : independent ms = true -> pmove_list_wf (snapshot u) ms.
Proof.
  assert (Canon : pm_mach_canonical (snapshot u)).
  { intros [r|d|]; [apply get_reg_range|apply read_at_range|apply get_reg_range]. }
  induction ms as [|[half flag dst src] rest IH]; [intros; repeat split; auto; try constructor; apply Canon|].
  cbn [independent pmv_dst pmv_src pmv_src_w]. rewrite !andb_true_iff,negb_true_iff.
  intros [[OK Fresh] More]. destruct (IH More) as (_ & Unique & Spare & Valid).
  split; [exact Canon|]. split.
  - constructor; [|exact Unique]. intro Bad. apply in_map_iff in Bad as (q & Eq & Member).
    assert (Hit : existsb (fun q => pm_loc_eqb dst (pmv_dst q)) rest = true).
    { apply existsb_exists. exists q. split; [exact Member|]. apply pm_loc_eqb_spec. now symmetry. }
    congruence.
  - destruct dst as [rd|off|],src as [[r|d|]|n|g]; try discriminate;
      cbn [loc_read_in_pmoves pmv_src pm_loc_eqb]; split; try assumption; constructor; try assumption.
    all: unfold pmove_wf; cbn [pmv_dst pmv_src pmv_src_w]; split; [discriminate|destruct flag; discriminate || auto].
Qed.

Fixpoint same_moves (xs ys : list line) := match xs,ys with
  | [],[] => true
  | Ins op (Some suf) [src;OReg d] :: xs', Ins op' (Some suf') [src';OReg d'] :: ys' =>
      String.eqb op op' && String.eqb suf suf' && String.eqb d d' &&
      match src,src' with
      | OReg r,OReg s => String.eqb r s
      | OImm (ELit (LInt n)),OImm (ELit (LInt k)) => Z.eqb n k
      | _,_ => false end && same_moves xs' ys'
  | _,_ => false end.

Lemma same_moves_eq xs ys : same_moves xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros ys; [destruct ys; discriminate || reflexivity|].
  destruct x as [| |op [suf|] [|src [|[|d| | | | | | | | | |] [|]]]|]; try discriminate.
  destruct ys as [|y ys]; [discriminate|].
  destruct y as [| |op' [suf'|] [|src' [|[|d'| | | | | | | | | |] [|]]]|]; try discriminate.
  cbn [same_moves]. rewrite !andb_true_iff,!String.eqb_eq. intros [[[[-> ->] ->] Src] Tail].
  rewrite (IH _ Tail). destruct src as [[[n|]|]|r| | | | | | | | | | ],src' as [[[z'|]|]|r'| | | | | | | | | | ];
    try discriminate; [apply Z.eqb_eq in Src|apply String.eqb_eq in Src]; now subst.
Qed.

Definition checked_moves ms lines := independent ms && forallb move_ok lines && same_moves lines (compile_pmoves ms).

(** The located step waits until the jump or the fallthrough label.
    The intermediate registers may hold only part of a permutation. *)
Section Moves.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout)
  (cut : nat -> bool) (inv : function_call -> lconfig -> nat -> machine -> Prop) (c : function_call) (l : lconfig).
Context {result : FileCall.exit_contract}.
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut inv c false l.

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
    destruct line as [| |op suf args|]; try discriminate. eapply routed_line; [exact At|apply ordinary_here; intro Eq; subst op; destruct suf, args as [|x [|y [|z rest]]]; try discriminate; destruct y; discriminate|apply Safe|].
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

(** The inputs can have nonzero high bits. The cycle save copies
    the full register, and each destination reads only its low word. *)
Example swap_words :
  let moves := fun flag => [mkPMove true flag (PmReg HR10) (PsLoc (PmReg HR11));
    mkPMove true flag (PmReg HR11) (PsLoc (PmReg HR10))] in
  let lines := compile_pmoves (moves true) in
  let initial := mkPmMach (fun r => if hreg_eqb r HR10 then 4294967299 else 8589934597) 0 0 (fun _ => 0) in
  checked_moves (moves false) lines = true /\
  match pm_exec_lines (fun _ => 0) initial lines with
  | Some last => pm_hreg last HR10 = 5 /\ pm_hreg last HR11 = 3
  | None => False end.
Proof. vm_compute. auto. Qed.

(** In a single file every instruction follows the file machine.
    We use its schedule and its original reachability test. *)
Definition move_lines {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut inv c l {result : FileCall.exit_contract} :=
  @move_lines_by OutsideStep rt code a (FileRun a hs) ge lo cut inv c l result.
Definition parallel_moves {OutsideStep : OpenIR.effect} {rt code} (a : addresses rt code) hs ge lo cut inv c l {result : FileCall.exit_contract} :=
  @parallel_moves_by OutsideStep rt code a (FileRun a hs) ge lo cut inv c l result.

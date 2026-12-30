(** A wide constant needs a scratch register. Subtraction also saves
    its right operand there if loading the left would overwrite it.
    Neither sequence changes a live [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect Amd64AllocatedHome
  Amd64StaticUsesLines Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectDriver SelectInv SelectLet SelectCompare SelectALU SelectSpill
  SelectScratch SelectMemoryALU Fuse Amd64Compiled Amd64AuditCompiler.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition commutative t := match t with Calc Minus | Calc Opposite => false | _ => true end.
Definition swapped rc half t x y dst p := commutative t && check_rhs rc half t y x dst p &&
  (if same_lines (core rc half t x y dst) (core rc half t y x dst) then true else false).

Definition via_count rc half t x y dst (early : bool) :=
  let left := rload_into rc x half (target_full dst) (target_low dst) in
  let right := rload rc y (int_class half) "c" in
  let args := [reg (reg_name "c" half);reg (if half then target_low dst else target_full dst)] in
  (if early then right ++ left else left ++ right) ++ [ending t half dst args].

Definition staged rc half t x y dst p q := swapped rc half t x y dst p ||
  (match t with Calc Opposite => false | _ =>
     if same_lines (core rc half t x y dst) (via_count rc half t x y dst true) then true
     else match q with
     | Literal _ => if same_lines (core rc half t x y dst) (via_count rc half t x y dst false) then true else false
     | _ => false end end).
Definition fam_staged := let_family (spill_ok staged).

Lemma staged_cases rc half t x y dst p q : staged rc half t x y dst p q = true ->
  (commutative t = true /\ check_rhs rc half t y x dst p = true /\ core rc half t x y dst = core rc half t y x dst) \/
  (t <> Calc Opposite /\ exists early, (early = true \/ exists n, q = Literal n) /\
    core rc half t x y dst = via_count rc half t x y dst early).
Proof.
  unfold staged,swapped. rewrite orb_true_iff. intros [Swap|Stage].
  - left. repeat rewrite andb_true_iff in Swap. destruct (same_lines _ _); intuition discriminate.
  - right. split; [intros ->; discriminate|].
    destruct (same_lines _ (via_count _ _ _ _ _ _ true)) in Stage; [exists true; auto|].
    destruct q; try (destruct t as [|[]]; discriminate).
    destruct (same_lines _ _) in Stage; [exists false; eauto|destruct t as [|[]]; discriminate].
Qed.

Lemma count_finish {rt code} (a : addresses rt code) c lo l half t dst u v x y :
  t <> Calc Opposite -> unchanged u v (target_reg dst) -> get_reg (width half) (target_reg dst) v = x ->
  get_reg (width half) RCX v = y -> wrap (width half) x = x -> wrap (width half) y = y ->
  trace a c lo l [ending t half dst [reg (reg_name "c" half);reg (if half then target_low dst else target_full dst)]]
    v (delivered u (target_reg dst) (result_of t (width half) x y)).
Proof.
  intros Binary Keep <- <- X Y. set (z := width half). set (r := target_reg dst).
  eapply last_step with (i:=arithmetic t z (SReg RCX) r).
  - unfold r,z. destruct t as [|[]]; try contradiction; destruct dst as [g|]; try destruct g; destruct half; split; reflexivity.
  - destruct t as [|[]]; intros; discriminate.
  - intro h. assert (Step : exists eff, Amd64Step.step h (arithmetic t z (SReg RCX) r) v = Amd64Step.Next
      (set_flags h eff (set_reg z r (result_of t z (get_reg z r v) (get_reg z RCX v)) v))).
    { destruct t; [eexists; reflexivity|apply final_step]. }
    destruct Step as [eff Step]. eexists. split; [exact Step|].
    pose proof (delivered_flags half r v u h eff (result_of t z (get_reg z r v) (get_reg z RCX v)) Keep) as Done.
    fold z in Done. now rewrite (result_range _ _ _ _ X Y) in Done.
Qed.

(** The processor may load the right operand first or last. We show
    that the arithmetic instruction sees both original values before
    a later comparison can reuse RCX. *)
Lemma staged_trace {rt code} (a : addresses rt code) c lo l rc half t x y dst p q u :
  locate rc x = Some p -> locate rc y = Some q ->
  allowed rc c (lc_mem l) u (width half) p -> allowed rc c (lc_mem l) u (width half) q ->
  staged rc half t x y dst p q = true ->
  trace a c lo l (core rc half t x y dst) u (delivered u (target_reg dst)
    (result_of t (width half) (read_input (width half) p u) (read_input (width half) q u))).
Proof.
  intros X Y Left Right Check.
  destruct (staged_cases _ _ _ _ _ _ _ _ Check) as [(Comm & Swap & ->)|(Binary & early & When & ->)].
    + assert (Eq : forall z i j, result_of t z i j = result_of t z j i).
      { intros. destruct t as [|[]]; try discriminate; cbn [result_of answer];
          [now rewrite Z.add_comm|apply Z.land_comm|apply Z.lor_comm|apply Z.lxor_comm|now rewrite Z.mul_comm]. }
      rewrite Eq. eapply spill_trace; [exact Y|exact X|intros ->; discriminate|exact Right|exact Left|exact Swap].
    + assert (Ne : target_reg dst <> RCX) by (destruct dst as [r|]; [destruct r|]; discriminate).
      assert (Scratch : forall v i r, observed r -> get_reg S64 r (set_reg S64 RCX i v) = get_reg S64 r v).
      { intros v i r Obs. apply get_set_reg_other. destruct Obs as [->|[->|[g ->]]]; try discriminate. destruct g; discriminate. }
      unfold via_count. destruct early; rewrite <- app_assoc.
      * pose proof (stage_operand a c lo l rc y q half "c" RCX u Y Right (or_intror (conj eq_refl eq_refl))) as Save.
        eapply trace_app with (mid:=eq (set_reg S64 RCX (read_input (width half) q u) u));
          [eapply trace_move; [exact Save|reflexivity]|]. intros v <-.
        destruct (after_stage rc c (lc_mem l) u (width half) p RCX (read_input (width half) q u)
          (or_intror eq_refl) Left) as [Access Same].
        eapply trace_app; [exact (load_first a c lo l rc x p half dst _ X Access)|].
        intros v [(B & M & O) [Value Other]]. apply count_finish; try apply input_range; [exact Binary| |now rewrite Value,Same|].
        -- split; [exact B|]. split; [exact M|]. intros r Obs Diff. rewrite O by assumption. now apply Scratch.
        -- rewrite Other by congruence. now rewrite get_set_reg_same,input_range by (destruct half; cbn; lia).
      * destruct When as [Bad|[n ->]]; [discriminate|].
        eapply trace_app; [exact (load_first a c lo l rc x p half dst u X Left)|]. intros v [(B & M & O) [Value _]].
        eapply trace_app with (mid:=eq (set_reg S64 RCX (read_input (width half) (Literal n) v) v));
          [eapply trace_move; [exact (stage_operand a c lo l rc y (Literal n) half "c" RCX v Y I
          (or_intror (conj eq_refl eq_refl)))|reflexivity]|]. intros mid <-.
        apply count_finish; try apply input_range; [exact Binary| |now rewrite get_set_reg_other by assumption|].
        -- split; [exact B|]. split; [exact M|]. intros r Obs Diff. rewrite Scratch by assumption. now apply O.
        -- now rewrite get_set_reg_same,input_range by (destruct half; cbn; lia).
Qed.

Theorem run_staged_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_staged.
Proof.
  apply (run_arithmetic_by w md outputs a ge route staged).
  - intros rc half t x y dst p q Check.
    destruct (staged_cases _ _ _ _ _ _ _ _ Check) as [(_ & Swap & ->)|(_ & early & _ & ->)].
    + exact (spill_form _ _ _ _ _ _ _ _ Swap).
    + unfold via_count. split; [intro E; apply app_eq_nil in E; discriminate (proj2 E)|].
      apply Forall_app. split; [|destruct t as [|[]]; repeat constructor].
      destruct early; apply Forall_app; split; try apply stage_form.
      all: unfold rload_into,load_const_reg,with_slot; destruct x; repeat match goal with
        | |- context [if ?b then _ else _] => destruct b
        | |- context [match nm_find ?n ?m with _ => _ end] => destruct (nm_find n m)
        | |- context [match slot ?cx ?key with _ => _ end] => destruct (slot cx key)
        end; repeat constructor.
  - intros c lo l rc half t x y dst p q u X Y _. exact (staged_trace a c lo l rc half t x y dst p q u X Y).
Qed.

Theorem run_staged {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_staged.
Proof. exact (run_staged_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module StagedExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "wide"(L %"x") -> (RClass L) {
  @"entry": %"a" : L = And %"x", #4294967295;
            %"b" : L = Add %"a", #4294967296;
            %"c" : L = Sub %"b", #4294967301;
            %"d" : L = Mul %"c", #4294967303 => ret %"d"
} }].
End StagedExample.

Example selected_wide : Validate.valid StagedExample.program = Some true /\
  match force_pieces (module_code_allocated StagedExample.program) with Some _ => True | None => False end /\
  List.length (filter fam_staged (items StagedExample.program)) = 4%nat.
Proof. vm_compute. repeat split. Qed.

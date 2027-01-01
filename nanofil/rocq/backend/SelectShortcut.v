(** Adding or subtracting zero sometimes emits just a move. A product
    of two literals instead loads the second literal and multiplies it
    in place. We check the actual lines so neither shortcut can hide
    a missing instruction or an access to a [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect Amd64AllocatedHome
  Amd64StaticUsesLines Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectDriver SelectInv SelectLet SelectCompare SelectALU SelectSpill
  SelectArith SelectMemoryALU Fuse Amd64Compiled Amd64AuditCompiler Amd64EmitEffective.
From Backend Require RegsProof SelectThree SelectStaged SelectScratch.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition copy_line half dst r := ins "mov" (class_suffix half) [reg (hreg_at r half);reg (destination dst half)].
Definition shortcut rc half t x y dst p q :=
  let move r n := (wrap (width half) n =? 0) &&
    (if same_lines (core rc half t x y dst) [copy_line half dst r] then true else false) in
  match t,p,q with
  | (Plus | Calc Minus),FromReg r,Literal n | Plus,Literal n,FromReg r => move r n
  | Calc Product,Literal n,Literal _ =>
      match integer_immediate half n with
      | Some iv => let d := reg (destination dst half) in
          if same_lines (core rc half t x y dst)
            (rload_into rc y half (target_full dst) (target_low dst) ++ [ending t half dst [imm iv;d;d]])
          then true else false
      | None => false end
  | _,_,_ => false end.

(** A standalone binding can reuse the right operand's register. An
    immediate add then needs no initial move, even when a word result
    narrows a long input. A wide literal can go through RCX instead. *)
Definition inplace_add rc half t x y dst p q := match t,p,q,dst with
  | Plus,Literal n,FromReg r,Some d => hreg_eqb r d &&
      match integer_immediate half n with
      | Some iv => if same_lines (core rc half t x y dst)
          [ins "add" (class_suffix half) [imm iv;reg (hreg_at d half)]] then true else false
      | None => false end
  | _,_,_,_ => false end.

Definition reverse_count rc half t x y dst p := match p with
  | Literal _ => SelectStaged.commutative t &&
      (if same_lines (core rc half t x y dst) (core rc half t y x dst) then true else false) &&
      (if same_lines (core rc half t y x dst) (SelectStaged.via_count rc half t y x dst false) then true else false)
  | _ => false end.

Definition binding rc half t x y dst p q := shortcut rc half t x y dst p q ||
  inplace_add rc half t x y dst p q || reverse_count rc half t x y dst p.
Definition fam_shortcut := let_family (spill_ok binding).

Lemma copy_trace {rt code} (a : addresses rt code) c lo l half dst r u :
  trace a c lo l [copy_line half dst r] u
    (delivered u (target_reg dst) (get_reg (width half) (home_register r) u)).
Proof.
  set (z := width half). set (d := target_reg dst).
  eapply trace_move with (v:=set_reg z d (get_reg z (home_register r) u) u).
  - eapply decoded_move with (i:=IMov z (SReg (home_register r)) d);
      [auto|unfold z,d; destruct dst as [s|]; [destruct s|]; destruct half,r; reflexivity|intros; discriminate|reflexivity].
  - split; [split; [reflexivity|]; split; [reflexivity|]; intros; now apply get_set_reg_other|].
    unfold z,get_reg. rewrite zero_upper,regs_set_reg_64,!wrap_wider by (destruct half; cbn; lia). reflexivity.
Qed.

(** A fused comparison keeps the result in RAX. A standalone binding
    can choose another destination and write the result back later. *)
Lemma shortcut_trace {rt code} (a : addresses rt code) c lo l rc half t x y dst p q u :
  locate rc y = Some q -> allowed rc c (lc_mem l) u (width half) q ->
  shortcut rc half t x y dst p q = true ->
  trace a c lo l (core rc half t x y dst) u (delivered u (target_reg dst)
    (result_of t (width half) (read_input (width half) p u) (read_input (width half) q u))).
Proof.
    intros Y Right Check. unfold shortcut in Check.
    destruct t as [|[]],p as [r|off|n],q as [s|addr|m]; try discriminate.
    all: try (apply andb_true_iff in Check as [Zero Check]; apply Z.eqb_eq in Zero;
      destruct (same_lines _ _) as [Eq|]; try discriminate; rewrite Eq; cbn [result_of answer read_input];
      rewrite Zero,?Z.add_0_r,?Z.add_0_l,?Z.sub_0_r; unfold get_reg; rewrite wrap_wrap; apply copy_trace).
    destruct (integer_immediate half n) as [iv|] eqn:Imm; [|discriminate].
    destruct (same_lines _ _) as [Eq|]; [|discriminate]. rewrite Eq.
    eapply trace_app; [exact (load_first a c lo l rc y (Literal m) half dst u Y Right)|].
    intros v [Keep [Value _]]. set (z := width half) in *. set (d := target_reg dst) in *.
    eapply last_step with (i:=IMulImm z iv d d).
    + pose proof (displacement_fits half _ (selected_displacement _ _ _ Imm)) as Fit.
      split; [reflexivity|]. unfold z,d. destruct dst as [s|]; [destruct s|]; destruct half;
        unfold alu_size in Fit; lazy -[immediate_fits]; now rewrite Fit.
    + intros; discriminate.
    + intro h. cbn [Amd64Step.step]. rewrite Value.
      set (prod := signed_at z (read_input z (Literal m) u) * signed_at z iv).
      exists (set_flags h (imul_flags z prod) (set_reg z d prod v)). split; [destruct half; reflexivity|].
      match goal with |- delivered _ _ _ (set_flags _ ?eff (set_reg _ _ ?x _)) =>
        pose proof (delivered_flags half d v u h eff x Keep) as Done end.
      assert (Same : wrap z iv = wrap z n) by (destruct half; exact (RegsProof.imm32_congruent _ _ _ Imm)).
      fold z in Done. unfold prod in Done. rewrite product_bits,Z.mul_comm in Done. cbn [result_of answer read_input].
      rewrite <- Same. unfold wrap at 1 2. rewrite Z.mul_mod_idemp_l by (pose proof (size_modulus_pos z); lia). exact Done.
Qed.

Lemma binding_form code rc half t x y dst p q : binding rc half t x y dst p q = true ->
  core rc half t x y dst <> [] /\
  Forall (fun line => uninterrupted (outside_code code) line = true) (core rc half t x y dst).
Proof.
  unfold binding. rewrite !orb_true_iff. intros [[Check|Check]|Check].
  - unfold shortcut in Check.
    destruct t as [|[]],p,q; try discriminate;
      try (apply andb_true_iff in Check as [_ Check]);
      try (destruct (integer_immediate _ _) in Check; try discriminate);
      destruct (same_lines _ _) as [Eq|]; try discriminate; rewrite Eq; try (split; [discriminate|repeat constructor]).
    split; [intro E; apply app_eq_nil in E; discriminate (proj2 E)|].
    apply Forall_app. split; [|repeat constructor].
    unfold rload_into,load_const_reg,with_slot; destruct y; repeat match goal with
      | |- context [if ?b then _ else _] => destruct b
      | |- context [match nm_find ?n ?m with _ => _ end] => destruct (nm_find n m)
      | |- context [match slot ?cx ?key with _ => _ end] => destruct (slot cx key)
      end; repeat constructor.
  - unfold inplace_add in Check. destruct t,p,q,dst; try discriminate.
    apply andb_true_iff in Check as [_ Check]. destruct (integer_immediate _ _); [|discriminate].
    destruct (same_lines _ _) as [->|]; [split; [discriminate|repeat constructor]|discriminate].
  - unfold reverse_count in Check. destruct p; try discriminate. rewrite !andb_true_iff in Check.
    destruct Check as [[Comm Eq] Lines]. destruct (same_lines _ _) as [E|]; [|discriminate].
    destruct (same_lines _ _) as [F|]; [|discriminate]. rewrite E,F. unfold SelectStaged.via_count.
    split; [intro H; apply app_eq_nil in H; discriminate (proj2 H)|].
    apply Forall_app. split; [|destruct t as [|[]]; repeat constructor].
    apply Forall_app. split; [|apply SelectScratch.stage_form].
    unfold rload_into,load_const_reg,with_slot; destruct y; repeat match goal with
      | |- context [if ?b then _ else _] => destruct b
      | |- context [match nm_find ?n ?m with _ => _ end] => destruct (nm_find n m)
      | |- context [match slot ?cx ?key with _ => _ end] => destruct (slot cx key)
      end; repeat constructor.
Qed.

Lemma binding_trace {rt code} (a : addresses rt code) c lo l rc half t x y dst p q u :
  locate rc x = Some p -> locate rc y = Some q -> (t = Calc Opposite -> y = Const 0) ->
  allowed rc c (lc_mem l) u (width half) p -> allowed rc c (lc_mem l) u (width half) q ->
  binding rc half t x y dst p q = true ->
  trace a c lo l (core rc half t x y dst) u (delivered u (target_reg dst)
    (result_of t (width half) (read_input (width half) p u) (read_input (width half) q u))).
Proof.
  intros X Y _ Left Right. unfold binding. rewrite !orb_true_iff. intros [[Check|Check]|Check].
  - exact (shortcut_trace a c lo l rc half t x y dst p q u Y Right Check).
  - unfold inplace_add in Check. destruct t,p as [rp|off|n],q as [r|addr|m],dst as [d|]; try discriminate.
    apply andb_true_iff in Check as [Same Check]. apply RegsProof.hreg_eqb_spec in Same. subst r.
    destruct (integer_immediate half n) as [iv|] eqn:I; [|discriminate].
    destruct (same_lines _ _) as [Eq|]; [|discriminate]. rewrite Eq.
    assert (Bits : wrap (width half) iv = wrap (width half) n) by (destruct half; exact (RegsProof.imm32_congruent _ _ _ I)).
    cbn [result_of read_input]. rewrite Z.add_comm, <- Bits.
    apply (SelectThree.sum_trace a c lo l half (Some d) d (SImm iv)). apply inplace.
    pose proof (displacement_fits half _ (selected_displacement _ _ _ I)) as Fit.
    destruct half,d; unfold alu_size in Fit; lazy -[immediate_fits]; now rewrite Fit.
  - unfold reverse_count in Check. destruct p as [| |n]; try discriminate. rewrite !andb_true_iff in Check.
    destruct Check as [[Comm Eq] Lines]. destruct (same_lines _ _) as [E|]; [|discriminate]. rewrite E.
    assert (Swap : forall z i j, result_of t z i j = result_of t z j i).
    { intros. destruct t as [|[]]; try discriminate; cbn [result_of answer];
        [now rewrite Z.add_comm|apply Z.land_comm|apply Z.lor_comm|apply Z.lxor_comm|now rewrite Z.mul_comm]. }
    rewrite Swap. apply (SelectStaged.staged_trace a c lo l rc half t y x dst q (Literal n) u Y X Right Left).
    unfold SelectStaged.staged. apply orb_true_iff. right. destruct t as [|[]]; try discriminate;
      (destruct (same_lines _ (SelectStaged.via_count _ _ _ _ _ _ true)); [reflexivity|exact Lines]).
Qed.

Theorem run_shortcut_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_shortcut.
Proof.
  exact (run_arithmetic_by w md outputs a ge route binding (binding_form _) (binding_trace a)).
Qed.

Theorem run_shortcut {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_shortcut.
Proof. exact (run_shortcut_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module ShortcutExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "shortcut"(L %"x") -> (RClass L) {
  @"entry": %"a" : L = Add #0, %"x";
            %"b" : L = Mul #3, #4294967297;
            %"c" : L = Sub %"a", #0;
            %"d" : L = Xor %"a", %"b";
            %"e" : L = Add %"c", %"d";
            %"f" : L = Add %"e", %"x" => ret %"f"
} }].
End ShortcutExample.

Example shortcuts_selected : Validate.valid ShortcutExample.program = Some true /\
  match force_pieces (module_code_allocated ShortcutExample.program) with Some _ => True | None => False end /\
  List.length (filter fam_shortcut (items ShortcutExample.program)) = 3%nat.
Proof. vm_compute. repeat split. Qed.

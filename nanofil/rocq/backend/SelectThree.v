(** The emitter can put a sum, difference or product straight into a
    third register. An address calculation needs no [[capability]], but
    a multiply that reads a spill needs permission for that slot. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect Amd64AllocatedHome
  Amd64StaticUsesLines Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectDriver SelectInv SelectLet SelectCompare SelectALU SelectSpill
  SelectArith SelectMemoryALU Fuse Amd64Compiled Amd64AuditCompiler Amd64EmitEffective.
From Backend Require RegsProof.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition triple half t dst p q :=
  let d := reg (destination dst half) in
  let lea arg := ins "lea" (class_suffix half) [arg;d] in
  let offset r n := option_map (fun iv => lea (Layout.mem iv (hreg64 r))) (integer_immediate half n) in
  let product arg n := option_map (fun iv => ending (Calc Product) half dst [imm iv;arg;d]) (integer_immediate half n) in
  match t,p,q with
  | Plus,FromReg r,FromReg s => Some (lea (mem_index 0 (hreg64 r) (hreg64 s)))
  | Plus,FromReg r,Literal n | Plus,Literal n,FromReg r => offset r n
  | Calc Minus,FromReg r,Literal n => offset r (-n)
  | Calc Product,FromReg r,Literal n | Calc Product,Literal n,FromReg r => product (reg (hreg_at r half)) n
  | Calc Product,FromSlot off,Literal n | Calc Product,Literal n,FromSlot off =>
      if fits_signed S32 (-off) then product (Layout.mem (-off) "rbp") n else None
  | _,_,_ => None end.

Definition three rc half t x y dst p q := match triple half t dst p q with
  | Some line => if same_lines (core rc half t x y dst) [line] then true else false
  | None => false end.
Definition fam_three := let_family (spill_ok three).

Lemma matching_line rc half t x y dst p q : three rc half t x y dst p q = true ->
  exists line, triple half t dst p q = Some line /\ core rc half t x y dst = [line].
Proof.
  unfold three. destruct (triple _ _ _ _ _) as [line|] eqn:E; try discriminate.
  destruct (same_lines _ _); [now exists line|discriminate].
Qed.

Section Trace.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma sum_trace half dst x src lines u : sum_line a half dst x src lines ->
  let z := width half in trace a c lo l lines u (delivered u (target_reg dst)
    (wrap z (get_reg z (home_register x) u + source_value z src u))).
Proof.
  intros (op & suf & args & effect & -> & Call & Step & Run) z. apply trace_register.
  split; [exact Call|]. exists effect. split; [exact Step|]. intro h.
  destruct (Run h u) as [->|[flags ->]]; split.
  all: try (split; [reflexivity|]; split; [reflexivity|]; intros; rewrite ?get_reg_set_flags; now apply get_set_reg_other).
  all: rewrite ?get_reg_set_flags,get_set_reg_same,wrap_wider by (destruct half; cbn; lia); reflexivity.
Qed.

Lemma displacement half dst r n iv u : integer_immediate half n = Some iv ->
  let z := width half in trace a c lo l [ins "lea" (class_suffix half)
    [Layout.mem iv (hreg64 r);reg (destination dst half)]] u
    (delivered u (target_reg dst) (wrap z (get_reg z (home_register r) u + wrap z n))).
Proof.
  intros Imm z. pose proof (sum_trace _ _ _ _ _ u (addr_line a half dst r iv (selected_displacement _ _ _ Imm))) as Run.
  assert (Eq : wrap (width half) iv = wrap (width half) n) by (destruct half; exact (RegsProof.imm32_congruent _ _ _ Imm)).
  cbn [source_value] in Run. now rewrite Eq in Run.
Qed.

Lemma multiply half dst src n iv u : integer_immediate half n = Some iv ->
  match src with FromSlot off => fits_signed S32 (-off) = true | FromReg _ => True | _ => False end ->
  (forall off, src = FromSlot off -> exists rc entry, slot_access rc c entry (lc_mem l) u off (width half) Read) ->
  let z := width half in let arg := match src with FromReg r => reg (hreg_at r half)
    | FromSlot off => Layout.mem (-off) "rbp" | Literal k => imm k end in
  trace a c lo l [ending (Calc Product) half dst [imm iv;arg;reg (destination dst half)]] u
    (delivered u (target_reg dst) (wrap z (read_input z src u * wrap z n))).
Proof.
  intros Imm Src Access z arg. pose proof (displacement_fits half _ (selected_displacement _ _ _ Imm)) as Fit.
  assert (Eq : wrap z iv = wrap z n) by (destruct half; exact (RegsProof.imm32_congruent _ _ _ Imm)).
  assert (Done : forall h eff, delivered u (target_reg dst) (wrap z (read_input z src u * wrap z n))
    (set_flags h eff (set_reg z (target_reg dst) (signed_at z (read_input z src u) * signed_at z iv) u))).
  { intros h eff. pose proof (delivered_flags half (target_reg dst) u u h eff
      (signed_at z (read_input z src u) * signed_at z iv) ltac:(unfold unchanged; auto)) as H.
    fold z in H. rewrite product_bits in H. rewrite <- Eq. unfold wrap at 1 2. rewrite Z.mul_mod_idemp_r by (pose proof (size_modulus_pos z); lia). exact H. }
  destruct src as [r|off|]; try contradiction.
  - eapply last_step with (i:=IMulImm z iv (home_register r) (target_reg dst)).
    + split; [reflexivity|]. unfold arg,z. destruct dst as [s|]; [destruct s|]; destruct r,half;
        unfold alu_size in Fit; lazy -[immediate_fits]; now rewrite Fit.
    + intros; discriminate.
    + intro h. eexists. split; [destruct half; reflexivity|apply Done].
  - destruct (Access off eq_refl) as (rc & entry & _ & _ & Addr & Readable & Own).
    eapply last_step with (i:=IReadOp z (MMul (Some iv)) (mkAddress RBP (-off)) (target_reg dst)).
    + split; [reflexivity|]. unfold arg,z. destruct dst as [s|]; [destruct s|]; destruct half;
        unfold alu_size in Fit; lazy -[immediate_fits fits_signed Z.opp]; now rewrite Fit,Src.
    + intros addr k need Touch. cbn [attempted touches ordinary_footprint] in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. exact Own.
    + intro h. cbn [Amd64Step.step]. unfold z. rewrite Addr,Readable. eexists. split; [reflexivity|apply Done].
Qed.
End Trace.

(** A fused comparison reads the arithmetic result directly from RAX.
    A separate binding can use any destination register. Both cases
    need the same account of the instruction that computes the result. *)
Lemma three_trace {rt code} (a : addresses rt code) c lo l rc half t x y dst p q u :
  allowed rc c (lc_mem l) u (width half) p -> allowed rc c (lc_mem l) u (width half) q ->
  three rc half t x y dst p q = true ->
  trace a c lo l (core rc half t x y dst) u (delivered u (target_reg dst)
    (result_of t (width half) (read_input (width half) p u) (read_input (width half) q u))).
Proof.
  intros Left Right Check.
  destruct (matching_line _ _ _ _ _ _ _ _ Check) as (line & E & ->).
  destruct t as [|[]],p as [r|off|n],q as [s|off'|m]; cbn [triple] in E; try discriminate;
    repeat match type of E with
    | context [if ?b then _ else _] => destruct b eqn:Fit; try discriminate
    | context [integer_immediate ?h ?i] => destruct (integer_immediate h i) as [iv|] eqn:Imm; try discriminate end;
    injection E as <-; cbn [result_of answer read_input].
  - exact (sum_trace a c lo l _ _ _ _ _ u (index_line a half dst r s)).
  - now apply displacement.
  - rewrite Z.add_comm. now apply displacement.
  - pose proof (displacement a c lo l half dst r _ _ u Imm) as Run.
    cbn zeta in Run. rewrite wrap_add_r in Run. rewrite wrap_sub_r. exact Run.
  - apply (multiply a c lo l half dst (FromReg r) _ _ u Imm I). intros; discriminate.
  - apply (multiply a c lo l half dst (FromSlot off) _ _ u Imm Fit). intros i H. injection H as <-. now exists rc.
  - rewrite Z.mul_comm. apply (multiply a c lo l half dst (FromReg s) _ _ u Imm I). intros; discriminate.
  - rewrite Z.mul_comm. apply (multiply a c lo l half dst (FromSlot off') _ _ u Imm Fit). intros i H. injection H as <-. now exists rc.
Qed.

Theorem run_three_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_three.
Proof.
  apply (run_arithmetic_by w md outputs a ge route three).
  - intros rc half t x y dst p q Check. destruct (matching_line _ _ _ _ _ _ _ _ Check) as (line & E & ->).
    split; [discriminate|]. destruct t as [|[]],p,q; cbn [triple] in E; try discriminate;
      repeat match type of E with
      | context [if ?b then _ else _] => destruct b; try discriminate
      | context [integer_immediate ?h ?n] => destruct (integer_immediate h n); try discriminate end;
      injection E as <-; repeat constructor.
  - intros c lo l rc half t x y dst p q u _ _ _. exact (three_trace a c lo l rc half t x y dst p q u).
Qed.

Theorem run_three {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_three.
Proof. exact (run_three_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module ThreeExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "three"(L %"x", L %"y") -> (RClass W) {
  @"entry": %"a" : L = Sub %"x", #13;
            %"b" : W = Add #7, %"x";
            %"c" : L = Mul #17, %"y";
            %"d" : W = Mul %"a", #9;
            %"e" : W = Xor %"b", %"c";
            %"f" : W = And %"d", %"e";
            %"g" : W = Or %"x", %"f" => ret %"g"
} }].
End ThreeExample.

Example selected_three : Validate.valid ThreeExample.program = Some true /\
  match force_pieces (module_code_allocated ThreeExample.program) with Some _ => True | None => False end /\
  List.length (filter fam_three (items ThreeExample.program)) = 4%nat.
Proof. vm_compute. repeat split. Qed.

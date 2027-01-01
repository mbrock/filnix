(** A caller can branch around an outside call. The loader still has
    to supply the function object for that call. We run the other
    branch at entry and check the [[getter]] separately in the same image. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64AuditDecode Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld
  Amd64AuditTransfer Amd64AuditRegisters Amd64Checks Amd64Poll Amd64Published
  Gimso SelectRuntime Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory
  Amd64Procedure SelectRep SelectFootprint SelectTerms.
From Backend Require PlainHandles.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Body.
Import IRNotation.
Definition outer := ir_fn{ "export" "outer"(W %"x") -> (RClass W) {
  @"start": => br %"x" ? "stop" : "invoke";
  @"stop": => ret %"x";
  @"invoke": call %"y" : W = $"inner"(W %"x") => ret %"y"
} }.
End Body.
Import Body.
Definition inner := TAtom "inner".
Definition md := [IFunc outer].
Definition code := Eval vm_compute in match force_pieces (module_code_allocated md) with
  | Some out => output_lines out | None => [] end.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) outer) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition env := mkGenv md [] (fun _ _ => None).

(** The linker places the object at 4080 and the fast entry at 8193.
    Only the entry needs an address outside the file's line table. *)
Definition image x := match x with
  | 4081 | 4089 => 16 | 4094 => 131 | 4096 => 1 | 4097 => 32 | 4112 => 135
  | 32769 => 117 | 36609 => 132 | _ => bytes ArenaEntry.s x end.
Definition state x := mkMachine (fun r => match r with RDX => x | _ => regs ArenaEntry.s r end)
  (fun _ => false) image (fun _ => true).
Definition s := state 7.
Definition request := mkFunctionCall (symbol spec) outer [WInt 7] ArenaEntry.m s.
Definition fixed x := 32 <= x < 36 \/ 4080 <= x < 4120.
Definition history v m := m_regions m = [] /\ forall x, fixed x -> bytes v x = image x /\ mapped v x = true.
Definition model := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  history (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) (sample_origins "outer" 112) 2064
  (fun n => if name_eqb n inner then Some 4096 else None)
  (fun _ => False) (fun _ _ => False)
  (fun n => if name_eqb n inner then Some (135,8193) else None) (fun n => name_eqb n inner) [] empty_frame (0,0).
Definition impl := impl_symbol 135 "inner".
Definition runtime (fallback : string -> machine -> option machine) := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (sample_address pc)
  | None => if String.eqb name "pizlonatedFO_inner" then Some 4080 else
      if String.eqb name impl then Some 8193 else sample_symbol [] name end)
  (fun name v => if String.eqb name "pizlonated_inner" then Some (set_reg S64 RDX 4096 (set_reg S64 RAX 4096 v)) else fallback name v)
  (fun _ _ => None).
Definition index_of x := Z.to_nat ((x-4096)/256).
Definition link fallback : addresses (runtime fallback) code.
Proof.
  refine (exact_addresses (runtime fallback) code sample_address (fun x => if (Nat.ltb (index_of x) (List.length code) &&
    (sample_address (index_of x) =? x)) then Some (index_of x) else None) _ _
    (fun x => if x =? 8193 then Some impl else None) _ _).
  - intros pc Bound. change (pc < 202)%nat in Bound. change (0 <= sample_address pc < 18446744073709551616).
    unfold sample_address. lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold index_of. rewrite sample_inverse,Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - intros x n. destruct (Z.eqb_spec x 8193); [subst x|discriminate]. intro E. injection E as <-. now split.
  - intros name pc At. cbn [runtime symbol_address]. now rewrite At.
Defined.

Lemma pin n b : function_lower model n = Some b -> n = inner /\ b = 4096.
Proof.
  cbn [model function_lower]. destruct (name_eqb n inner) eqn:E; [|discriminate].
  apply term_eqb_eq in E. intro Eq. now injection Eq as <-.
Qed.

Lemma linked fallback : honest model (runtime fallback).
Proof.
  constructor; try (unfold contract; intros; contradiction); try (intros; contradiction);
    try (intros ? ? _; reflexivity);
    try (try unfold contract; try unfold atomic_update; intros; match goal with H : checked_input _ _ _ |- _ => apply checked_valid in H; contradiction end).
  - intros; discriminate.
  - intros n which o info [E|[E|[]]]; inversion E; subst; split; reflexivity.
  - reflexivity.
  - intros n b Row. destruct (pin _ _ Row) as [-> ->]. split; [reflexivity|]. intros v m [_ Keep].
    split; [vm_compute; easy|]. split; [reflexivity|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    split; [transitivity (read_at S64 image (4096-16)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    transitivity (read_at S64 image (4096-8)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity].
  - intros n sig entry Row. cbn [fast_object model] in Row. destruct (name_eqb n inner) eqn:E; [|discriminate].
    apply term_eqb_eq in E. subst n. injection Row as <- <-. exists 4096,0. split; [reflexivity|].
    split; [reflexivity|]. split; [vm_compute; easy|]. intros v m [_ Keep].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    split; [transitivity (read_at S64 image 4096); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    split; [transitivity (read_at S64 image (4096+16)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity]|].
    split; [apply all_mapped_spec; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|].
    transitivity (read_at S64 image (4096+8)); [apply read_at_agree; intros i I; apply Keep; unfold fixed; change (0 <= i < 8) in I; lia|reflexivity].
  - intros n b v m _ Row _ _ _ _. destruct (pin _ _ Row) as [-> ->].
    exists (set_reg S64 RDX 4096 (set_reg S64 RAX 4096 v)). repeat split; try reflexivity.
    intros r Other. destruct r; try reflexivity; exfalso; apply Other; cbn; auto.
  - intros v m [_ Keep]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros i I. change (0 <= i < 4) in I. apply Keep. unfold fixed. lia.
Qed.

From Backend Require SelectGetterExample.

Definition inside pc := (pc <= 28)%nat.
Lemma instruction {r} (a : addresses r code) n pc v op suf args : inside pc ->
  Nat.eqb pc 28 = false -> Nat.eqb pc 43 = false -> nth_error code pc = Some (Ins op suf args) ->
  (forall h, match file_step a h pc (Ins op suf args) v with
    | Some (Go j,t) => SelectGetterExample.follows a inside 28 43 0 n j t | Some (Halt (Escaped _),_) => False | _ => True end) ->
  SelectGetterExample.follows a inside 28 43 0 (S n) pc v.
Proof. intros I N R At Step. split; [exact I|]. now rewrite N,R,At. Qed.

Lemma start_path {r} (a : addresses r code) : SelectGetterExample.follows a inside 28 43 0 24 5 s.
Proof.
  pose proof (Amd64File.linked _ _ a ".Louter..origin_c" 112 eq_refl) as Origin.
  do 9 (eapply instruction; [unfold inside; lia|reflexivity|reflexivity|reflexivity|intro];
    match goal with |- context [file_step _ _ _ _ ?v] => let u := fresh "u" in set (u := v) end).
  cbn [file_step local_call helper_form extra_decode is_ret procedure_step].
  match goal with |- context [flow_step ?r _ (Ins _ _ [_; OReg ?dst]) ?u] =>
    change (flow_step r _ _ u) with (symbolic_address r ".Louter..origin_c" dst u) end.
  unfold symbolic_address. rewrite Origin. vm_compute. repeat constructor.
Qed.

Lemma no_copy n : ~ local_value md n.
Proof.
  intros ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
  destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[]]. discriminate.
Qed.

Definition zero := state 0.

Lemma outer_entry (invoke : bool) : SelectRuntime.ready model md
  (mkFunctionCall (symbol spec) outer [WInt (if invoke then 0 else 7)] ArenaEntry.m (state (if invoke then 0 else 7))).
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [constructor; [destruct invoke; reflexivity|constructor]|]].
    2: { intros g i [E|[]] Found. injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World (state (if invoke then 0 else 7)) ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i [Bad|[]]; discriminate|destruct invoke; now split]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (SelectFootprint.plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split.
      { apply PlainHandles.empty_callers; reflexivity. }
      split; [unfold public_packet; cbn zeta; apply paired_one; destruct invoke; reflexivity|].
      split; [intros n g flag; discriminate|]. split; [|split; [apply PlainHandles.empty_shadows|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]]].
      split.
      { intros f [E|[]] which Kind. injection E as Eq. subst f.
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
          [left; reflexivity| |right; left; reflexivity|];
          intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split. }
      split.
      * intros o info (key & [E|[E|[]]]); injection E as A B C; subst; vm_compute; easy.
      * intros x Meta. split; [reflexivity|]. change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)).
        destruct Meta as [Free|[(o & info & (key & [E|[E|[]]]) & Range)|[(n & b & Found & Range)|(? & BadOpaque & _)]]]; try contradiction.
        -- change (2064-16 <= x < 2064) in Free. lia.
        -- injection E as A B C. subst. unfold sample_address in *. lia.
        -- injection E as A B C. subst. unfold sample_address in *. lia.
        -- destruct (pin _ _ Found) as [_ ->]. unfold function_bytes in Range. lia.
  - split; [reflexivity|intros; now split].
  - intros n b x Row Range. destruct (pin _ _ Row) as [_ ->].
    change (~ (98304 <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). unfold function_bytes in Range. lia.
  - exact (initial_bytes _ _ _ arena_ready).
  - exact (initial_regions _ _ _ arena_ready).
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n H. contradiction (no_copy n).
  - intros n g sig [H _]. contradiction (no_copy n).
  - intros n ((g & b & d & args & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Eq|[]]. injection Eq as _ <- _.
    split; [reflexivity|now exists 4096].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[<-|[<-|[]]]]; try contradiction. destruct I as [Bad|[]]. discriminate.
  - intros v t m [Region Keep] Change. split; [|reflexivity]. split; [exact Region|].
    intros x Fix. destruct (Change x) as [B M].
    + change (~ (98304 <= x < 131400 \/ 128+16 <= x < 128+24 \/ 256 <= x < 768)). unfold fixed in Fix. lia.
    + rewrite B,M. exact (Keep x Fix).
  - intros v t m K ro arr b obj a z value [Region _] _ _ Found. rewrite Region in Found. discriminate.
  - intros v t m K ro arr b obj a p lw [Region _] _ _ _ Found. rewrite Region in Found. discriminate.
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.

Lemma ready_outer : SelectRuntime.ready_all model md request.
Proof.
  split; [exact (outer_entry false)|].
  - intros r listing a pc l name v mem _ (outputs & Build & Eq & _) Outside Reach Here Actual _ _ _.
    assert (Code : listing = code).
    { rewrite Eq. change (output_lines outputs = match force_pieces (module_code_allocated md) with
        | Some out => output_lines out | None => [] end). now rewrite Build. }
    clear Eq. subst listing.
    pose proof (SelectGetterExample.getter_only a inside 28 43 request 24 pc v eq_refl eq_refl eq_refl
      (start_path a) Outside Reach) as Bound.
    unfold inside in Bound. do 29 (destruct pc as [|pc]; [injection Here as E; subst l;
      destruct Actual as [[Local Form]|[arg [Decode _]]]; try discriminate|]). all: try lia.
Qed.

From Backend Require SelectStubGetter.

(** Zero takes the branch that saves the argument across the getter.
    The thunk must reload that argument and the function object before
    it can transfer control to the address in the object. *)
Definition fallback (_ : string) (_ : machine) : option machine := None.
Fixpoint run (n pc : nat) (v : machine) : option (nat * machine) :=
  match n with
  | O => Some (pc,v)
  | S k => match nth_error code pc with
    | Some (Label (LSym _)) => run k (S pc) v
    | Some (Ins op suf args) => match file_step (link fallback) (fun _ => false) pc (Ins op suf args) v with
      | Some (Go j,t) => run k j t | _ => None end
    | _ => None end
  end.

Definition before := match run 29 5 zero with Some (_,v) => v | None => zero end.
Example transfer : SelectRuntime.ready_all model md request /\ honest model (runtime fallback) /\
  ge_globals env = [] /\ SelectStubGetter.accepts md code RefStrong inner = true /\
  option_map fst (run 29 5 zero) = Some 145%nat /\ imported model inner = true /\ function_lower model inner = Some 4096 /\
  represents_memory model before ArenaEntry.m /\ stack before mod 16 = 0 /\ 8 <= stack before /\
  accessible S64 (stack before-8) before = true /\
  match run 21 145 before with
  | Some (pc,v) => pc = 166%nat /\ reg64_at v RSI = 4096 /\ reg64_at v RDX = 0 /\
      read_at S64 (bytes v) (reg64_at v RSI) = 8193 /\ line_at (link fallback) 8193 = None /\
      external_at (link fallback) 8193 = Some impl
  | None => False end.
Proof.
  split; [exact ready_outer|]. split; [apply linked|]. split; [reflexivity|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - split; [reflexivity|]. intros x Range.
    assert (Check : forallb (fun i => (bytes before (Z.of_nat i) =? image (Z.of_nat i)) && mapped before (Z.of_nat i))
      (seq 32 4 ++ seq 4080 40) = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in Check. specialize (Check (Z.to_nat x) ltac:(rewrite in_app_iff,!in_seq; unfold fixed in Range; lia)).
    now rewrite Z2Nat.id, andb_true_iff,Z.eqb_eq in Check by (unfold fixed in Range; lia).
  - vm_compute. repeat split; easy.
Qed.

Example collision : SelectStubGetter.accepts md (Label (LSym "pizlonated_inner") :: code) RefStrong inner = false.
Proof. reflexivity. Qed.

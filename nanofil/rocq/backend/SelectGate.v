(** The gate corpus contains a function that returns the constant two.
    It needs no temporary homes, but its prologue must still establish
    the frame that the return rule consumes. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines
  Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64Compiled
  Amd64File Located LocatedAllocation Gimso SelectHeap SelectRep SelectFile SelectFragment
  SelectLayout SelectCopy SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Module Source.
Import IRNotation.
Definition f := ir_fn{ "export" "f"() -> (RClass L) { @"start": => ret #2 } }.
End Source.
Import Source.
Definition md := [IFunc f].
Definition sy := Abi.module_symbols md.
Definition lo := allocated_layout sy.
Definition outputs := Eval vm_compute in
  match force_pieces (module_code_allocated md) with Some os => os | None => [] end.
Definition code := output_lines outputs.

Example validated : Validate.valid md = Some true.
Proof. vm_compute. reflexivity. Qed.

Example compiled : force_pieces (module_code_allocated md) = Some outputs.
Proof. vm_compute. reflexivity. Qed.

(** We compute the plan and its register assignment once. The listing
    theorem then ties this assignment to the complete assembly file. *)
Local Ltac extract_option term :=
  let value := eval vm_compute in term in
  lazymatch value with Some ?x => exact x end.
Definition pl : plan.
Proof. extract_option (Abi.lower_function sy f). Defined.
Definition rc : rctx.
Proof. extract_option (allocated_context sy f pl). Defined.
Definition spec : interface.
Proof. extract_option (function_interface sy f). Defined.

Lemma plan_ok : Abi.lower_function sy f = Some pl.
Proof. vm_compute. reflexivity. Qed.
Lemma context_ok : allocated_context sy f pl = Some rc.
Proof. vm_compute. reflexivity. Qed.
Lemma interface_ok : function_interface sy f = Some spec.
Proof. vm_compute. reflexivity. Qed.

Definition st : store := fun _ => CWord (WInt 0).
Definition entry m := mkLConfig (mkLFrame f st [] None (Enter (TAtom "start") None)) [] m (-1).
Definition returning m := at_inst f st [] (TAtom "start") [] (JRet (Const 2)) m (-2).
Definition lines := rejump_lines rc (TAtom "start") None
  (EJumpPlain (PReturnValue (RClass L) (Const 2) Plan.Registers)).

Definition first_block : block.
Proof. extract_option (nth_error (fn_blocks f) 0). Defined.
Definition emitted : eblock.
Proof. extract_option (nth_error (allocated_blocks pl) 0). Defined.

Lemma placed_return m : position outputs 0 f pl rc (lf_at (lc_frame (returning m))) 12 lines.
Proof.
  apply (executing outputs 0 f pl rc 0 first_block emitted [] [] eq_refl eq_refl).
  repeat split; constructor.
Qed.

Lemma enter ge m : lreachable ge lo (entry m) (returning m).
Proof.
  apply rt_step. eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=config_of lo (returning m)); try apply loses_same; try reflexivity.
  - apply step_next. reflexivity.
  - split; [|intros; reflexivity]. intros n k InTemps [Defined|Changed].
    + contradiction.
    + exfalso. apply Changed. reflexivity.
Qed.

Definition cuts pc := (Nat.eqb pc 5 || Nat.eqb pc 12)%bool.
Definition call w := mkFunctionCall "pizlonatedFIP2_f" f [] (objects w) (initial w).
Section Machine.
Context {rt : linkage} (a : addresses rt code) (hs : nat -> nat -> havoc) (ge : genv).

Inductive rep : function_call -> lconfig -> nat -> machine -> Prop :=
| start w : returns_outside a (call w) -> caller (bounds spec) w ->
    rep (call w) (entry (objects w)) 5 (initial w)
| ready_return w u : returns_outside a (call w) -> caller (bounds spec) w ->
    represents md (initial w) (returning (objects w)) u ->
    backed (call w) u -> rep (call w) (returning (objects w)) 12 u.

Lemma return_cut w u : returns_outside a (call w) -> caller (bounds spec) w ->
  represents md (initial w) (returning (objects w)) u -> backed (call w) u ->
  segment FileCall.owned FileCall.result a hs ge lo cuts rep (call w) false (returning (objects w)) 12 u.
Proof.
  intros Ready (_ & _ & Room & _ & _ & Map) State M.
  destruct (emitted_listing md outputs 0 f compiled eq_refl eq_refl) as (p & r & P & R & Listing).
  change (Abi.lower_function sy f = Some p) in P. rewrite plan_ok in P. injection P as <-.
  change (allocated_context sy f pl = Some r) in R. rewrite context_ok in R. injection R as <-.
  change (limit (initial w) < stack (initial w) - 56 + 16) in Room.
  refine (position_segment md (call w) rt hs ge lo outputs 0 f pl rc (entry (objects w)) _ 12 lines u
    (fun _ _ => False) cuts rep a (fun _ => True) Listing (placed_return _) _ (enter ge _) M State _ _ I _ _).
  - discriminate.
  - refine (scalar_return md (call w) a ge lo rc f st (TAtom "start") (objects w) (-2) u (Const 2) 2 false
      _ eq_refl eq_refl eq_refl Ready _ _ _ eq_refl).
    + exists pl. exact (conj plan_ok context_ok).
    + change (limit (initial w) <= stack (initial w)). lia.
    + apply all_mapped_spec. intros i H. change (0 <= i < 8) in H. rewrite M.
      * apply Map. left. change (sp w - 56 <= sp w - 8 + i < sp w + 8). lia.
      * left. change (limit (initial w) - 16 <= stack (initial w) - 8 + i < stack (initial w) + 8 + 8*0). lia.
    + apply all_mapped_spec. intros i H. change (0 <= i < 8) in H. rewrite M.
      * apply Map. left. change (sp w - 56 <= sp w + i < sp w + 8). lia.
      * left. change (limit (initial w) - 16 <= stack (initial w) + i < stack (initial w) + 8 + 8*0). lia.
  - intros line _ h pc op before j after _ _ _. exact I.
  - intros j H. apply Bool.orb_false_iff. split; apply Nat.eqb_neq; lia.
  - intros dst l v j _ [].
Qed.

(** The prologue writes just two words. The caller reserves both
    words outside the heap and below the saved return address. *)
Definition pushed w := write_at S64 (bytes (initial w)) (sp w - 8) (get_reg S64 RBP (initial w)).

Lemma established w u : caller (bounds spec) w ->
  bytes u = write_at S64 (pushed w) (sp w - 16) (thread w) -> mapped u = mapped (initial w) ->
  get_reg S64 RBP u = sp w - 8 -> stack u = sp w - 40 ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) u =
    get_reg S64 (home_register r) (initial w)) ->
  represents md (initial w) (returning (objects w)) u.
Proof.
  intros (Layout & Data & Room & Space & _) Bytes Map BP SP Rest.
  change (limit (initial w) < sp w - 56 + 16) in Room.
  change (forall x, (limit (initial w) - 16 <= x < sp w + 8 \/ thread w <= x < thread w + 24) ->
    outside (objects w) (arrays_of (initial w)) x) in Space.
  pose proof (distinct_areas _ _ Layout) as Apart.
  change (thread w + 24 <= sp w - 56 \/ sp w + 8 <= thread w) in Apart.
  assert (Locations : forall p x, saved rc (initial w) p x ->
    (p = sp w /\ x = read_at S64 (bytes (initial w)) (sp w)) \/
    (p = sp w - 8 /\ x = get_reg S64 RBP (initial w)) \/ (p = sp w - 16 /\ x = thread w) \/
    (p = thread w + 16 /\ x = read_at S64 (bytes (initial w)) (thread w + 16))).
  { intros p x [H|[H|[(d & D & -> & ->)|[(r & d & H & _)|H]]]];
      [left; exact H|right; left; exact H| |exact (False_rect _ H)|right; right; right; exact H].
    change (Some 8 = Some d) in D. injection D as <-. right. right. left.
    split; [change (sp w - 8 - 8 = sp w - 16); lia|reflexivity]. }
  split; [reflexivity|]. exists pl,rc,(read_only w). split; [exact plan_ok|]. split; [exact context_ok|].
  constructor.
  - apply (heap_outside _ _ _ _ _ Data Map). intros p Inside.
    assert (Away : p < sp w - 16 \/ sp w <= p).
    { destruct (Z_lt_ge_dec p (sp w - 16)); [now left|]. destruct (Z_le_gt_dec (sp w) p);
        [now right|]. exfalso. apply Inside, Space. lia. }
    rewrite Bytes. unfold pushed,write_at. repeat rewrite write_bytes_outside by (cbn; lia). reflexivity.
  - intros n k h H. exact (False_rect _ H).
  - split; [exact BP|]. split; [change (stack u = sp w - 8 - 32); lia|].
    split; [now exists 8|]. split; [intros; now apply Rest|].
    intros p x At. rewrite Bytes. unfold pushed.
    destruct (Locations _ _ At) as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
      repeat rewrite read_write_at_apart by (cbn; lia); try reflexivity;
      rewrite read_write_at_same; apply wrap_small, get_reg_range.
  - intros p H. change (sp w - 8 - 32 <= p < sp w + 8 \/ thread w <= p < thread w + 24) in H.
    apply Space. lia.
  - intros p x At i R. apply Space. destruct (Locations _ _ At) as [H|[H|[H|H]]]; lia.
Qed.

Local Ltac simplify w :=
  unfold effective_address; cbn [bytes mapped set_bytes set_flags set_reg address_base address_displacement];
  repeat first [rewrite get_set_reg_other by discriminate | rewrite get_reg_set_flags |
    rewrite get_reg_set_bytes | rewrite get_set_reg_same by easy | rewrite wrap_wrap];
  fold (sp w) (thread w); change (operand_size S64) with 8;
  repeat match goal with |- context [wrap S64 ?p] =>
    rewrite (wrap_small S64 p) by (first [apply get_reg_range | apply read_at_range | lia]) end.

Local Ltac run w :=
  lazymatch goal with |- segment _ _ _ _ _ _ _ _ _ _ ?l ?pc ?u =>
    let line := eval vm_compute in (nth_error code pc) in
    lazymatch line with Some (Ins ?op ?z ?args) =>
      let dec := eval vm_compute in (file_decode code (Ins op z args)) in
      lazymatch dec with Some (Basic ?base) =>
        apply (line_rule _ _ a hs ge lo cuts rep (call w) l pc u op z args eq_refl);
        [exists (Basic base); split; [reflexivity|]; intros addr n need Touch;
          rewrite file_attempted_basic in Touch;
          first [discriminate Touch | injection Touch as <- <- <-; left; unfold FileCall.owned;
            cbn [call call_machine]; unfold stack,tls; simplify w;
            first [left; intuition (try discriminate; lia) | right; left; intuition (try discriminate; lia)]]|
         let h := fresh "h" in intro h; unfold file_step; cbn [local_call extra_decode helper_form is_ret];
         rewrite (audit_decode_sound rt h (Ins op z args) base u eq_refl);
         cbn [audit_step Amd64Step.step source_value binary_writes binary_value compare_size compare_flags];
         try match goal with |- context [if accessible ?sz ?p ?v then _ else _] =>
           let M := fresh "Mapped" in assert (M : accessible sz p v = true) by
             (apply all_mapped_spec; intros i Hi; change (0 <= i < 8) in Hi; simplify w;
              match goal with H : forall p, _ -> mapped (initial w) p = true |- _ => apply H; lia end);
           rewrite M; clear M end;
         cbn [advance_file next_pc resume_pc option_map]]
      end
    end
  end.

Lemma prologue w : returns_outside a (call w) -> caller (bounds spec) w ->
  segment FileCall.owned FileCall.result a hs ge lo cuts rep (call w) false (entry (objects w)) 5 (initial w).
Proof.
  intros Ready Call. pose proof Call as (Layout & _ & Room & _ & _ & Map).
  pose proof (stack_extent _ _ Layout) as Range. change (8 <= 56 <= sp w) in Range.
  pose proof (stack_top _ _ Layout). pose proof (thread_top _ _ Layout).
  pose proof (distinct_areas _ _ Layout) as Apart.
  change (thread w + 24 <= sp w - 56 \/ sp w + 8 <= thread w) in Apart.
  change (limit (initial w) < sp w - 56 + 16) in Room.
  change (forall p, (sp w - 56 <= p < sp w + 8 \/ thread w <= p < thread w + 24) ->
    mapped (initial w) p = true) in Map.
  assert (Thread : 0 <= thread w < size_modulus S64) by apply get_reg_range.
  do 4 (run w; eexists; split; [apply rt_refl|]; simplify w).
  run w. match goal with |- context [if ?c then _ else _] => assert (Safe : c = false) end.
  { unfold condition_holds. erewrite flags_set_flags_defined by reflexivity. simplify w.
    rewrite Z.add_0_r, read_write_at_apart by (cbn; lia).
    apply Bool.negb_false_iff, Z.ltb_lt. change (read_at S64 (bytes (initial w)) (thread w) < sp w - 56 + 16) in Room. lia. }
  rewrite Safe. cbn [advance_file next_pc resume_pc option_map]. eexists. split; [apply rt_refl|].
  run w. exists (returning (objects w)). split; [apply enter|].
  eapply skip_label with (name:=".Lf.start"); [reflexivity|]. apply leaf.
  apply ready_return; [exact Ready|exact Call| |intros x _; reflexivity].
  apply established; [exact Call| |reflexivity| | |].
  - simplify w. replace (sp w - 8 + -8) with (sp w - 16) by lia. reflexivity.
  - simplify w. reflexivity.
  - unfold stack. simplify w. lia.
  - intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity.
Qed.

(** Entry precedes the first IR position. Once the machine reaches
    the block label, the position rule supplies the rest of the run. *)
Theorem gate_selected : SelectFile.selected (fun c => FileCall.ready md c /\ returns_outside a c)
  FileCall.owned FileCall.result a hs ge lo.
Proof.
  apply (compose _ _ _ _ _ _ _ cuts rep).
  - intros c l pc u _ State. destruct State; [now apply prologue|now apply return_cut].
  - intros [name fn args m s] pc Ready At.
    pose proof Ready as [[[Member (i & w & Spec & Name & Mem & Machine & Call & _ & _ & Args)] _] _].
    change (In (IFunc fn) [IFunc f]) in Member. destruct Member as [E|[]]. injection E as <-.
    change (function_interface sy f = Some i) in Spec. rewrite interface_ok in Spec. injection Spec as <-.
    change (name = "pizlonatedFIP2_f") in Name. change (m = objects w) in Mem.
    change (s = initial w) in Machine. subst name m s.
    destruct args; [|contradiction]. change (Some 5%nat = Some pc) in At. injection At as <-.
    exists (Semantics.mkFrame f [] [] None (Enter (TAtom "start") None)), st, (-1).
    split; [reflexivity|]. split; [lia|]. split.
    + intros n k x _ H. discriminate.
    + split; [reflexivity|exact (start w (proj2 Ready) Call)].
Defined.
End Machine.

(** ## The compiler theorem for this module

    The only block has no instructions whose operands lowering could
    drop. The function calls no helper, so we impose no condition on
    the runtime. The caller still supplies the stack and thread record. *)

Definition covered (program : Syntax.module) := program = md.
Definition honest (_ : linkage) := True.

Lemma covered_allocates program : covered program -> plain_module program /\ no_dropped_reads program.
Proof.
  intros ->. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [B|[]]. subst b. intros [].
Qed.

Lemma builds : compiles_to_amd64 md code.
Proof. exists outputs. split; [exact compiled|]. split; [reflexivity|vm_compute; reflexivity]. Qed.

Lemma selection program assembly runtime (addrs : line_addresses runtime assembly) hs ge :
  Gimso.validated program -> covered program -> compiles_to_amd64 program assembly ->
  environment_of program ge -> honest runtime ->
  inhabited (SelectFile.selected (fun c => FileCall.ready program c /\ returns_outside addrs c)
    FileCall.owned FileCall.result
    addrs hs ge (allocated_layout (Abi.module_symbols program))).
Proof.
  intros _ -> (os & Built & -> & _) _ _. rewrite compiled in Built. injection Built as <-.
  constructor. exact (gate_selected addrs hs ge).
Qed.

Theorem gate_safe : memory_safe honest FileCall.ready FileCall.owned md code.
Proof.
  exact (GIMSO covered honest FileCall.ready FileCall.owned FileCall.result
    covered_allocates selection md code validated eq_refl builds).
Qed.

Theorem gate_outcomes : preserves_outcomes honest FileCall.ready FileCall.result md code.
Proof.
  exact (partial_correctness covered honest FileCall.ready FileCall.owned FileCall.result
    covered_allocates selection md code validated eq_refl builds).
Qed.

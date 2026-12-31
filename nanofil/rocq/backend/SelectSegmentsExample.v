(** One function reads through a pointer and the other loops forever.
    If the pointer fails its [[check]], the first function reports
    the error before reading the requested payload. For the loop we show why
    the same jump is safe every time the processor executes it. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopGuard Amd64AuditWorld Amd64AuditCheck
  Amd64AuditDecode Amd64AuditEffect Amd64AuditSafety Amd64Compiled Amd64AuditCompiler
  Amd64Memory Amd64NativeHeap Amd64Checks Amd64Guarded Amd64ProcedureFlow
  Amd64AuditGuardArrival Amd64AuditDecodeProof Amd64Survives Amd64StaticUsesLines
  Located LocatedAllocation SelectProcedure SelectSegments SelectLayout SelectHeap SelectFootprint SelectRep LocatedSelectExample.
From Backend Require Abi Regs Amd64Step Plan Amd64AuditInterface SelectScalar.
Import ListNotations Source.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A loop can jump straight back to its first line. A flag tells
    us whether we have already checked the instruction there. *)
Section Trees.
Context (rt : linkage) (ge : genv) (layout : Located.layout) (text : list line)
        (cuts : nat -> bool) (where_at : lconfig -> nat -> Prop)
        (inv : machine -> lconfig -> machine -> Prop) (s : machine).

Definition permitted_line l u line :=
  exists o, audit_decode line = Some o /\
    forall addr n need, touches o = Operand addr n need ->
      let p := Amd64Step.effective_address addr u in
      let lf := lc_frame l in
      owned s (lc_mem l) p n need \/
      access_through (view (lo_place layout (lf_fn lf)) (lf_store lf)) (lc_mem l)
        (next_uses (lf_at lf)) p n need.

Definition finished l why v := exists last o, lreachable ge layout l last /\
  lfinal ge layout last o /\ same_exit why o /\ result why v o (lc_mem last).

Local Unset Elimination Schemes.
Inductive tree : bool -> lconfig -> nat -> machine -> Prop :=
| leaf l pc u : boundary cuts where_at inv s l pc u -> tree true l pc u
| skip_label l pc u name : nth_error text pc = Some (Label (LSym name)) ->
    tree (cuts (S pc)) l (S pc) u -> tree false l pc u
| execute l pc u op suffix args : nth_error text pc = Some (Ins op suffix args) ->
    permitted_line l u (Ins op suffix args) ->
    (forall h dst v next, procedure_step rt h (Ins op suffix args) u = Some (Continue dst,v) ->
      next_pc text pc dst = Some next ->
      exists l', lreachable ge layout l l' /\ tree (cuts next) l' next v) ->
    (forall h why v, procedure_step rt h (Ins op suffix args) u = Some (Stop why,v) ->
      finished l why v) -> tree false l pc u.

Lemma line_rule l pc u op suffix args : nth_error text pc = Some (Ins op suffix args) ->
  permitted_line l u (Ins op suffix args) ->
  (forall h, match procedure_step rt h (Ins op suffix args) u with
   | Some (Continue dst,v) => forall next, next_pc text pc dst = Some next ->
       exists l', lreachable ge layout l l' /\ tree (cuts next) l' next v
   | Some (Stop why,v) => finished l why v
   | None => True end) -> tree false l pc u.
Proof.
  intros At Access Step. eapply execute; [exact At|exact Access| |].
  - intros h dst v next Go. specialize (Step h). rewrite Go in Step. apply Step.
  - intros h why v Go. specialize (Step h). now rewrite Go in Step.
Qed.

Lemma tree_resume l pc u : tree (cuts pc) l pc u ->
  resume cuts where_at inv s (tree false) l pc u.
Proof. unfold resume. destruct (cuts pc); [intro T; now inversion T|trivial]. Qed.

Lemma tree_segment hs first base initial : tree false first base initial ->
  exists mark, segment owned result rt hs ge layout text cuts where_at inv s first base initial mark.
Proof.
  intro Start. exists (tree false). constructor; [exact Start| | | |].
  - intros l pc u name (_ & _ & T) At. inversion T; subst; try congruence. now apply tree_resume.
  - intros l pc u tick op suffix args dst v next (_ & _ & T) At Go To.
    inversion T as [| |a i t o z xs Here Access Step Stop]; subst; try congruence.
    rewrite At in Here. injection Here as <- <- <-.
    destruct (Step _ _ _ _ Go To) as (l' & Reach & More). exists l'. split; [exact Reach|now apply tree_resume].
  - intros l pc u op suffix args (_ & _ & T) At.
    inversion T as [| |a i t o z xs Here Access Step Stop]; subst; try congruence.
    rewrite At in Here. injection Here as <- <- <-. exact Access.
  - intros l pc u tick op suffix args why v (_ & _ & T) At Go.
    inversion T as [| |a i t o z xs Here Access Step Stop]; subst; try congruence.
    rewrite At in Here. injection Here as <- <- <-. exact (Stop _ _ _ Go).
Qed.
End Trees.

Local Ltac simplify_regs :=
  cbn [bytes set_bytes set_flags set_reg]; unfold Amd64Step.effective_address;
  cbn [Amd64Step.address_base Amd64Step.address_displacement];
  repeat first [rewrite get_set_reg_other by discriminate | rewrite get_reg_set_flags |
    rewrite get_reg_set_bytes | rewrite get_set_reg_same by easy | rewrite wrap_wrap].

Local Ltac bounds_of w Call :=
  let Layout := fresh "Layout" in pose proof (proj1 Call) as Layout;
  let Limit := fresh "Limit" in pose proof (proj1 (proj2 (proj2 Call))) as Limit;
  unfold limit, tls in Limit; fold (thread w) in Limit;
  let Range := fresh "Range" in first [pose proof (stack_extent _ _ Layout) as Range|pose proof (call_extent _ _ Layout) as Range];
  cbn [stack_depth limits] in Range, Limit; first [pose proof (stack_top _ _ Layout)|pose proof (call_top _ _ Layout)];
  let Apart := fresh "Apart" in
  first [pose proof (thread_top _ _ Layout); pose proof (distinct_areas _ _ Layout) as Apart|
    pose proof (call_thread_top _ _ Layout); pose proof (call_apart _ _ Layout) as Apart];
  cbn [stack_depth limits] in Apart;
  assert (Thread : 0 <= thread w < size_modulus S64) by apply get_reg_range.

Local Ltac frame_access w :=
  left; unfold owned, limit, stack, tls, stack_slack; cbv zeta; simplify_regs; fold (sp w) (thread w);
  cbn [stack_depth limits]; change (operand_size S64) with 8;
  try match goal with F : get_reg S64 RBP _ = _ |- _ => rewrite F end;
  try rewrite (wrap_small S64 (sp w - 8)) by lia;
  try rewrite (wrap_small S64 (sp w - 8 + 8)) by lia;
  try match goal with Saved : read_at S64 _ (sp w - 16) = thread w |- _ =>
    replace (sp w - 8 + -8) with (sp w - 16) by lia;
    rewrite (wrap_small S64 (sp w - 16)) by lia; rewrite Saved, (wrap_small S64 (thread w)) by lia
  end;
  repeat rewrite wrap_small by lia;
  first [left; intuition (try discriminate; lia) | right; left; intuition (try discriminate; lia)].

(** We check the operand before reducing the instruction. In particular,
    the branch for an inaccessible address can close only after we have
    accounted for the attempted read or write. *)
Local Ltac run_line access :=
  match goal with |- tree ?rt ?ge ?lo ?text ?cuts ?pt ?rep ?s _ ?l ?pc ?u =>
    let line := eval vm_compute in (nth_error text pc) in
    lazymatch line with
    | Some (Label (LSym ?name)) => apply (skip_label rt ge lo text cuts pt rep s l pc u name eq_refl)
    | Some (Ins ?op ?z ?args) =>
      let dec := eval vm_compute in (audit_decode (Ins op z args)) in
      lazymatch dec with Some ?o =>
        apply (line_rule rt ge lo text cuts pt rep s l pc u op z args eq_refl);
        [exists o; split; [reflexivity|]; intros addr n need Touch;
          first [discriminate Touch | injection Touch as <- <- <-; access]|
         let h := fresh "h" in intro h; rewrite (audit_decode_sound rt h (Ins op z args) o u eq_refl);
         cbn [audit_step Amd64Step.step Amd64Step.source_value Amd64Step.binary_writes
           Amd64Step.binary_value compare_size compare_flags];
         try match goal with
         | |- context [if Amd64Step.accessible ?sz ?a ?v then _ else _] =>
             destruct (Amd64Step.accessible sz a v); [|exact I]
         | |- context [option_map _ (symbol_address _ ?name)] =>
             destruct (symbol_address rt name); [|exact I]; cbn [option_map]
         end]
      end
    end
  end.

Local Ltac fall := let j := fresh "j" in let E := fresh "Eq" in intros j E; injection E as <-.
Local Ltac stay := fall; eexists; split; [apply rt_refl|].
Local Ltac advance w := run_line ltac:(frame_access w); stay.

Local Ltac prologue w size :=
  do 4 advance w; run_line ltac:(fail);
  let Safe := fresh "Safe" in
  match goal with |- context [if ?c then _ else _] => assert (Safe : c = false) end;
  [unfold Amd64Step.condition_holds; erewrite flags_set_flags_defined by reflexivity;
   simplify_regs; fold (sp w) (thread w); rewrite Z.add_0_r;
   repeat rewrite wrap_small by lia; rewrite read_write_at_apart by (cbn; lia);
   rewrite (wrap_small S64 size), wrap_small by lia; apply negb_false_iff, Z.ltb_lt; lia|
   rewrite Safe; clear Safe; stay].

(** ## A back edge

    The compiler puts the loop right after the first block, so the
    processor can reach it without jumping. We account for the jump
    in the IR before the processor passes the two labels on its way
    to the loop. *)
Module IR.
Import IRNotation.
Definition spin := ir_fn{ "export" "spin"() -> RVoid {
  @"entry": => goto "loop";
  @"loop": => goto "loop"
} }.
End IR.
Import IR.
Definition program := [IFunc spin].
Definition spin_outputs := Eval vm_compute in
  match force_pieces (Regs.module_code_allocated program) with
  | Some os => os | None => [] end.
Definition assembly := output_lines spin_outputs.
Definition placement := allocated_layout (Abi.module_symbols program).
Definition empty : store := fun _ => CWord (WInt 0).
Definition state m fuel pt := mkLConfig (mkLFrame spin empty [] None pt) [] m fuel.
Definition begin_call m := state m (-1) (Enter (TAtom "entry") None).
Definition looping m fuel prev := state m fuel (Enter (TAtom "loop") (Some prev)).

Example valid_spin : Validate.valid program = Some true.
Proof. vm_compute. reflexivity. Qed.

(** The omitted jump to the second block contributes no lines. Its label
    immediately follows the first label, and the backward jump skips it. *)
Lemma spin_target : next_pc assembly 13 (Some ".Lspin.loop") = Some 13%nat.
Proof.
  assert (Built : force_pieces (Regs.module_code_allocated program) = Some spin_outputs)
    by (vm_compute; reflexivity).
  destruct (emitted_listing program spin_outputs 0 spin Built eq_refl eq_refl)
    as (pl & rc & Lower & Context & Listing).
  let p := eval vm_compute in (Abi.lower_function (Abi.module_symbols program) spin) in
  change (p = Some pl) in Lower. injection Lower as <-.
  match type of Context with ?lhs = _ => let c := eval vm_compute in lhs in
    change (c = Some rc) in Context end. injection Context as <-.
  assert (Unique : Amd64Labels.unique_labels assembly = true) by (vm_compute; reflexivity).
  match type of Listing with listing _ _ _ ?p ?r =>
    let bs := eval vm_compute in (fn_blocks spin) in
    lazymatch bs with [_; ?b] =>
      assert (Direct : direct_function spin p) by
        (constructor; [exists []; repeat split; constructor|];
         constructor; [exists []; repeat split; constructor|constructor]);
      exact (proj1 (proj2 (resolve_block spin_outputs 0 spin p r Listing Direct 1 b
        (Some (TAtom "loop")) 13 Unique eq_refl)))
    end
  end.
Qed.

Lemma iteration ge m fuel name prev : fuel < 0 ->
  (name = TAtom "entry" \/ name = TAtom "loop") ->
  lreachable ge placement (state m fuel (Enter name prev)) (looping m (fuel-1) name).
Proof.
  intros Neg Name. assert (Test : (fuel =? 0) = false) by (apply Z.eqb_neq; lia).
  set (mid := state m (fuel-1) (Exec name [] (JGoto (To (TAtom "loop"))))).
  eapply rt_trans with (y := mid); apply rt_step.
  - eapply lstep_local with (s0 := empty) (s1 := empty) (s2 := empty)
      (c' := config_of placement mid); try apply loses_same; try reflexivity.
    + apply step_next. unfold step. cbn [config_of c_fuel c_frame frame_of with_store fr_at lf_at lc_fuel lc_frame].
      rewrite Test. destruct Name as [->| ->]; destruct prev; reflexivity.
    + split; [|intros; reflexivity]. intros n k _ [Def|Changed].
      * destruct Name as [->| ->]; contradiction.
      * exfalso. apply Changed. reflexivity.
  - eapply lstep_local with (s0 := empty) (s1 := empty) (s2 := empty)
      (c' := config_of placement (looping m (fuel-1) name)); try apply loses_same; try reflexivity.
    + apply step_next. reflexivity.
    + split; [|intros; reflexivity]. intros n k _ [Def|Changed].
      * contradiction.
      * exfalso. apply Changed. reflexivity.
Qed.

Definition cuts pc := match pc with 5%nat | 13%nat => true | _ => false end.
Definition site l pc := match lf_at (lc_frame l) with
  | Enter _ None => pc = 5%nat | _ => pc = 13%nat end.
Inductive invariant : machine -> lconfig -> machine -> Prop :=
| at_call w : caller (CallBounds 56 []) w -> invariant (initial w) (begin_call (objects w)) (initial w)
| at_loop s m fuel prev u : fuel < 0 -> invariant s (looping m fuel prev) u.

Theorem spin_selected rt hs ge : selected (entry_for (fun _ => None) caller program) owned result rt hs ge placement assembly.
Proof.
  apply (compose _ _ _ _ _ _ _ _ cuts site invariant).
  - intros s l pc u (_ & Site & Rep). apply tree_segment. destruct Rep as [w Ready|s m fuel prev u Neg].
    + change (pc = 5%nat) in Site. subst pc.
      bounds_of w Ready. prologue w 32. run_line ltac:(frame_access w). fall.
      exists (looping (objects w) (-2) (TAtom "entry")). split.
      * apply iteration; [lia|now left].
      * do 2 run_line ltac:(fail). apply leaf. split; [reflexivity|]. split; [reflexivity|constructor; lia].
    + change (pc = 13%nat) in Site. subst pc. run_line ltac:(fail).
      intros j E. rewrite spin_target in E. injection E as <-.
      exists (looping m (fuel-1) (TAtom "loop")). split.
      * apply iteration; [lia|now right].
      * apply leaf. split; [reflexivity|]. split; [reflexivity|constructor; lia].
  - intros name f xs m s pc ([Eq|[]] & i & w & Found & -> & -> & -> & Ready & _ & _ & Args) Entry.
    injection Eq as <-. destruct xs; [|contradiction].
    assert (Shape : option_map (fun j => (Amd64AuditInterface.symbol j, Amd64AuditInterface.bounds j))
      (Amd64AuditInterface.function_interface (Abi.module_symbols program) spin) =
      Some ("pizlonatedFIP1_spin", CallBounds 56 [])) by (vm_compute; reflexivity).
    rewrite Found in Shape. injection Shape as Name Size. rewrite Size in Ready. rewrite Name in Entry.
    change (Some 5%nat = Some pc) in Entry. injection Entry as <-.
    exists (mkFrame spin [] [] None (Enter (TAtom "entry") None)), empty, (-1).
    split; [reflexivity|]. split; [lia|]. split; [intros n k x _ Bad; discriminate|].
    split; [reflexivity|]. split; [reflexivity|exact (at_call _ Ready)].
Defined.

(** ## The three cuts of fetch

    The first block starts at line 14. Its only selected instruction
    includes both the check and the load. At line 28 the IR has taken
    both steps and the machine holds the result in R10. *)

Definition fetch_cuts pc := Nat.eqb pc 5 || Nat.eqb pc 14 || Nat.eqb pc 28.
Definition fetch_site l pc := match lf_at (lc_frame l) with
  | Enter _ _ => pc = 5%nat
  | pt => pc = (match pt with Exec _ [] _ => 28 | _ => 14 end)%nat /\
      exists pl rc lines, Abi.lower_function sy fetch = Some pl /\
        allocated_context sy fetch pl = Some rc /\ position outputs 0 fetch pl rc pt pc lines /\
        placed_at code pc lines
  end.

Lemma fetch_positions w x : fetch_site (checking w) 14 /\ fetch_site (after w 2 x) 28.
Proof.
  destruct (emitted_listing md outputs 0 fetch compiled eq_refl eq_refl)
    as (pl & rc & Lower & Context & Listing).
  let p := eval vm_compute in (Abi.lower_function sy fetch) in
  change (p = Some pl) in Lower. injection Lower as <-.
  match type of Context with ?lhs = _ => let c := eval vm_compute in lhs in
    change (c = Some rc) in Context end. injection Context as <-.
  match type of Listing with listing _ _ _ ?p ?r =>
    let bs := eval vm_compute in (fn_blocks fetch) in
    let es := eval vm_compute in (allocated_blocks p) in
    lazymatch bs with [?b] => lazymatch es with [?eb] =>
      set (g := Group (b_insts b) (Regs.eb_insts eb));
      assert (Match : aligned p b eb [g]) by
        (repeat split; constructor; [apply pair; reflexivity|constructor]);
      pose proof (executing outputs 0 fetch p r 0 b eb [] [g] eq_refl eq_refl Match) as Check;
      pose proof (executing outputs 0 fetch p r 0 b eb [g] [] eq_refl eq_refl Match) as Return
    end end
  end.
  split; split; try reflexivity;
    match type of Listing with listing _ _ _ ?p ?r => exists p, r end;
    (eexists; split; [reflexivity|]; split; [reflexivity|]).
  - split; [exact Check|].
    exact (position_lines _ _ _ _ _ Listing _ _ _ Check).
  - split; [exact Return|].
    exact (position_lines _ _ _ _ _ Listing _ _ _ Return).
Qed.

Inductive fetch_inv : machine -> lconfig -> machine -> Prop :=
| before_frame w : audit_caller limits w -> fetch_inv (initial w) (start w) (initial w)
| before_guard w u : audit_caller limits w -> heap_intact w u ->
    get_reg S64 RBP u = sp w - 8 -> read_at S64 (bytes u) (sp w - 16) = thread w ->
    get_reg S64 R10 u = root_word w RDX -> read_at S64 (bytes u) (sp w - 32) = root_word w RCX ->
    fetch_inv (initial w) (checking w) u
| before_return w u x : audit_caller limits w -> heap_intact w u ->
    get_reg S64 RBP u = sp w - 8 -> get_reg S64 R10 u = x ->
    fetch_inv (initial w) (after w 2 x) u.

Section Fetch.
Context (rt : linkage) (ge : genv).
Local Abbreviation proof_at w := (tree rt ge lo code fetch_cuts fetch_site fetch_inv (initial w) false).

Lemma setup w : audit_caller limits w -> proof_at w (start w) 5 (initial w).
Proof.
  intro Layout. bounds_of w Layout. prologue w 48. do 2 advance w.
  run_line ltac:(frame_access w). fall. exists (checking w). split; [apply enter_check|].
  run_line ltac:(fail). apply leaf. split; [reflexivity|]. split; [exact (proj1 (fetch_positions w 0))|].
  apply before_guard; [exact Layout| | | | |].
  - apply (outside_heap w (initial w)); [exact Layout| |reflexivity|].
    + exists (read_only w). split; [exact (proj1 (proj2 Layout))|].
      exact (entry_roots _ _ (proj1 Layout) RCX (or_introl eq_refl)).
    + intros a Stack Area. simplify_regs. fold (sp w).
      rewrite (wrap_small S64 (sp w - 8)) by lia. unfold write_at.
      repeat rewrite wrap_small by lia. repeat rewrite write_bytes_outside by (cbn; lia). reflexivity.
  - simplify_regs. fold (sp w). now rewrite wrap_small by lia.
  - simplify_regs. fold (sp w) (thread w). rewrite (wrap_small S64 (sp w - 8)) by lia.
    repeat rewrite wrap_small by lia. rewrite read_write_at_apart by (cbn; lia).
    replace (sp w - 8 + -8) with (sp w - 16) by lia. rewrite read_write_at_same. now apply wrap_small.
  - simplify_regs. unfold root_word, get_reg. now rewrite wrap_wrap.
  - simplify_regs. fold (sp w). rewrite (wrap_small S64 (sp w - 8)) by lia.
    repeat rewrite wrap_small by lia. replace (sp w - 8 + -24) with (sp w - 32) by lia.
    rewrite read_write_at_same. unfold root_word, get_reg. now rewrite wrap_wrap.
Qed.

Lemma epilogue w u x : audit_caller limits w -> heap_intact w u ->
  get_reg S64 RBP u = sp w - 8 -> get_reg S64 R10 u = x -> proof_at w (after w 2 x) 28 u.
Proof.
  intros Layout (ro & Data & _) Frame Value. bounds_of w Layout. do 3 advance w.
  run_line ltac:(frame_access w).
  exists (after w 2 x), (Ret (WInt x)). split; [apply rt_refl|].
  split; [apply returned_ir; rewrite <- Value; apply get_reg_range|]. split; [exact I|].
  exists (SelectFootprint.plain (fun _ => True)),ro, (arrays_of (initial w)). split.
  - apply heap_on_all. apply (heap_outside _ _ _ u); auto.
  - split.
    + repeat rewrite get_set_reg_other by discriminate. rewrite get_reg_set_flags, get_64_set_32.
      rewrite Z.lxor_nilpotent. reflexivity.
    + simplify_regs. rewrite <- Value. unfold get_reg. now rewrite wrap_wrap.
Qed.

Lemma load_word w u : audit_caller limits w -> heap_intact w u ->
  get_reg S64 RBP u = sp w - 8 -> get_reg S64 RAX u = root_word w RDX ->
  verdict w = Some ok -> proof_at w (checking w) 27 u.
Proof.
  intros Layout Heap Frame Addr Pass.
  assert (Address : Amd64Step.effective_address (Amd64Step.mkAddress RAX 0) u = root_word w RDX).
  { unfold Amd64Step.effective_address. cbn [Amd64Step.address_base Amd64Step.address_displacement].
    rewrite Addr, Z.add_0_r. unfold root_word, get_reg. now rewrite wrap_wrap. }
  pose proof Heap as (ro & Data & Root).
  assert (Member : authority w RCX = CNone \/ exists i, authority w RCX = object_cap i (ro i) /\ True).
  { clear -Root. destruct Root as [|i obj Found]; [now left|right; exists i; auto]. }
  pose proof (SelectScalar.retained_grants _ _ _ _ _ _ _ _ 8 Read (heap_on_all _ _ _ _ Data)
    (or_introl (or_introl (conj Root Member))) ltac:(lia) (byte_alignment _ _ _ _ _ _ Pass)) as Grant.
  run_line ltac:(cbv zeta; rewrite Address; right; exists (TAtom "p"), (root_word w RDX), (authority w RCX);
    split; [now left|]; split; [change (lookup (TAtom "p") (view pm (homes w)) = Some (argument w));
      unfold view, homes; rewrite temps; cbn [flat_map fst snd];
      rewrite pointer_home; reflexivity|exact Grant]).
  fall. set (x := read_at S64 (bytes u) (root_word w RDX)). exists (after w 2 x). split.
  - eapply rt_trans; apply rt_step; [now apply checked_ir|].
    apply load_ir; [exact Pass|].
    symmetry. exact (proj2 (scalar_load _ _ _ _ _ _ _ S64 8 Data Root Pass)).
  - apply leaf. split; [reflexivity|]. split; [exact (proj2 (fetch_positions w x))|].
    apply before_return; [exact Layout| |now rewrite get_set_reg_other by discriminate|].
    { apply (outside_heap w u _ Layout Heap); reflexivity. }
    rewrite get_set_reg_same by easy. rewrite Address. now rewrite wrap_small by apply read_at_range.
Qed.

Lemma reporter w u : audit_caller limits w -> heap_intact w u ->
  get_reg S64 RAX u = root_word w RDX -> get_reg S64 RCX u = root_word w RCX ->
  get_reg S64 RBP u = sp w - 8 -> read_at S64 (bytes u) (sp w - 16) = thread w ->
  (exists reason, verdict w = Some (RTrap reason)) -> proof_at w (checking w) 37 u.
Proof.
  intros Layout Heap Addr Base Frame Saved Fail. bounds_of w Layout. do 10 advance w.
  run_line ltac:(fail). apply finish_ir. split.
  - eapply outside_heap; [exact Layout|exact Heap|reflexivity|]. intros a Stack RecordArea.
    simplify_regs. rewrite Frame. replace (sp w - 8 + -8) with (sp w - 16) by lia.
    rewrite (wrap_small S64 (sp w - 16)) by lia. rewrite Saved.
    rewrite (wrap_small S64 _ Thread), (wrap_small S64 (thread w + 16)) by lia.
    unfold write_at. rewrite write_bytes_outside by (cbn; lia).
    rewrite (wrap_small S64 (sp w - 8 + -32)), (wrap_small S64 (sp w - 8 + -40)) by lia.
    repeat rewrite write_bytes_outside by (cbn; lia). reflexivity.
  - split; [exact Fail|]. split; simplify_regs; unfold root_word, get_reg in *;
      rewrite wrap_wrap; assumption.
Qed.

(** The processor needs permission to read the object header even
    when the check will fail. RCX holds the same lower bound on
    every line, so we can use it to justify that read. *)
Definition guard_safe w line := forall u, get_reg S64 RCX u = root_word w RCX ->
  permitted_line lo (initial w) (checking w) u line /\
  forall h dst t, procedure_step rt h line u = Some (Continue dst,t) ->
    get_reg S64 RCX t = root_word w RCX.

Lemma guard_tree w body pc u : (16 <= pc /\ pc + List.length body <= 27)%nat ->
  placed_at code pc body -> Forall shared_line body -> Forall instruction_only body ->
  Forall (guard_safe w) body -> get_reg S64 RCX u = root_word w RCX ->
  (forall hs, exists dst t next, run_check hs body u = Some (dst,t) /\
    resume_pc code (pc + List.length body) dst = Some next /\
    proof_at w (checking w) next t /\ fetch_cuts next = false) ->
  proof_at w (checking w) pc u.
Proof.
  intros Range Here Shared. revert pc u Range Here.
  induction Shared as [|line body Same Rest IH]; intros pc u Range Here Instr Safe Base Run.
  - destruct (Run (fun _ _ => false)) as (dst & t & next & Step & Next & Finish & _).
    injection Step as <- <-. rewrite Nat.add_0_r in Next. injection Next as <-. exact Finish.
  - apply Forall_cons_iff in Instr as [InsOnly More]. apply Forall_cons_iff in Safe as [One Later].
    destruct (One u Base) as [Access Keep]. destruct (placed_tail _ _ _ _ Here) as [At Tail].
    destruct line as [| |op suffix args|]; try contradiction.
    eapply line_rule; [exact At|exact Access|]. intro h.
    destruct (check_step h (Ins op suffix args) u) as [[[name|] t]|] eqn:Step.
    + rewrite (arrived_check_step rt _ _ _ _ _ Same Step).
      destruct (Run (fun _ => h)) as (d & v & next & Go & Next & Finish & C).
      cbn [run_check] in Go. rewrite Step in Go. injection Go as <- <-.
      intros j Eq. change (label_pc code name = Some j) in Eq.
      change (label_pc code name = Some next) in Next. rewrite Next in Eq. injection Eq as <-.
      eexists. split; [apply rt_refl|]. now rewrite C.
    + pose proof (arrived_check_step rt _ _ _ _ _ Same Step) as Go. rewrite Go. stay.
      cbn [List.length] in Range.
      assert (C : fetch_cuts (S pc) = false).
      { unfold fetch_cuts. rewrite !orb_false_iff, !Nat.eqb_neq. lia. }
      rewrite C. apply IH; [lia|exact Tail|exact More|exact Later|exact (Keep _ _ _ Go)|].
      intro hs. destruct (Run (fun i => match i with O => h | S k => hs k end))
        as (d & v & next & Result & Next & Finish).
      cbn [run_check] in Result. rewrite Step in Result. exists d,v,next. split; [exact Result|].
      cbn [List.length] in Next. rewrite Nat.add_succ_r in Next. now split.
    + destruct (Run (fun _ => h)) as (d & v & next & Go & _).
      cbn [run_check] in Go. rewrite Step in Go. discriminate.
Qed.

Definition guard := guard_lines cx None 8 Read 8.
Definition prefix_guard := firstn 4 guard.

Local Ltac guard_line :=
  match goal with |- guard_safe ?w ?line =>
    let dec := eval vm_compute in (audit_decode line) in
    lazymatch dec with Some ?o =>
      intros u Base; split;
      [exists o; split; [reflexivity|]; intros addr n need Touch;
        first [discriminate Touch | injection Touch as <- <- <-]|
       intros h dst t Step; rewrite (audit_decode_sound rt h line o u eq_refl) in Step;
       cbn [audit_step Amd64Step.step Amd64Step.source_value Amd64Step.binary_writes] in Step;
       try match type of Step with context [if Amd64Step.accessible ?sz ?a ?v then _ else _] =>
         destruct (Amd64Step.accessible sz a v); [|discriminate] end;
       injection Step as _ <-; simplify_regs; exact Base]
    end
  end.

Lemma prefix_safe w : Forall (guard_safe w) prefix_guard.
Proof. unfold prefix_guard. let body := eval vm_compute in (firstn 4 guard) in
  change (Forall (guard_safe w) body). repeat apply Forall_cons; [guard_line..|constructor].
Qed.

Lemma whole_safe w : well_placed limits w -> root_word w RCX <> 0 -> Forall (guard_safe w) guard.
Proof.
  intros Layout Nonzero. pose proof (entry_roots _ _ Layout RCX (or_introl eq_refl)) as Root.
  assert (Found : exists obj, object_region (root_id w RCX) (m_regions (objects w)) = Some obj).
  { revert Nonzero. unfold root_id. destruct Root as [|key reg F]; [congruence|]. unfold object_cap. destruct (read_only w key); eauto. }
  destruct Found as [obj Found].
  pose proof (lower_range _ _ _ _ (entry_headers _ _ Layout _ _ Found)) as Range.
  pose proof (root_address _ _ _ Layout (or_introl eq_refl)) as EqRoot. rewrite EqRoot in Range.
  let body := eval vm_compute in guard in change (Forall (guard_safe w) body).
  repeat apply Forall_cons; [guard_line..|constructor].
  left. right. right. exists (root_id w RCX), obj. split; [exact Found|]. left. split; [reflexivity|].
  simplify_regs. rewrite Base. fold (root_word w RCX). change (operand_size S64) with 8.
  rewrite wrap_small by (change (size_modulus S64) with (2^64); lia). lia.
Qed.

(** A null lower bound takes the first failure branch. For that case
    we stop the guard proof before the header read, since the caller
    owns no header at address zero. *)
Lemma checked_body w u : well_placed limits w -> heap_intact w u ->
  get_reg S64 RAX u = root_word w RDX -> get_reg S64 RCX u = root_word w RCX ->
  exists body pass, (body = guard \/ body = prefix_guard /\ pass = false) /\
    Forall (guard_safe w) body /\ access_decision (verdict w) = Some pass /\
    decides body u (Amd64Access.failure_label_aligned cx 8 Read 8) pass.
Proof.
  intros Layout (mask & Data & Root) Addr Base.
  pose proof (headers _ _ _ _ Data) as Headers.
  pose proof (headers_at_operand _ _ _ _ _ _ Headers Root eq_refl eq_refl Base) as Input.
  destruct (Z.eq_dec (root_word w RCX) 0) as [Zero|Nonzero].
  - exists prefix_guard, false. split; [right; auto|]. split; [apply prefix_safe|]. split.
    + unfold verdict. revert Zero. destruct Input as [|base obj ro Header Found].
      * reflexivity.
      * pose proof (lower_range _ _ _ _ Header). lia.
    + pose proof (base_decides u (Amd64Access.failure_label_aligned cx 8 Read 8)) as Test.
      rewrite Base, Zero in Test. exact Test.
  - destruct (guard_decides cx u _ _ _ _ None 8 Read 8 ltac:(unfold supported_check; lia)
      Input Addr Base I) as (pass & Decision & Branch).
    exists guard, pass. split; [now left|]. split; [now apply whole_safe|now split].
Qed.

Lemma guard_start w u : audit_caller limits w -> heap_intact w u ->
  get_reg S64 RAX u = root_word w RDX -> get_reg S64 RCX u = root_word w RCX ->
  get_reg S64 RBP u = sp w - 8 -> read_at S64 (bytes u) (sp w - 16) = thread w ->
  proof_at w (checking w) 16 u.
Proof.
  intros Layout Heap Addr Base Frame Saved.
  destruct (checked_body _ _ (proj1 Layout) Heap Addr Base) as (body & pass & Shape & Safe & Decision & Branch).
  assert (Part : forall P : line -> Prop, Forall P guard -> Forall P body).
  { intros P All. destruct Shape as [->|[-> _]]; [exact All|].
    unfold prefix_guard. rewrite <- (firstn_skipn 4 guard) in All. now apply Forall_app in All as [All _]. }
  apply (guard_tree w body); [| |apply Part, shared_guard|apply Part, guard_instructions|exact Safe|exact Base|].
  - destruct Shape as [->|[-> _]]; vm_compute; split; lia.
  - destruct Shape as [->|[-> _]].
    + exact (placed_in_piece (firstn 16 code) guard (skipn 27 code)).
    + exact (placed_in_piece (firstn 16 code) prefix_guard (skipn 20 code)).
  - intro hs. destruct (Branch hs) as (t & Run & Bytes & Map & Reg).
    assert (Intact : heap_intact w t).
    { apply (outside_heap w u t Layout Heap Map). intros. now rewrite Bytes. }
    assert (Keep : forall r, r <> RDX -> get_reg S64 r t = get_reg S64 r u).
    { intros r Ne. unfold get_reg. now rewrite Reg. }
    destruct (verdict w) as [[[]|reason|reason]|] eqn:Answer; try discriminate Decision;
      injection Decision as <-.
    + destruct Shape as [->|[_ Bad]]; [|discriminate].
      eexists _, t, 27%nat. split; [exact Run|]. split; [reflexivity|]. split; [|reflexivity].
      apply load_word; try assumption; now rewrite Keep by discriminate.
    + eexists _, t, 37%nat. split; [exact Run|]. split; [reflexivity|]. split; [|reflexivity].
      apply reporter; try assumption; try (now rewrite Keep by discriminate).
      * now rewrite Bytes.
      * now exists reason.
Qed.

Lemma fused w u : audit_caller limits w -> heap_intact w u ->
  get_reg S64 RBP u = sp w - 8 -> read_at S64 (bytes u) (sp w - 16) = thread w ->
  get_reg S64 R10 u = root_word w RDX -> read_at S64 (bytes u) (sp w - 32) = root_word w RCX ->
  proof_at w (checking w) 14 u.
Proof.
  intros Layout Heap Frame Saved Addr Base. bounds_of w Layout. do 2 advance w.
  apply guard_start; [exact Layout| | | | |exact Saved].
  - apply (outside_heap w u _ Layout Heap); reflexivity.
  - simplify_regs. rewrite Addr. unfold root_word, get_reg. now rewrite wrap_wrap.
  - simplify_regs. rewrite Frame. replace (sp w - 8 + -24) with (sp w - 32) by lia.
    rewrite (wrap_small S64 (sp w - 32)) by lia. rewrite Base. unfold root_word, get_reg.
    now rewrite wrap_wrap.
  - simplify_regs. exact Frame.
Qed.

Theorem fetch_by_segments hs : selected (entry_for (fun _ => None) audit_caller md) owned result rt hs ge lo code.
Proof.
  apply (compose _ _ _ _ _ _ _ _ fetch_cuts fetch_site fetch_inv).
  - intros s l pc u (_ & Site & Rep). apply tree_segment. destruct Rep.
    + change (pc = 5%nat) in Site. subst pc. now apply setup.
    + destruct Site as [-> _]. now apply fused.
    + destruct Site as [-> _]. now apply epilogue.
  - intros name f xs m s pc. rewrite fetch_entry. intros (-> & -> & w & Ready & -> & -> & ->) Entry.
    change (Some 5%nat = Some pc) in Entry. injection Entry as <-.
    exists (first w), (homes w), (-1). split; [reflexivity|]. split; [lia|].
    split; [apply loaded_argument|]. split; [reflexivity|]. split; [reflexivity|now apply before_frame].
Defined.
End Fetch.

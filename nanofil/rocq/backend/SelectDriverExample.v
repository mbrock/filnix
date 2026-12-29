(** One function returns two and the other loops forever. Both set
    up the same stack frame. We can check the loop one iteration at
    a time because no iteration changes the frame. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AllocatedHome Amd64StaticUsesLines Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler
  Amd64Compiled Amd64LoopGuard Amd64EmitSetup Amd64Survives Amd64File Located LocatedAllocation Gimso
  SelectRep SelectFile SelectFragment SelectLayout SelectMoves SelectEntry SelectReturn SelectDriver.
From Backend Require SelectGate SelectSegmentsExample SelectFileExample Fuse SelectHomes.
From Nanofil Require IRNotation.
Import ListNotations.
#[local] Existing Instance OpenIR.E_safe.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition closed_link (rt : linkage) code (_ : addresses rt code) (_ : Syntax.module) (_ : genv) := True.
Definition closed_sites (rt : linkage) code (_ : addresses rt code) (_ : Syntax.module) (_ : function_call) := True.

Definition prefix name := setup_lines SelectGate.rc ++
  [ins "mov" "q" [reg "rdi"; mem (-8) "rbp"]; label name].

(** The final store is the last opportunity to take located steps
    before the block label. The two examples supply different paths
    from the initial frame to the first instruction that emits code. *)
Lemma open_frame {rt code} (a : addresses rt code) hs ge lo cut rel c l next w name :
  call_machine c = initial w -> caller (CallBounds 56 []) w -> stack_inputs (call_function c) w ->
  placed_at code 5 (prefix name) -> lreachable ge lo l next ->
  (forall j, (5 < j < 12)%nat -> cut j = false) -> cut 12%nat = true ->
  (forall u, opened SelectGate.rc (initial w) u ->
    rel c next 12%nat (set_bytes (write_at S64 (bytes u) (sp w - 16) (thread w)) u)) ->
  segment FileCall.owned (FileCall.result (fun _ => None)) a hs ge lo cut rel c false l 5 (initial w).
Proof.
  intros Initial Call Inputs Here Path Interior Cut End.
  refine (placed_segment FileCall.owned (FileCall.result (fun _ => None)) a hs c ge lo cut rel
    (fun dst last v => dst = None /\ rel c last 12%nat v) 12 l _ (prefix name) 5 l (initial w)
    (rt_refl _ _ _) Here eq_refl Interior _).
  - intros dst last v j _ [-> R] E. change (j = 12%nat) in E. subst j. now split.
  - apply (setup a c ge lo l SelectGate.rc (CallBounds 56 []) w _ _ 5 (initial w) Initial Call eq_refl
      ltac:(change (0 <= 32); lia) eq_refl ltac:(repeat split)).
    intros u Open. set (addr := mkAddress RBP (-8)).
    assert (Addr : effective_address addr u = sp w - 16).
    { pose proof (call_extent _ _ (proj1 Call)) as Range. change (8 <= 56 <= sp w) in Range.
      pose proof (call_top _ _ (proj1 Call)). unfold effective_address,addr.
      cbn [address_base address_displacement]. rewrite (opened_bp _ _ _ Open).
      unfold stack. fold (sp w). rewrite wrap_small by lia. lia. }
    assert (Map : mapped u = mapped (call_machine c)) by (rewrite Initial; exact (opened_map _ _ _ Open)).
    assert (Slot : writable SelectGate.rc (call_machine c) (effective_address addr u)).
    { rewrite Initial, Addr. left. change (sp w - 8 - 32 <= sp w - 16 /\ sp w - 16 + 8 <= sp w). lia. }
    destruct (transfer_access c l w SelectGate.rc (CallBounds 56 []) Initial (caller_space _ _ Call) eq_refl (outer_inputs _ _ Inputs) u S64 _ Write
      Map (conj eq_refl Slot)) as [Own Safe].
    destruct (decoded_move a c lo l u (set_bytes (write_at S64 (bytes u) (effective_address addr u)
      (get_reg S64 RDI u)) u) "mov" "q" [reg "rdi";mem (-8) "rbp"] (IStore S64 RDI addr)
      (or_introl eq_refl) eq_refl ltac:(intros p n r E; injection E as <- <- <-; exact Own)
      ltac:(intro h; cbn [Amd64Step.step]; now rewrite Safe)) as (op & z & xs & Eq & Permit & Step).
    injection Eq as <- <- <-. split; [exact Permit|]. intro h. rewrite Step.
    exists next. split; [exact Path|]. left. split; [reflexivity|]. split; [reflexivity|].
    rewrite Addr, (opened_regs _ _ _ Open RDI) by discriminate. now apply End.
Qed.

Local Ltac prefix_here :=
  intros k line At; do 7 (destruct k; [injection At as <-; reflexivity|]); destruct k; discriminate.

Local Ltac interior :=
  intros j Range; assert (H : j = 6%nat \/ j = 7%nat \/ j = 8%nat \/ j = 9%nat \/ j = 10%nat \/ j = 11%nat) by lia;
  destruct H as [->|[->|[->|[->|[->| ->]]]]]; reflexivity.

(** ## Returning a constant

    Even a function that returns a constant has to find its way back
    to the caller. We show that it can still read the frame pointer
    and return address that it saved on the stack. *)
Import SelectGate SelectGate.Source.

Definition constants (_ : Syntax.module) x := match action x with
  | Entry => true
  | Terminator _ eb => match eb_jump eb with
      | EJumpPlain (PReturnValue _ (Const _) _) => true
      | _ => false end
  | _ => false end.

Definition first := Item 0 f pl rc Entry.
Definition last := Item 0 f pl rc (Terminator 0 SelectGate.emitted).

Lemma gate_items : items md = [first;last].
Proof. vm_compute. reflexivity. Qed.

Lemma listed : listing outputs 0 f pl rc.
Proof.
  destruct (emitted_listing md outputs 0 f compiled eq_refl eq_refl) as (p & r & P & R & Listing).
  change (Abi.lower_function sy f = Some p) in P. rewrite plan_ok in P. injection P as <-.
  change (allocated_context sy f pl = Some r) in R. rewrite context_ok in R. now injection R as <-.
Qed.

Section Gate.
Context {rt : linkage} (a : addresses rt code) (hs : nat -> nat -> havoc) (ge : genv).

Inductive invariant : function_call -> lconfig -> machine -> Prop :=
| incoming w : returns_outside a (call w) -> caller (bounds spec) w ->
    invariant (call w) (entry (objects w)) (initial w)
| outgoing w u : returns_outside a (call w) -> caller (bounds spec) w ->
    (represents md (initial w) (returning (objects w)) u /\
      exists K ro arrays, private_heap (initial w) K (objects w) ro arrays u) -> backed (call w) u ->
    invariant (call w) (returning (objects w)) u.

Lemma constant_step w u : returns_outside a (call w) -> caller (bounds spec) w ->
  (represents md (initial w) (returning (objects w)) u /\
      exists K ro arrays, private_heap (initial w) K (objects w) ro arrays u) -> backed (call w) u ->
  segment FileCall.owned (FileCall.result (fun _ => None)) a hs ge lo (SelectDriver.cuts outputs md)
    (SelectDriver.rep outputs md (fun c l _ => invariant c l)) (call w) false (returning (objects w)) 12 u.
Proof.
  intros Ready Caller [State Heap] M.
  refine (position_segment (FileCall.result (fun _ => None)) md (call w) rt hs ge lo outputs 0 f pl rc (entry (objects w)) _ 12 lines u
    (fun _ _ => False) _ _ a (fun _ => True) listed (placed_return _) _ (enter ge _) M State _ _ I _ _).
  - discriminate.
  - refine (scalar_return (functions:=fun _ => None) md (call w) a ge lo rc f st [] (TAtom "start") (objects w) (-2) u (Const 2) 2 false []
      (ex_intro _ _ eq_refl) _ _ eq_refl eq_refl Ready eq_refl (rt_refl _ _ _) _).
    + exists pl. exact (conj plan_ok context_ok).
    + assert (Image : exists im, SelectInstall.saved_image rc im = true).
      { assert (Ok : SelectHomes.checked_image f pl rc = true) by reflexivity.
        unfold SelectHomes.checked_image in Ok. destruct (SelectHomes.final_image _ _ _) as [im|]; [|discriminate].
        exists im. now apply andb_true_iff in Ok as [Ok _]. }
      destruct Image as [im Saved]. refine (SelectHomes.exit_image rc (call w) w (incoming_registers pl) u im
        _ eq_refl Saved _ eq_refl (caller_space _ _ Caller) M); vm_compute; discriminate.
    + destruct Heap as (K & ro & arrays & Kept). exists K,ro,arrays. split; [exact Kept|].
      intros v _ _ _ _ Result _ _. exact Result.
  - intros line _ h pc op before j after _ _ _. exact I.
  - intros j H. unfold SelectDriver.cuts. rewrite gate_items.
    change (((Nat.eqb j 5 || false) || ((Nat.eqb j 12 || false) || false))%bool = false).
    rewrite !orb_false_r. apply orb_false_iff. split; apply Nat.eqb_neq; lia.
  - intros dst l v j _ [].
Qed.

Lemma rootless T w : caller_for T (fun _ _ => True) (CallBounds 56 []) w -> caller (CallBounds 56 []) w.
Proof.
  intros [[Extent Aligned Top Thread Apart _] Rest]. split; [|exact Rest].
  constructor; try assumption. intros r [].
Qed.

Lemma gate_family : family_sound constants FileCall.ready FileCall.owned (FileCall.result (fun _ => None)) closed_sites md outputs a hs ge
  (fun c l _ => invariant c l).
Proof.
  constructor.
  - intros [name fn args m s] pc [T [[Member (i & w & Spec & Name & Mem & Machine & Call & _ & _ & Args)] _]] [Outside _] At.
    change (In (IFunc fn) [IFunc f]) in Member. destruct Member as [E|[]]. injection E as <-.
    change (function_interface sy f = Some i) in Spec. rewrite interface_ok in Spec. injection Spec as <-.
    change (name = "pizlonatedFIP2_f") in Name. change (m = objects w) in Mem.
    change (s = initial w) in Machine. subst name m s. destruct args; [|contradiction].
    change (Some 5%nat = Some pc) in At. injection At as <-.
    exists (Semantics.mkFrame f [] [] None (Enter (TAtom "start") None)), st, (-1).
    split; [reflexivity|]. split; [lia|]. split; [intros n k x _ H; discriminate|].
    split; [vm_compute; reflexivity|]. split; [|exact (incoming w Outside (rootless T w Call))].
    exists first. split; [rewrite gate_items; now left|]. split; [reflexivity|]. split; [exact listed|].
    split; [reflexivity|]. now exists first_block, [].
  - intros x c l pc u _ (Member & _ & _ & Pos) _ _ State.
    rewrite gate_items in Member. destruct State as [w Ready Call|w u Ready Call State M].
    + destruct Member as [<-|[<-|[]]]; [|contradiction]. destruct Pos as [-> _].
      refine (open_frame a hs ge lo _ _ (call w) _ (returning (objects w)) w ".Lf.start"
        eq_refl Call _ _ (enter ge _) _ _ _).
      * intros i H. contradiction.
      * prefix_here.
      * unfold SelectDriver.cuts. rewrite gate_items. interior.
      * vm_compute. reflexivity.
      * intros v Open. split.
        -- exists last. split; [rewrite gate_items; right; left; reflexivity|]. split; [reflexivity|]. split; [exact listed|].
           split; [reflexivity|]. exists first_block,[],[]. repeat split; constructor.
        -- apply outgoing; [exact Ready|exact Call| |intros p _; exact (f_equal (fun m => m p) (opened_map _ _ _ Open))].
           apply established; [exact Call| |exact (opened_map _ _ _ Open)|exact (opened_bp _ _ _ Open)| |].
           ++ cbn [bytes set_bytes]. now rewrite (opened_bytes _ _ _ Open).
           ++ unfold stack. rewrite get_reg_set_bytes. change (stack v = sp w - 40).
              pose proof (opened_sp _ _ _ Open) as SP. change (stack v = sp w - 8 - 32) in SP. lia.
           ++ intros r Saved. rewrite get_reg_set_bytes. apply (opened_regs _ _ _ Open);
                destruct Saved as [<-|[<-|[<-|[<-|[<-|[]]]]]]; discriminate.
    + destruct Member as [<-|[<-|[]]]; [contradiction|]. destruct Pos as [-> _]. now apply constant_step.
Qed.
End Gate.

Lemma gate_selection program assembly rt (a : line_addresses rt assembly) hs ge :
  Gimso.validated program -> SelectGate.covered program -> compiles_to_amd64 program assembly ->
  environment_of program rt ge -> honest rt -> closed_link rt assembly a program ge ->
  inhabited (SelectFile.selected (fun c => FileCall.ready program c /\ returns_outside a c /\ closed_sites rt assembly a program c)
    FileCall.owned (FileCall.result (fun _ => None)) a hs ge (layout_of program)).
Proof.
  intros V Eq Built Env Honest Link. unfold SelectGate.covered in Eq. subst program.
  refine (driver constants honest FileCall.ready FileCall.owned (FileCall.result (fun _ => None)) closed_link closed_sites md _ assembly rt a hs ge V _ Built Env Honest Link).
  - intros os runtime addr choices env _ _ Done _ _ _ _. rewrite compiled in Done. injection Done as <-.
    eexists. apply gate_family.
  - destruct (covered_allocates md eq_refl) as [P R]. refine (conj P (conj R _)). vm_compute. reflexivity.
Qed.

Theorem gate_safe : memory_safe OpenIR.E_safe honest FileCall.ready FileCall.owned closed_link closed_sites md code.
Proof.
  exact (GIMSO_library SelectGate.covered honest FileCall.ready FileCall.owned (FileCall.result (fun _ => None))
    closed_link closed_sites covered_allocates gate_selection md code SelectGate.validated eq_refl builds).
Qed.

Theorem gate_outcomes : preserves_outcomes OpenIR.E_safe honest FileCall.ready (FileCall.result (fun _ => None)) closed_link closed_sites md code.
Proof.
  exact (partial_correctness_library SelectGate.covered honest FileCall.ready FileCall.owned (FileCall.result (fun _ => None))
    closed_link closed_sites covered_allocates gate_selection md code SelectGate.validated eq_refl builds).
Qed.

(** ## A back edge

    The processor reaches the loop by falling through from the entry
    block. It then jumps to the very instruction it just ran. We show
    that the same argument applies every time it comes back. *)
Import SelectSegmentsExample SelectSegmentsExample.IR.

Definition branches (_ : Syntax.module) x := match action x with
  | Entry | BlockEntry _ _ => true
  | Terminator _ eb => match eb_jump eb with
      | EJumpPlain (PJump (JGoto _)) => true
      | _ => false end
  | _ => false end.

Example rejects_branch : all_in_family constants program = false.
Proof. vm_compute. reflexivity. Qed.

Local Ltac extract term := let value := eval vm_compute in term in
  lazymatch value with Some ?x => exact x end.
Definition plan2 : plan.
Proof. extract (Abi.lower_function (Abi.module_symbols program) spin). Defined.
Definition ctx2 : rctx.
Proof. extract (allocated_context (Abi.module_symbols program) spin plan2). Defined.
Definition begin2 := Item 0 spin plan2 ctx2 Entry.
Definition jump2 n := Item 0 spin plan2 ctx2 (Terminator n (nth n (allocated_blocks plan2) SelectGate.emitted)).

Definition back := Item 0 spin plan2 ctx2 (BlockEntry 1 (nth 1 (allocated_blocks plan2) SelectGate.emitted)).

Lemma loop_items : items program = [begin2; jump2 0; back; jump2 1].
Proof. vm_compute. reflexivity. Qed.

Lemma loop_built : force_pieces (module_code_allocated program) = Some spin_outputs.
Proof. vm_compute. reflexivity. Qed.

Lemma loop_listed : listing spin_outputs 0 spin plan2 ctx2.
Proof.
  destruct (emitted_listing program spin_outputs 0 spin loop_built eq_refl eq_refl) as (p & r & P & R & Listing).
  assert (Plan : Abi.lower_function (Abi.module_symbols program) spin = Some plan2) by (vm_compute; reflexivity).
  rewrite Plan in P. injection P as <-.
  assert (Context : allocated_context (Abi.module_symbols program) spin plan2 = Some ctx2) by (vm_compute; reflexivity).
  rewrite Context in R. now injection R as <-.
Qed.

Definition loop_inv c l (_ : nat) u := call_function c = spin /\ SelectSegmentsExample.invariant (call_machine c) l u.

Lemma loop_site m fuel prev pc : pc = 12%nat \/ pc = 13%nat ->
  (exists b t, In b (fn_blocks spin) /\ b_label b = prev /\
    In t (jump_targets (b_jump b)) /\ edge_label t = TAtom "loop") ->
  SelectDriver.site spin_outputs program back (looping m fuel prev) pc.
Proof.
  intros At Edge. split; [rewrite loop_items; right; right; left; reflexivity|]. split; [reflexivity|].
  split; [exact loop_listed|]. split.
  - destruct At as [->| ->]; [right|left]; reflexivity.
  - split; [|now split]. let bs := eval vm_compute in (fn_blocks spin) in
    lazymatch bs with [_; ?b] => exact (entering spin_outputs 0 spin plan2 ctx2 1 b (Some prev) eq_refl) end.
Qed.

Lemma loop_family {rt} (a : addresses rt (output_lines spin_outputs)) hs ge :
  family_sound branches FileCall.ready FileCall.owned (FileCall.result (fun _ => None)) closed_sites program spin_outputs a hs ge loop_inv.
Proof.
  constructor.
  - intros [name fn args m s] pc [T [[Member (i & w & Spec & Name & Mem & Machine & Call & _ & _ & Args)] _]] _ At.
    change (In (IFunc fn) [IFunc spin]) in Member. destruct Member as [E|[]]. injection E as <-.
    assert (Shape : option_map (fun j => (symbol j, bounds j)) (function_interface (Abi.module_symbols program) spin) =
      Some ("pizlonatedFIP1_spin", CallBounds 56 [])) by (vm_compute; reflexivity).
    change (function_interface (Abi.module_symbols program) spin = Some i) in Spec.
    rewrite Spec in Shape. injection Shape as Label Size. rewrite Size in Call. apply rootless in Call.
    change (name = symbol i) in Name. rewrite Label in Name. change (m = objects w) in Mem.
    change (s = initial w) in Machine. subst name m s. destruct args; [|contradiction].
    change (Some 5%nat = Some pc) in At. injection At as <-.
    exists (Semantics.mkFrame spin [] [] None (Enter (TAtom "entry") None)), empty, (-1).
    split; [reflexivity|]. split; [lia|]. split; [intros n k x _ H; discriminate|].
    split; [vm_compute; reflexivity|]. split; [|exact (conj eq_refl (at_call w Call))].
    exists begin2. split; [rewrite loop_items; now left|]. split; [reflexivity|]. split; [exact loop_listed|].
    split; [reflexivity|]. eexists. eexists. split; reflexivity.
  - intros x c l pc u _ (Member & _ & _ & Pos) Cut _ [Fn State]. rewrite loop_items in Member.
    remember (call_machine c) as s eqn:Initial in State. destruct State as [w Call|s m fuel prev u Neg].
    + destruct Member as [<-|[<-|[<-|[<-|[]]]]]; try contradiction. destruct Pos as [-> _].
      refine (open_frame a hs ge placement _ _ c _ (looping (objects w) (-2) (TAtom "entry")) w ".Lspin.entry"
        (eq_sym Initial) Call _ _ _ _ _ _).
      * rewrite Fn. intros i H. contradiction.
      * prefix_here.
      * apply iteration; [lia|now left].
      * unfold SelectDriver.cuts. rewrite loop_items. interior.
      * vm_compute. reflexivity.
      * intros v Open. split; [exists back; apply loop_site; [now left|]|split; [exact Fn|constructor; lia]].
        exists (nth 0 (fn_blocks spin) first_block),(To (TAtom "loop")). split; [now left|].
        split; [reflexivity|]. split; [now left|reflexivity].
    + destruct Member as [<-|[<-|[<-|[<-|[]]]]]; try contradiction.
      destruct Pos as (At & _ & _ & Edge). change (pc = 13%nat \/ S pc = 13%nat) in At.
      assert (Cases : pc = 12%nat \/ pc = 13%nat) by lia.
      assert (Back : SelectDriver.cuts spin_outputs program 13 = true) by (vm_compute; reflexivity).
      destruct Cases as [->| ->].
      * eapply SelectFile.skip_label with (name:=".Lspin.loop"); [reflexivity|].
        rewrite Back.
        apply SelectFile.leaf. split; [exists back; apply loop_site; [now right|exact Edge]|]. split; [exact Fn|constructor; exact Neg].
      * eapply SelectFile.line_rule with (op:="jmp") (suffix:=None) (args:=[sym ".Lspin.loop"]); [reflexivity| |].
        -- exists (Basic (Jump None ".Lspin.loop")). split; [reflexivity|].
           intros p n need Touch. rewrite file_attempted_basic in Touch. discriminate.
        -- intro h. assert (Step : file_step a h 13 (ins0 "jmp" [sym ".Lspin.loop"]) u = Some (Go 13,u)).
           { change (option_map (fun next => (Go next,u)) (next_pc assembly 13 (Some ".Lspin.loop")) = Some (Go 13,u)).
             now rewrite spin_target. }
           unfold ins0 in Step. rewrite Step. exists (looping m (fuel-1) (TAtom "loop")).
           split; [apply iteration; [exact Neg|now right]|].
           rewrite Back. apply SelectFile.leaf. split; [exists back; apply loop_site; [now right|]|split; [exact Fn|constructor; lia]].
           exists (nth 1 (fn_blocks spin) first_block),(To (TAtom "loop")). split; [right; now left|].
           split; [reflexivity|]. split; [now left|reflexivity].
Qed.

Theorem loop_safe : memory_safe OpenIR.E_safe honest FileCall.ready FileCall.owned closed_link closed_sites program assembly.
Proof.
  assert (Alloc : forall m, m = program -> plain_module m /\ no_dropped_reads m).
  { intros m ->. split.
    - intros g [E|[]]. injection E as <-. reflexivity.
    - intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[<-|[]]]; intros []. }
  refine (GIMSO_library (fun m => m = program) honest FileCall.ready FileCall.owned (FileCall.result (fun _ => None))
    closed_link closed_sites Alloc _ program assembly valid_spin eq_refl _).
  - intros m text rt a hs ge V -> Built Env Honest Link.
    refine (driver branches honest FileCall.ready FileCall.owned (FileCall.result (fun _ => None)) closed_link closed_sites program _ text rt a hs ge V _ Built Env Honest Link).
    + intros os runtime addr choices env _ _ Done _ _ _ _. rewrite loop_built in Done. injection Done as <-.
      eexists. apply loop_family.
    + destruct (Alloc program eq_refl) as [P R]. refine (conj P (conj R _)). vm_compute. reflexivity.
  - exists spin_outputs. split; [exact loop_built|]. split; [reflexivity|vm_compute; reflexivity].
Qed.

(** The two-function example resumes inside the caller. The return
    word names the line after the call, even without a label there. *)
Example numeric_resume : flat_map (resumes SelectFileExample.outputs SelectFileExample.program) (items SelectFileExample.program) = [23%nat].
Proof. vm_compute. reflexivity. Qed.

(** ## Coincident addresses

    A call splits one instruction into two windows. An erased jump
    does the opposite: the jump and the target label share an address.
    The source point determines which proof can run there. *)
Local Open Scope nat_scope.

Example gate_fallthrough : SelectDriver.start outputs first + List.length (SelectDriver.emitted first) = 11 /\
  nth_error code 11 = Some (label ".Lf.start") /\ SelectDriver.cuts outputs md 11 = false /\
  SelectDriver.start outputs last = 12 /\ SelectDriver.cuts outputs md 12 = true.
Proof. vm_compute. repeat split. Qed.

Definition build m := match force_pieces (module_code_allocated m) with Some os => os | None => [] end.

Lemma single_interval sy i n p : Fuse.fused_step nm_empty Fuse.proofs_empty i [] = Some (FPlain i,false) ->
  Abi.lower_inst sy [] nm_empty (FPlain i) = Some p -> Fuse.prepared_insts [i] = [i] ->
  interval (Group [i] [EPlain n p]).
Proof.
  intros F L P. unfold interval. cbn [source chosen]. rewrite P. apply (add_chunk _ [i] _ [] []); [|constructor].
  constructor. exists (FPlain i),sy,[],nm_empty. split; [exact (SelectLayout.fused _ _ _ _ _ _ F)|exact L].
Qed.

Section Resume.
Import SelectFileExample SelectFileExample.Recursion.
Let os := Eval vm_compute in build recursive.
Definition invoke := Eval vm_compute in nth 1 (items recursive) first.
Let eb := Eval vm_compute in nth 0 (allocated_blocks (lowered invoke)) SelectGate.emitted.
Definition block0 := Eval vm_compute in nth 0 (fn_blocks recur) first_block.

Example recursive_resume m : SelectDriver.start os invoke = 18 /\ resumes os recursive invoke = [21] /\
  List.length (window os recursive invoke 18) = 3 /\ List.length (window os recursive invoke 21) = 2 /\
  SelectDriver.cuts os recursive 21 = true /\ SelectDriver.site os recursive invoke (mkLConfig parent [] m (-3)) 21.
Proof.
  do 5 (split; [vm_compute; reflexivity|]). split; [vm_compute; right; now left|]. split; [reflexivity|].
  split; [exists (skipn 29 (output_lines os)); vm_compute; reflexivity|]. right. split; [vm_compute; now left|].
  exists block0,[Group (b_insts block0) (eb_insts eb)],[]. repeat split; try constructor.
  - apply (single_interval (Abi.module_symbols recursive)); reflexivity.
  - constructor.
Qed.
End Resume.

(** A global can contain a pointer to itself. Its getter is a local
    call, but the instruction that requested the address still owns
    the return line. The relocation table contributes no plan items. *)
Module Getter.
Import IRNotation.
Definition program := [IData (TAtom "node") LLocal 8 [Sym (TAtom "node") 0];
  IFunc ir_fn{ "export" "address"() -> (RClass P) {
    @"start": %"p" : P = Copy $"node" => ret %"p"
  } }].
Definition outputs := Eval vm_compute in build program.
Definition request := Eval vm_compute in nth 1 (items program) first.
End Getter.

Section GetterWindow.
Import Getter.
Example getter_window :
  existsb (fun l => match local_call (output_lines outputs) l with Some _ => true | _ => false end)
    (SelectDriver.emitted request) = true /\
  resumes outputs program request = [] /\
  window outputs program request (SelectDriver.start outputs request) = SelectDriver.emitted request.
Proof. vm_compute. repeat split. Qed.
End GetterWindow.

Module Source.
Import IRNotation.
Definition test := ir_fn{ "export" "f"(W %"x") -> (RClass W) {
  @"a": => goto "b";
  @"b": %"y" : W = (Cmp Eq W) %"x", #0 => ret %"y"
} }.
End Source.
Section Fallthrough.
Definition file := [IFunc Source.test].
Definition os := Eval vm_compute in build file.
Definition label_item := Eval vm_compute in nth 2 (items file) first.
Definition compare := Eval vm_compute in nth 3 (items file) first.
Definition block1 := Eval vm_compute in nth 1 (fn_blocks Source.test) first_block.
Definition eb := Eval vm_compute in nth 1 (allocated_blocks (lowered compare)) SelectGate.emitted.
Definition here st m pt := mkLConfig (mkLFrame Source.test st [] None pt) [] m (-2).
Definition pending := Enter (TAtom "b") (Some (TAtom "a")).

Example erased_jump st m : SelectDriver.emitted (nth 1 (items file) first) = [] /\
  SelectDriver.cuts os file 13 = true /\ SelectDriver.cuts os file 14 = true /\
  SelectDriver.site os file label_item (here st m pending) 13 /\
  (forall pc, ~ SelectDriver.site os file compare (here st m pending) pc) /\
  SelectDriver.site os file compare (here st m (Exec (b_label block1) (b_insts block1) (b_jump block1))) 14.
Proof.
  assert (File : listing os 0 Source.test (lowered compare) (context compare)).
  { exists (skipn 21 (output_lines os)). vm_compute. reflexivity. }
  do 3 (split; [vm_compute; reflexivity|]). split.
  - split; [vm_compute; right; right; now left|]. split; [reflexivity|]. split; [exact File|]. split; [right; reflexivity|].
    split; [exact (entering os 0 Source.test (lowered compare) (context compare) 1 block1 (Some (TAtom "a")) eq_refl)|].
    split; [reflexivity|]. exists (nth 0 (fn_blocks Source.test) first_block),(To (TAtom "b")).
    split; [now left|]. split; [reflexivity|]. split; [now left|reflexivity].
  - split; [intros pc (_ & _ & _ & Bad); exact Bad|].
    split; [vm_compute; right; right; right; now left|]. split; [reflexivity|]. split; [exact File|]. left. split; [reflexivity|].
    exists block1,[],(Group (b_insts block1) (eb_insts eb)),[]. repeat split; try constructor.
    + apply (single_interval (Abi.module_symbols file)); reflexivity.
    + constructor.
Qed.
End Fallthrough.

(** A C file often keeps one function that calls [setjmp] next to many
    that do not. Our proofs about emitted instructions do not cover a
    call that can return twice, so we cannot vouch for the first
    function. Its neighbours never run that code, and they should not
    lose their safety theorem.

    We prove both sides. The checks that ask about a whole file refuse
    every file with such a function, and so does the check on a linked
    image. The theorem for one entry still applies to a neighbour that
    cannot reach the function. *)

From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Validate ValidFast.
From Nanofil Require IRNotation.
From Backend Require Import Amd64Procedure Amd64AuditCompiler Amd64Compiled Regs Gimso
  SelectRep SelectDriver SelectFamilies.
From Backend Require SelectScope SelectRuntime SelectLibrary SelectReads OpenIR Certified
  FunctionImage Joint LinkedSafety Ownership SelectTotal Amd64EmitAllocation
  Amd64StaticUsesLines Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ## What a whole file still loses

    The driver asks for the selected instructions of every function.
    It gets no answer for a function that calls [setjmp]. The laws below
    follow that refusal through each check that covers a whole file.
    They hold for every file and every rule that accepts instructions. *)

Lemma no_items accept md f : In (IFunc f) md -> setjmp_func f = true ->
  all_in_family accept md = false.
Proof.
  intros Member Jumps. apply not_true_is_false. intro All.
  apply In_nth_error in Member as [i At].
  assert (Piece : In None (pieces md)).
  { apply numbered_in. exists i,(IFunc f). split; [exact At|].
    cbn [items_of]. rewrite Jumps. now left. }
  exact (diff_false_true (proj1 (forallb_forall _ _) All _ Piece)).
Qed.

(** The certified compiler prints nothing for such a file. *)
Theorem certified_refuses md f : In (IFunc f) md -> setjmp_func f = true ->
  Certified.checked md = None.
Proof.
  intros Member Jumps. unfold Certified.checked. rewrite (no_items _ _ _ Member Jumps), andb_false_r.
  destruct (valid_fast md) as [[]|]; reflexivity.
Qed.

(** One such function in any file stops the check on a linked image.
    The image can use any runtime, routing and table of addresses. *)
Theorem image_refuses image choices runtime V first (i : Fin.t (LinkedSafety.size image)) f :
  In (IFunc f) (LinkedSafety.modules image (Ownership.number _ i)) -> setjmp_func f = true ->
  LinkedSafety.check_image image choices runtime V first = false.
Proof.
  intros Member Jumps. apply not_true_is_false. intro Check. unfold LinkedSafety.check_image in Check.
  destruct (Bool.bool_dec _ true) as [ok|]; [|discriminate]. apply andb_true_iff in Check as [_ Files].
  pose proof (proj1 (forallb_forall _ _) Files i (Ownership.full _ i)) as File.
  unfold Joint.file_check_with in File. apply andb_true_iff in File as [_ File].
  destruct (force_pieces _) as [os|]; [|discriminate]. apply andb_true_iff in File as [_ All].
  rewrite (no_items _ _ f Member Jumps) in All. discriminate.
Qed.

(** ## What the file still says about the function

    A theorem about a neighbour asks its caller for enough stack for every
    function of the file. We show that this condition does not skip a
    function that calls [setjmp]. The emitter assigns such a function no
    registers, and that choice cannot fail. *)

Lemma setjmp_registers f classes va params blocks : setjmp_func f = true ->
  function_registers f classes va params blocks = Some (ZMap.empty hreg).
Proof. intro Jumps. unfold function_registers. now rewrite Jumps. Qed.

(** The register allocator still decides for every other function. *)
Lemma ordinary_registers f classes va params blocks : setjmp_func f = false ->
  function_registers f classes va params blocks = allocate_regs classes va params blocks.
Proof. intro Plain. unfold function_registers. now rewrite Plain. Qed.

(** The backend never gives up on such a function because of its registers. *)
Lemma setjmp_not_rejected f blocks : setjmp_func f = true -> SelectTotal.register_check f blocks = None.
Proof.
  intro Jumps. unfold SelectTotal.register_check.
  destruct (Amd64EmitAllocation.numbering f) as [[[tm cm] names] count].
  now rewrite (setjmp_registers _ _ _ _ _ Jumps).
Qed.

(** The interface gives the size of the frame that the optimizing emitter
    prints. [SelectRuntime.ready] reads its stack condition from there. *)
Theorem setjmp_interface sy f pl : setjmp_func f = true ->
  Abi.lower_function sy f = Some pl -> Plan.pl_return pl = Plan.Registers ->
  exists rc, Amd64StaticUsesLines.allocated_context sy f pl = Some rc /\
    Amd64AuditInterface.function_interface sy f = Some (Amd64AuditInterface.from_plan pl (rc_cx rc)).
Proof.
  intros Jumps Lower Return. unfold Amd64AuditInterface.function_interface, Amd64AuditOperand.selected_emitter.
  rewrite Lower, Return. unfold Amd64StaticUsesLines.allocated_context.
  destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  rewrite (setjmp_registers _ _ _ _ _ Jumps). eexists. split; reflexivity.
Qed.

(** ## What the neighbours keep

    We compile a file of three functions. The first saves a buffer and
    returns the result of [setjmp]. The second doubles a number. The
    third calls the first, so its run can reach code we have not proved. *)

Import IRNotation.

Definition saves := ir_fn{ "export" "saves"(P %"buf") -> (RClass W) {
  @"start": %"r" : W = (Setjmp SjSetjmp) %"buf", #0 => ret %"r"
} }.
Definition doubles := ir_fn{ "export" "doubles"(W %"x") -> (RClass W) {
  @"start": %"y" : W = Add %"x", %"x" => ret %"y"
} }.
Definition calls := ir_fn{ "export" "calls"(P %"buf") -> (RClass W) {
  @"start": call %"r" : W = $"saves"(P %"buf") => ret %"r"
} }.
Definition mixed := [IFunc saves; IFunc doubles; IFunc calls].
Definition mixed_output := Eval vm_compute in
  match force_pieces (module_code_allocated mixed) with Some xs => xs | None => [] end.
Definition only n (f : func) := Term.name_eqb (fn_name f) (TAtom n).

Lemma compiled : validated mixed /\ compiles_to_amd64 mixed (output_lines mixed_output).
Proof. split; [vm_compute; reflexivity|exists mixed_output; vm_compute; easy]. Qed.

Lemma accepted : SelectScope.covered_on family mixed (only "doubles").
Proof.
  destruct (SelectReads.plain_ok mixed ltac:(vm_compute; reflexivity)) as [Plain Reads].
  split; [exact Plain|]. split; [exact Reads|]. split; vm_compute; reflexivity.
Qed.

(** The premises about the runtime, linker and caller stay the same as
    for a file without [setjmp]. *)
Theorem doubles_safe w table : memory_safe OpenIR.E_safe (SelectRuntime.honest w)
  (from_entry (SelectRuntime.ready w) doubles) FileCall.owned
  (SelectLibrary.links_on (only "doubles") OpenIR.E_safe w table) (sites w) mixed (output_lines mixed_output).
Proof.
  refine (safe_scoped_entry OpenIR.E_safe w table mixed _ doubles (only "doubles")
    ltac:(intro Needed; discriminate) (proj1 compiled) _ _ accepted (proj2 compiled)); [right; now left|reflexivity].
Qed.

(** We cannot choose a set of functions that contains [saves], because
    [items_of] refuses it. A set that contains [calls] must contain
    [saves] as well, because [closed_calls] follows the direct call. *)
Example still_refused s : s saves = true \/ s calls = true -> ~ SelectScope.covered_on family mixed s.
Proof.
  intros Active (_ & _ & Closed & All).
  assert (Saves : s saves = true -> False).
  { intro A. destruct (SelectScope.selected_piece family mixed s 0 saves All eq_refl A) as (xs & Items & _).
    discriminate Items. }
  destruct Active as [A|A]; [exact (Saves A)|]. apply Saves.
  unfold SelectScope.closed_calls in Closed. rewrite forallb_forall in Closed.
  specialize (Closed (IFunc calls) (or_intror (or_intror (or_introl eq_refl)))). cbn beta iota in Closed.
  rewrite A in Closed. cbn [negb orb] in Closed. rewrite forallb_forall in Closed.
  specialize (Closed _ (or_introl eq_refl)). cbn [b_insts] in Closed. rewrite forallb_forall in Closed.
  exact (Closed _ (or_introl eq_refl)).
Qed.

(** The whole-file theorem and the certified compiler refuse the file. *)
Example whole_file_refused : ~ covered family mixed /\ Certified.checked mixed = None.
Proof.
  split.
  - intros (_ & _ & All). now rewrite (no_items family mixed saves (or_introl eq_refl) eq_refl) in All.
  - exact (certified_refuses mixed saves (or_introl eq_refl) eq_refl).
Qed.

(** Linking the file into any image makes the check on that image fail. *)
Example linked_file_refused image choices runtime V first i :
  LinkedSafety.modules image (Ownership.number (LinkedSafety.size image) i) = mixed ->
  LinkedSafety.check_image image choices runtime V first = false.
Proof.
  intro Same. apply (image_refuses image choices runtime V first i saves); [|reflexivity].
  rewrite Same. now left.
Qed.

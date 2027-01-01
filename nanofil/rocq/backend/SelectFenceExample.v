(** A fence or a pause can stand between two instructions without
    changing what the next instruction reads. We check each form in
    a function that returns its argument. *)
From Stdlib Require Import List String.
From Nanofil Require Import Syntax IRNotation.
From Backend Require Import Regs Amd64Compiled Amd64AuditCompiler Gimso SelectRep SelectDriver SelectFamilies.
From Backend Require Asm EmitInst Encode SelectLibrary SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.

(** The assembler and the object encoder must agree with the former
    fixed-register spelling, whatever precedes the instruction. *)
Example same_encoding st op old : In (op,old)
    [(FxLfence,Asm.Lfence);(FxSfence,Asm.Sfence);(FxPause,Asm.Pause)] ->
  let encode := Encode.step Encode.reg_table Encode.form_table st in
  Encode.line_text (EmitInst.fixed_line op) = Encode.line_text (Asm.Fixed old) /\
  encode (EmitInst.fixed_line op) = encode (Asm.Fixed old).
Proof. intros [E|[E|[E|[]]]]; injection E as <- <-; vm_compute; now split. Qed.

Definition barrier op := ir_fn{ "export" "barrier"(W %"n") -> (RClass W) {
  @"entry": (AsmFixed op [] []) => ret %"n"
} }.

Example fixed_entry op : In op [FxLfence;FxSfence;FxPause] ->
  let f := barrier op in let md := [IFunc f] in
  validated md /\ covered_at md f /\ exists lines, compiles_to_amd64 md lines /\
  forall w imports, memory_safe OpenIR.E_safe (SelectRuntime.honest w)
    (from_entry (SelectRuntime.ready w) f) FileCall.owned (SelectLibrary.links OpenIR.E_safe w imports)
    (SelectFamilies.sites w) md lines.
Proof.
  intros Member f md.
  assert (V : validated md) by (destruct Member as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity).
  assert (C : covered_at md f).
  { exists (fun _ => true). split; [reflexivity|]. split.
    - intros g [E|[]]. injection E as <-. reflexivity.
    - split; [|destruct Member as [<-|[<-|[<-|[]]]]; vm_compute; auto].
      intros g pl rc bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[]]. exact I. }
  split; [exact V|]. split; [exact C|].
  set (lines := match force_pieces (module_code_allocated md) with Some os => output_lines os | None => [] end).
  assert (Built : compiles_to_amd64 md lines) by (destruct Member as [<-|[<-|[<-|[]]]]; eexists; vm_compute; easy).
  exists lines. split; [exact Built|]. intros w imports.
  exact (SelectFamilies.safe_entry OpenIR.E_safe w imports md lines f ltac:(intro Needed; discriminate) V (or_introl eq_refl) C Built).
Qed.

(** A linker can send a call to the wrong file even when both files
    compile successfully. We first link the caller to the file that
    defines the function, then check that naming the wrong file fails. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax.
From Nanofil Require Values Semantics.
From Backend Require DirectGetter SelectImportedExample SelectFunctionGetExample.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Amd64Compiled Amd64AuditCompiler Amd64Machine Amd64Memory Amd64Word
  SelectTerms SelectCrossEdge SelectCrossPair SelectLinkExample OverrideExample.
From Backend Require Regs ImageLines ResolutionControl Resolution ImageBuild Placement SelectStubExample
  SelectCrossImage ImageViews DirectSafety DirectNarrow DirectManifest DirectGrants DirectFrame
  SelectFamilies SelectDriver ImageLocalBindings SelectInvoke DirectSelect DirectInventory SelectScope SelectDriverExample.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

Definition source i := if Nat.eqb i 0 then program (pair source_id) else program (pair leaf_id).
Definition listing i := if Nat.eqb i 0 then code (pair source_id) else code (pair leaf_id).
Definition symbols := ResolutionControl.symbols listing.
Definition points := ResolutionControl.points listing.
Definition patch i := if Nat.eqb i 0 then [(OverrideExample.symbol,ImageLines.offset (points 1%nat) 5)] else [].
Lemma accepted : ImageBuild.check symbols 0 source listing points 2 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw H := ImageBuild.files symbols 0 source listing points 2 accepted (fun _ _ => None) H (fun _ _ => None).
Definition views := @ImageViews.constant 2 SelectCrossImage.shared.
Definition providers := [(SelectStubExample.inner,leaf_id)].

(** The finite checks inspect the files without running the helper functions.
    The safety theorem separately requires their runtime contracts. *)
Example positive H :
  Resolution.check symbols 0 listing points 2 ResolutionControl.same patch (fun _ _ => None) = true /\
  Placement.check symbols 0 source listing points 2 ResolutionControl.same (Resolution.resolve symbols patch) [] = true /\
  DirectManifest.check (raw H) units views providers = true /\
  DirectSafety.checked (DirectManifest.image (raw H) views providers) units views = true /\
  DirectSafety.inventory (raw H) views providers call = true /\ DirectNarrow.checked (raw H) views providers = true.
Proof. vm_compute. repeat split. Qed.

(** The root calls outer in its own file. When outer calls inner in
    the other file, the root still waits on the stack. The original
    check rules out this stack even though neither caller owns locals. *)
Section Mixed.
Import IRNotation.
Definition root := ir_fn{ "export" "root"(W %"x") -> (RClass W) {
  @"start": call %"y" : W = $"outer"(W %"x") => ret %"y"
} }.
Definition mixed_caller := IFunc root :: SelectStubExample.md.
Definition mixed_source i := if Nat.eqb i 0 then mixed_caller else program (pair leaf_id).
Definition mixed_text := Eval vm_compute in match force_pieces (Regs.module_code_allocated mixed_caller) with
  | Some os => output_lines os | None => [] end.
Definition mixed_listing i := if Nat.eqb i 0 then mixed_text else code (pair leaf_id).
Definition mixed_symbols := ResolutionControl.symbols mixed_listing.
Definition mixed_points := ResolutionControl.points mixed_listing.
Lemma mixed_accepted : ImageBuild.check mixed_symbols 0 mixed_source mixed_listing mixed_points 2 = true.
Proof. vm_compute. reflexivity. Qed.
Definition mixed_raw H := ImageBuild.files mixed_symbols 0 mixed_source mixed_listing mixed_points 2 mixed_accepted (fun _ _ => None) H (fun _ _ => None).
Example nested H :
  Resolution.check mixed_symbols 0 mixed_listing mixed_points 2 ResolutionControl.same patch (fun _ _ => None) = true /\
  Placement.check mixed_symbols 0 mixed_source mixed_listing mixed_points 2 ResolutionControl.same (Resolution.resolve mixed_symbols patch) [] = true /\
  DirectManifest.check (mixed_raw H) units views providers = true /\
  DirectSafety.checked (DirectManifest.image (mixed_raw H) views providers) units views = true /\
  DirectNarrow.checked (mixed_raw H) views providers = true /\ DirectFrame.flat mixed_caller (fun _ => true) = false /\
  List.length (filter (SelectFamilies.fam_call mixed_caller) (SelectDriver.items mixed_caller)) = 1%nat /\
  List.length (filter (SelectFamilies.fam_outside mixed_caller) (SelectDriver.items mixed_caller)) = 1%nat.
Proof. vm_compute. repeat split. Qed.

(** The linker may replace a weak target. Keep the labels and the
    instructions in place and change only the binding directives. *)
Definition weaken l := match l with
  | Ins "call" None [OSym (ELit (LSym n))] => [Dir (DWeak (LSym n))]
  | _ => [] end.
Example binding : ImageLocalBindings.checked mixed_caller mixed_text SelectInvoke.no_local_objects = true /\
  ImageLocalBindings.checked mixed_caller (List.app mixed_text (flat_map weaken mixed_text)) SelectInvoke.no_local_objects = false.
Proof. vm_compute. split; reflexivity. Qed.
End Mixed.

(** Both copies use the same register. The selector must reach the
    return even when a local call elsewhere rules out the flat path. *)
Section Silent.
Import IRNotation.
Definition chain := IFunc ir_fn{ "export" "chain"() -> (RClass W) {
  @"start": %"x" : W = Copy #42; %"y" : W = Copy %"x"; %"z" : W = Copy %"y" => ret %"z"
} }.
Example copies : forallb (fun md => match Validate.valid md,force_pieces (Regs.module_code_allocated md) with
  | Some true,Some os => Nat.eqb (List.length (filter SelectFamilies.fam_silent (SelectDriver.items md))) 2 &&
      SelectScope.all_on (DirectSelect.mixed (fun _ => false) os) md (fun _ => true) &&
      Bool.eqb (DirectFrame.flat md (fun _ => true)) (SelectScope.all_on (DirectSelect.selected (fun _ => false) os) md (fun _ => true))
  | _,_ => false end) [[chain];chain :: mixed_caller] = true.
Proof. vm_compute. reflexivity. Qed.
End Silent.

(** The caller takes the address of a local object without importing
    it. A hidden [[getter]] could redirect that call, so the same
    instruction must fail the check when we add a hidden directive. *)
Section Data.
Import SelectDriverExample.Getter.
Example local_data :
  SelectScope.all_on (DirectSelect.selected (fun _ => false) outputs) program (fun _ => true) = true /\
  DirectNarrow.check SelectCrossImage.shared program = true /\
  DirectInventory.op_ok SelectCrossImage.shared program (Let (TAtom "p") P Copy [Global (TAtom "node")]) = true /\
  DirectSelect.selected (fun _ => false) ([[Dir (DHidden (LSym "pizlonated_node"))]] :: outputs) program request = false /\
  DirectInventory.op_ok SelectCrossImage.shared program (Let (TAtom "p") P Copy [Global (TAtom "missing")]) = false.
Proof. vm_compute. repeat split. Qed.
End Data.

(** A local function supplies its own address. The library data example
    instead needs the payload address, not the address of its cache. *)
Example local_function : let md := SelectFunctionGetExample.md in
  SelectScope.all_on (DirectSelect.selected (fun _ => false) (SelectDriverExample.build md)) md (fun _ => true) = true.
Proof. vm_compute. reflexivity. Qed.

Example library_data : let md := [IFunc SelectImportedExample.address_of_g] in
  let n := TAtom "g" in let os := SelectDriverExample.build md in
  let provide := fun b => DirectGetter.agrees SelectImportedExample.imports
    (Semantics.mkGenv md [(n,Values.mkPtr b (Values.Obj (Values.global_id b)))] (fun _ _ => None)) in
  SelectScope.all_on (DirectSelect.selected (provide 64) os) md (fun _ => true) = true /\
  SelectScope.all_on (DirectSelect.selected (provide 16) os) md (fun _ => true) = false /\
  DirectGetter.absent (output_lines os) n = true /\
  DirectGetter.absent [Label (LSym "pizlonated_g"); Layout.ins0 "ret" []] n = false.
Proof. vm_compute. repeat split. Qed.

(** Neither file needs a loan. The caller invokes the leaf through a
    function import, and the failure reporters stop execution. *)
Example empty H i : DirectGrants.names (raw H i) (ImageViews.at_file views i) = [].
Proof. destruct (either_file i) as [->| ->]; vm_compute; reflexivity. Qed.
Example no_grants H : DirectGrants.grants (DirectManifest.image (raw H) views providers) views call.
Proof.
  intros i c n v m w s Member. change (In n (DirectGrants.names (raw H i) (ImageViews.at_file views i))) in Member.
  rewrite empty in Member. contradiction.
Qed.

(** The assembly still names the right leaf when the import table points
    back to the caller. Only the provider check sees the mismatch. *)
Example wrong_provider H : let wrong := [(SelectStubExample.inner,source_id)] in
  DirectSafety.checked (DirectManifest.image (raw H) views wrong) units views = true /\
  DirectManifest.check (raw H) units views wrong = false.
Proof. vm_compute. split; reflexivity. Qed.

(** The leaf saves no pointers. Change just its first record to report one. *)
Example wrong_count H : let bad := mkFunctionCall (call_label call) (call_function call) (call_arguments call)
  (call_memory call) (set_bytes (write_at S32 (bytes input) (1024+16) 1) input) in
  DirectSafety.inventory (raw H) views providers bad = false.
Proof. vm_compute. reflexivity. Qed.

(** Each pointer occupies two words because it carries a [[lower]]. The
    two pointers fill the argument registers. The extra integer needs
    the first stack slot, even though both functions compile. *)
Import IRNotation.
Definition four := ir_fn{ "export" "f"(P %"x", P %"y") -> (RClass P) { @"start": => ret %"x" } }.
Definition five := ir_fn{ "export" "f"(P %"x", P %"y", W %"z") -> (RClass P) { @"start": => ret %"x" } }.
Example boundary : DirectNarrow.registers four = true /\ DirectNarrow.registers five = false /\
  DirectNarrow.check SelectCrossImage.shared [IFunc four] = true /\
  DirectNarrow.check SelectCrossImage.shared [IFunc five] = true /\
  forallb (fun f => match Validate.valid [IFunc f],force_pieces (Regs.module_code_allocated [IFunc f]) with
    | Some true,Some _ => true | _,_ => false end) [four;five] = true.
Proof. vm_compute. repeat split. Qed.

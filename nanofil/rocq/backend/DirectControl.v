(** A linker can send a call to the wrong file even when both files
    compile successfully. We first link the caller to the file that
    defines the function, then check that naming the wrong file fails. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Amd64Compiled Amd64AuditCompiler Amd64Machine Amd64Memory Amd64Word
  SelectTerms SelectCrossEdge SelectCrossPair SelectLinkExample OverrideExample.
From Backend Require Regs ImageLines ResolutionControl Resolution ImageBuild Placement SelectStubExample
  SelectCrossImage ImageViews DirectSafety DirectNarrow DirectManifest DirectGrants.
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
Example boundary : DirectNarrow.check SelectCrossImage.shared [IFunc four] = true /\
  DirectNarrow.check SelectCrossImage.shared [IFunc five] = false /\
  forallb (fun f => match Validate.valid [IFunc f],force_pieces (Regs.module_code_allocated [IFunc f]) with
    | Some true,Some _ => true | _,_ => false end) [four;five] = true.
Proof. vm_compute. repeat split. Qed.

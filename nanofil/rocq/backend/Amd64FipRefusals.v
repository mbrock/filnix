(** We change one instruction at a time in the checked
    assembly. We record which entry fails as well as the
    rejection of the whole file. An unchecked call cannot
    rely on a callee whose return promise failed. *)

From Stdlib Require Import List String Bool ZArith.
From Backend Require Import Asm Layout Amd64FipStack Amd64FipProfiles Amd64FipPairs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition altered_result text pc replacement :=
  match compile_pair text with
  | Some (_,_,file) =>
      let lines := body_lines file in
      let changed := RootedFile (firstn pc lines ++ replacement :: skipn (S pc) lines)
        (profiles file) in
      Some (map (check_profile 4 (stride pair_area) changed) (profiles file),
            checked_profiles 4 (stride pair_area) changed)
  | None => None
  end.

(** The caller must pass the original lower word and
    name a target in the file. On return it must reload
    the lower word if the callee made no promise about it. *)

Example rejected_callers :
  altered_result relay_ir 156 (ins "mov" "q" [reg "rdx";reg "rcx"]) = Some ([true;false],false) /\
  altered_result relay_ir 159 (ins0 "call" [sym "missing_entry"]) = Some ([true;false],false) /\
  altered_result read_after_ir 165 (ins "mov" "q" [reg "rcx";reg "rcx"]) = Some ([true;false],false).
Proof. vm_compute. repeat split. Qed.

(** The callee cannot read outside its checked interval
    or store over the return word. A function that promises
    to return a lower word cannot substitute the address. *)

Example rejected_callees :
  altered_result relay_ir 25 (ins "mov" "q" [mem 8 "rax";reg "r10"]) = Some ([false;true],false) /\
  altered_result relay_ir 27 (ins "mov" "q" [reg "rdx";mem 8 "rbp"]) = Some ([false;true],false) /\
  altered_result follow_ir 16 (ins "mov" "q" [reg "rdx";reg "rcx"]) = Some ([false;true],false).
Proof. vm_compute. repeat split. Qed.

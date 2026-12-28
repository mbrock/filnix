(** The [[validator]] accepts more programs than the allocated backend
    can emit. It also checks function and block names separately, while
    the assembler sees both names joined by a dot. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Syntax IRNotation.
From Nanofil Require Validate.
From Backend Require Import Regs LocatedAllocation Amd64Compiled Amd64AuditCompiler Amd64Labels.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A pointer copy needs a [[flight]] before fusion. A module with no
    checked instructions passes validation without that transformation. *)
Definition copy_program := [IFunc ir_fn{ "export" "f"() -> RVoid {
  @"b": %"p" : P = Copy #0 => ret void
} }].

Example copy_rejected : Validate.valid copy_program = Some true /\ plain_module copy_program /\
  no_dropped_reads copy_program /\ force_pieces (module_code_allocated copy_program) = None.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros f [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity]. intros f pl rc bs b i [E|[]] L.
    injection E as <-. vm_compute in L. discriminate.
Qed.

(** Restricting the input to checked IR does not suffice. The validator
    accepts a 16-byte alignment, but [Fuse.emitted_check] stops at eight. *)
Definition aligned_load := [IFunc ir_fn{ "export" "f"(P %"p") -> (RClass L) {
  @"b": %"q" : A = (Check 0 8 Read 16) %"p";
        %"x" : L = (RawLoad LdL 0) %"q" => ret %"x"
} }].

Example alignment_rejected : Validate.module_checked aligned_load = true /\
  Validate.valid aligned_load = Some true /\ plain_module aligned_load /\
  no_dropped_reads aligned_load /\ force_pieces (module_code_allocated aligned_load) = None.
Proof.
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - intros f [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity]. intros f pl rc bs b i [E|[]] L.
    injection E as <-. vm_compute in L. discriminate.
Qed.

(** The first function contributes a dot through its block name.
    The second contributes the same dot through its function name. *)
Definition dotted := [
  IFunc ir_fn{ "export" "a"() -> RVoid { @"b.c": => ret void } };
  IFunc ir_fn{ "export" "a.b"() -> RVoid { @"c": => ret void } }].

Example duplicate_blocks : Validate.valid dotted = Some true /\ plain_module dotted /\
  no_dropped_reads dotted /\ exists outputs, force_pieces (module_code_allocated dotted) = Some outputs /\
    count_occ string_dec (symbolic_labels (output_lines outputs)) ".La.b.c" = 2%nat /\
    unique_labels (output_lines outputs) = false.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros f [E|[E|[]]]; injection E as <-; reflexivity.
  - split.
    + intros f pl rc bs b i [E|[E|[]]] L C F B I; injection E as <-;
        destruct B as [<-|[]]; contradiction.
    + eexists. split; [vm_compute; reflexivity|]. vm_compute. now split.
Qed.

(** We compile a function that reads a pointer and
    returns it. Its ordinary load first looks up a
    [[lower]] word in the shadow array, possibly
    through a [[box]]. We inspect the actual instructions
    after register allocation. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Backend Require Import Asm Plan PlanTerm Layout Abi Regs Checks Compile
  PizlonateEvidenceProof Amd64Word Amd64Machine Amd64Compiled
  Amd64PointerReadAttemptState Amd64AuditWorld Amd64AuditState Amd64AuditClaims
  Amd64AuditControl Amd64AuditDecode Amd64AuditABI Amd64AuditABIRun
  Amd64AuditCompiler Amd64AuditInterface Amd64AuditShadowSpan Amd64AuditShadowMatch Amd64AuditShadowSelect
  Amd64AuditShadowRun Amd64AuditShadowABI Amd64AuditSelected Amd64AuditShadowCompiler.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The compiled lookup

    The function takes one pointer argument. The
    compiler supplies a procedure entry, stack size
    and input registers for the audit. *)

Definition unchecked_fetch :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "fetch") (TAtom "export") (RClass P)
      [(P,TAtom "p")]
      [mkUBlock (TAtom "entry") []
        [ULoadPtr (TAtom "q") (Tmp (TAtom "p"))]
        (JRet (Tmp (TAtom "q")))])].

Definition fetch_code :=
  match compile_allocated_checks CMCombined unchecked_fetch with
  | Pieces ps =>
      match force_pieces ps with Some ([code] :: _) => code | _ => [] end
  | _ => []
  end.

Definition fetch_interface :=
  match final_module CMCombined unchecked_fetch with
  | Some (IFunc f :: _ as md) => function_interface (module_symbols md) f
  | _ => None
  end.

Definition fetch_entry := "pizlonatedFIP1073_fetch".
Definition fetch_bounds := CallBounds 72 [RCX].

Example fetch_contract :
  option_map (fun spec => (symbol spec,bounds spec)) fetch_interface =
    Some (fetch_entry,fetch_bounds).
Proof. vm_compute. reflexivity. Qed.

Example fetch_shadow_reads :
  flat_map (fun pc => match shadow_selector fetch_code pc with
           | Some part => [(pc,part)] | None => [] end)
    (seq 0 (List.length fetch_code)) = [(33,ArrayPart);(37,BoxPart)].
Proof. vm_compute. reflexivity. Qed.

Definition fetch_table spec :=
  infer_table 2 fetch_code (symbol spec) starts weaker
    (with_saves (shadow_transfer (bounds spec) fetch_code (context spec))) common.

Definition fetch_before pc :=
  match fetch_interface with
  | Some spec =>
      match nth_error (fetch_table spec) pc with
      | Some (Some k) => k
      | _ => starts
      end
  | None => starts
  end.

Example fetch_ready :
  let ready := fun pc => (claims (fetch_before pc),shadow_ready (fetch_before pc)) in
  let expected := ([Span RCX (Origin RDX 0) 8 Read 8; Nonzero RCX],true) in
  map ready [33;37] = [expected;expected].
Proof. vm_compute. reflexivity. Qed.

Definition fetch_file :=
  match compile_allocated_checks CMCombined unchecked_fetch with
  | Pieces ps =>
      match force_pieces ps with Some outputs => output_lines outputs | _ => [] end
  | _ => []
  end.

Lemma fetch_selected :
  match compile_shadow 2 CMCombined unchecked_fetch 0 with
  | Some p =>
      entry_code p = fetch_code /\ entry_file p = fetch_file /\
      bounds (entry_spec p) = fetch_bounds /\ symbol (entry_spec p) = fetch_entry
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

(** We can now start the machine at the emitted
    symbol in the full assembly file. At every
    instruction the checker has proved either
    an ordinary permission or a metadata read. *)

Theorem fetch_checked :
  shadow_procedure_abi fetch_bounds fetch_code fetch_entry /\
  shadow_procedure_abi fetch_bounds fetch_file fetch_entry.
Proof.
  pose proof fetch_selected as Result.
  destruct (compile_shadow 2 CMCombined unchecked_fetch 0) as [p|] eqn:Build;
    [|contradiction].
  destruct Result as (Code & File & Bounds & Entry).
  destruct (compile_shadow_sound _ _ _ _ _ Build) as (_ & Local & Whole).
  split.
  - rewrite Code, Bounds, Entry in Local. exact Local.
  - rewrite File, Bounds, Entry in Whole. exact Whole.
Qed.

(** ## Changes the audit can detect

    The primary address must use the same root as
    the array lookup. Matching the byte range alone
    would let another object's root justify a read. *)

Example wrong_shadow_root :
  let k := fetch_before 33 in
  let other := Knowledge (words k) [Span R8 (Origin RDX 0) 8 Read 8; Nonzero RCX] in
  shadow_only fetch_code 33 other = None.
Proof. vm_compute. reflexivity. Qed.

Example insufficient_shadow_alignment :
  let k := fetch_before 33 in
  let weak := Knowledge (words k) [Span RCX (Origin RDX 0) 8 Read 1; Nonzero RCX] in
  shadow_only fetch_code 33 weak = None.
Proof. vm_compute. reflexivity. Qed.

Local Definition changed_fetch pc l :=
  firstn pc fetch_code ++ l :: skipn (S pc) fetch_code.

Example wrong_shadow_index :
  let code := changed_fetch 32 (ins "sub" "q" [reg "rax";reg "rsi"]) in
  shadow_selector code 33 = None /\ shadow_selector code 37 = None.
Proof. vm_compute. now split. Qed.

Example wrong_box_mask :
  let code := changed_fetch 36 (ins "and" "q" [imm (-4);reg "rsi"]) in
  shadow_selector code 33 = Some ArrayPart /\ shadow_selector code 37 = None.
Proof. vm_compute. now split. Qed.

(** We change one line at a time and rerun the full
    procedure check. The four edits weaken the primary
    alignment test, erase the array index, clear a second
    bit from the tag and select the wrong word of a box. *)

Example rejected_fetch_changes :
  let changed :=
    [changed_fetch 25 (ins "test" "b" [imm 3;reg "al"]);
     changed_fetch 32 (ins "sub" "q" [reg "rax";reg "rsi"]);
     changed_fetch 36 (ins "and" "q" [imm (-4);reg "rsi"]);
     changed_fetch 37 (ins "mov" "q" [mem 0 "rsi";reg "rsi"])] in
  option_map (fun spec =>
    map (fun code => audit_shadow_abi 2 fetch_bounds code fetch_entry (context spec))
      (fetch_code :: changed)) fetch_interface =
    Some [true;false;false;false;false].
Proof. vm_compute. reflexivity. Qed.

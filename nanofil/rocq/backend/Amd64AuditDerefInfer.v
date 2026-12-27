(** We look for a pointer load followed by a second
    dereference in one emitted function. The indexed
    move locates a possible shadow lookup. We inspect
    the later moves and the next [[check]] to propose
    the register homes, load width and alignment.

    A proposal does not justify any read. The audit
    has to confirm its instructions and discharge
    the two read obligations in the complete file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Step
  Amd64ProcedureLoop Amd64Guarded Amd64PointerReadAttemptState
  Amd64AuditDecode Amd64AuditFindGuard Amd64AuditInterface Amd64AuditSelected
  Amd64AuditShadowMatch Amd64AuditDerefPlan Amd64AuditDerefCheck Amd64AuditDerefRun
  Amd64AuditDerefCompiler.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Identifying the block

    The first branch in the lookup goes to a private
    label ending in [.nolower]. We try the blocks of
    the selected function. Using the compiler's label
    builder also handles blocks with numbered names. *)

Definition lookup_number cx b target :=
  let start := String.length (block_label cx b) + 2 in
  let count := String.length target - start - String.length ".nolower" in
  String.substring start count target.

Definition lookup_name cx f target :=
  let same := fun block =>
    let b := b_label block in
    String.eqb (local_label cx b (lookup_number cx b target) "nolower") target in
  match find same (fn_blocks f) with
  | Some block =>
      let b := b_label block in
      Some (b,lookup_number cx b target)
  | None => None
  end.

Definition decoded_at_pc code pc :=
  match nth_error code pc with
  | Some l => audit_decode l
  | None => None
  end.

Definition candidate_home code pc :=
  match decoded_at_pc code (pc+2), decoded_at_pc code (pc+3) with
  | Some (Ordinary (IMov S64 (SReg RAX) home)),
    Some (Ordinary (IStore S64 RCX addr)) => Some (home,address_displacement addr)
  | _,_ => None
  end.

(** ## Locating the next load

    A direct transfer takes two instructions. A
    transfer through a register and a stack slot
    takes six. The failure label of the next check
    supplies its expected byte count and alignment. *)

Definition propose_dereference cx f code start pc :=
  let first := pc - read_offset ArrayPart in
  match lookup_name cx f (branch_name code (first+3)) with
  | Some (b,index) =>
      let primary := first + read_offset AddressPart in
      let home := candidate_home code primary in
      let check := primary + match home with Some _ => 6 | None => 2 end in
      match read_test_kind cx (branch_name code (check+1)) with
      | Some (n,Read,al) =>
          let last := check + List.length (guard_lines cx None n Read al) in
          match decoded_at_pc code last with
          | Some (Ordinary (ILoad z _ dst)) =>
              Some (DereferencePlan (start+first) b index home z dst al)
          | _ => None
          end
      | _ => None
      end
  | None => None
  end.

Fixpoint lookup_candidates cx f code start pc lines :=
  match lines with
  | [] => []
  | l :: rest =>
      let more := lookup_candidates cx f code start (S pc) rest in
      match l with
      | Ins _ _ [OMemIndex _ _ _;OReg _] =>
          match propose_dereference cx f code start pc with
          | Some plan => plan :: more
          | None => more
          end
      | _ => more
      end
  end.

Definition dereference_candidates p :=
  let spec := entry_spec p in
  let code := entry_code p in
  let entry := symbol spec in
  match label_pc (entry_file p) entry, label_pc code entry with
  | Some absolute,Some relative =>
      lookup_candidates (context spec) (entry_function p) code (absolute-relative) 0 code
  | _,_ => []
  end.

(** ## Verifying a proposed plan

    We scan just the selected procedure. The position
    of its entry label gives the shift to the full
    file. A wrong shift or an unsupported move cannot
    bypass the subsequent checks on the full file. *)

Definition infer_dereference rounds p :=
  find (fun plan => dereference_entry rounds plan p) (dereference_candidates p).

Definition inferred_entry rounds p :=
  match infer_dereference rounds p with Some _ => true | None => false end.

Definition procedure_inferred a code entry cx :=
  exists plan, procedure_dereference a code entry cx plan.

Theorem infer_dereference_sound rounds p plan :
  infer_dereference rounds p = Some plan ->
  procedure_dereference (bounds (entry_spec p)) (entry_file p)
    (symbol (entry_spec p)) (context (entry_spec p)) plan.
Proof.
  unfold infer_dereference. intro Found.
  pose proof (proj2 (find_some _ _ Found)) as Checked.
  exact (audit_dereference_sound _ _ _ _ _ _ Checked).
Qed.

Theorem inferred_entry_sound rounds p :
  inferred_entry rounds p = true ->
  procedure_inferred (bounds (entry_spec p)) (entry_file p)
    (symbol (entry_spec p)) (context (entry_spec p)).
Proof.
  unfold inferred_entry. destruct (infer_dereference rounds p) as [plan|] eqn:Found;
    [|discriminate].
  intros _. exists plan. exact (infer_dereference_sound _ _ _ Found).
Qed.

(** Both front ends can return the selected entry
    with a checked plan. We expose the inferred plan
    so clients can inspect the two read positions. *)

Definition compile_inferred rounds mode source item :=
  compile_selected rounds (inferred_entry rounds) mode source item.

Definition cc_inferred rounds mode source item :=
  cc_selected rounds (inferred_entry rounds) mode source item.

Lemma inferred_program rounds mode source item result p :
  selected_program mode source item result p ->
  inferred_entry rounds p = true ->
  exists plan, infer_dereference rounds p = Some plan /\
    compiled_dereference mode source item result plan p.
Proof.
  intros Compiled. unfold inferred_entry.
  destruct (infer_dereference rounds p) as [plan|] eqn:Found; [|discriminate].
  intros _. exists plan. split; [reflexivity|].
  exact (conj Compiled (infer_dereference_sound _ _ _ Found)).
Qed.

Theorem compile_inferred_sound rounds mode source item p :
  compile_inferred rounds mode source item = Some p ->
  exists plan, infer_dereference rounds p = Some plan /\
    compiled_dereference mode source item (Compile.compile_allocated_checks mode source) plan p.
Proof.
  intro Found. destruct (compile_selected_sound _ _ _ _ _ _ Found) as (Compiled & Test).
  exact (inferred_program _ _ _ _ _ _ Compiled Test).
Qed.

Theorem cc_inferred_sound rounds mode source item p :
  cc_inferred rounds mode source item = Some p ->
  exists plan, infer_dereference rounds p = Some plan /\
    compiled_dereference mode source item (Compile.cc_allocated_checks mode source) plan p.
Proof.
  intro Found. destruct (cc_selected_sound _ _ _ _ _ _ Found) as (Compiled & Test).
  exact (inferred_program _ _ _ _ _ _ Compiled Test).
Qed.

(** The relay function stores a word, reads it back and
    stores it again. We generate the table from the typed
    entry with no permission in hand. We follow the normal
    path to the return and then check the failure handler
    with only the facts common to all its incoming branches.

    The final load overwrites the pointer register. The
    proof tracks that loss of information as well as the
    permission gained at the first store. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate Memory.
From Backend Require Import Asm Plan Abi Layout Emit Regs Text Amd64Machine Amd64Flow
  Amd64ProcedureLoop Amd64AuditDecode Amd64AuditClaims Amd64AuditTable
  Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64EmitLinear Amd64EmitStable
  Amd64Word Amd64AllocatedHome Amd64EmitReuse Amd64AuditState Amd64AuditWorld
  Amd64AuditAccess Amd64AuditPermit Amd64AuditSpans Amd64AuditFindGuard Amd64AuditCheck
  Amd64Guarded Amd64AuditGuard Amd64AuditLines Amd64EmitPath Amd64EmitGuard Amd64EmitExamples Amd64EmitSafety.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Fixpoint before_stop (lines : list line) :=
  match lines with
  | [] => []
  | l :: rest =>
      match audit_decode l with
      | Some Return | Some Fail | Some Trap => []
      | _ => l :: before_stop rest
      end
  end.

Definition walk code it pc k :=
  path_rows (abi_transfer (bounds it) code (context it)) pc k
    (before_stop (skipn pc code)).

(** The two paths occupy disjoint intervals. We leave
    unreachable lines empty. The ordinary checker verifies
    the terminal instructions and every proposed edge. *)

Definition two_paths code it :=
  match label_pc code (symbol it) with
  | Some pc =>
    match walk code it pc starts with
    | Some (rows,(name,k) :: rest,post) =>
      if forallb (fun exit => String.eqb (fst exit) name) rest then
        let handler := fold_left (fun acc exit => common acc (snd exit)) rest k in
        match label_pc code name with
        | Some target =>
          match walk code it target handler with
          | Some (more,[],last) =>
              let front := repeat None pc ++ rows ++ [Some post] in
              let back := repeat None (target - List.length front) ++ more ++ [Some last] in
              Some (front ++ back ++ repeat None (List.length code - (List.length front + List.length back)))
          | _ => None end
        | _ => None end
      else None
    | _ => None end
  | None => None end.

(** ## A first instance of the compiler target

    We take the class with just the relay function. Its
    validity is a separate result. The producer uses only
    the code and the interface for this instance. Later
    producers can also inspect the plan and the allocation. *)

Definition relay md := program = Some md.

Example relay_valid : exists md, relay md /\ valid md = Some true.
Proof. unfold relay. eexists. split; [vm_compute; reflexivity|]. vm_compute. reflexivity. Qed.

Theorem relay_certified : certifies relay (fun _ _ _ _ => two_paths).
Proof.
  intros md Valid Shape f Member sy. unfold relay in Shape.
  vm_compute in Shape. injection Shape as <-.
  destruct Member as [Same|[]]. injection Same as <-.
  do 5 eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. vm_compute. reflexivity.
Qed.

(** ## What the rows say

    We inspect the table on both sides of the check. The
    success path gains the right to read and write a word.
    The failure handler has no such right. The final load
    then discards the origin of the address in R10. *)

Definition at_line (table : list (option knowledge)) pc :=
  match nth_error table pc with Some slot => slot | _ => None end.

Definition handler_label s := check_fail_label (context (spec s)) (test_kind write_guard).

Definition origins s table :=
  let store := position s - 1 in
  match label_pc (listing s) (handler_label s),
        label_pc (listing s) (block_label (rc_cx (homes s)) (TAtom "exit")) with
  | Some failure,Some last =>
    match at_line table store, at_line table (S store), at_line table failure,
          at_line table last, at_line table (last+2) with
    | Some pre,Some passed,Some denied,Some live,Some dead =>
        Some (claims pre,claims passed,claims denied,
          known_reg (words live) R10,known_reg (words dead) R10)
    | _,_,_,_,_ => None end
  | _,_ => None end.

Example distinct_facts :
  match build with
  | Some s =>
      match two_paths (listing s) (spec s) with
      | Some table => origins s table =
          Some ([Nonzero RCX],[Span RCX (Origin RDX 0) 8 Write 1; Nonzero RCX],
                [],Some (Origin RDX 0),None)
      | _ => False end
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.

(** We also apply the general rule directly to the allocated
    middle block. Its premises follow from the compiled plan
    and the row at the store. *)

Example guard_reuse :
  exists s table k eb,
    build = Some s /\
    two_paths (listing s) (spec s) = Some table /\
    at_line table (position s - 1) = Some k /\
    nth_error (allocated_blocks (layout s)) 1 = Some eb /\
    let pc := position s - 1 in
    let code := listing s in
    let a := bounds (spec s) in
    let cx := context (spec s) in
    let rc := homes s in
    let b := eb_label eb in
    let chunk := ins "mov" "q" [imm 19;mem 0 "rax"] ::
      label (block_label (rc_cx rc) b) :: reinsts_lines_acc rc b (eb_insts eb) [] in
    placed code pc chunk /\
    (forall need, covers_word (learn a code pc cx k) HR10 0 need) /\
    exists post rows, path_rows (abi_transfer a code cx) pc k chunk = Some (rows,[],post).
Proof.
  do 4 eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  intros pc code a cx rc b chunk. split; [vm_compute; repeat split|].
  split.
  - intro need. apply (guard_covers_word _ _ _ _ _ RCX (Origin RDX 0)).
    all: vm_compute; reflexivity.
  - eexists. unfold chunk, ins.
    eapply (guard_then_words _ _ _ _ _ RCX (Origin RDX 0) (inr 19%Z));
      [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|].
    eapply (WordsNext _ _ _ _ _ _ _ 0%Z Read (TAtom "p") 0 (TAtom "y") HR10 HR11);
      [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|].
    eapply (WordsNext _ _ _ _ _ _ _ 1%Z Write (TAtom "p") 0 (TAtom "y") HR10 HR11);
      [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|].
    constructor.
Qed.

(** If we give the failure handler the span from the
    success path, the earliest branch cannot justify the
    span. Removing the last guard branch instead prevents
    the producer from justifying the store. *)

Definition changed_handler s table :=
  match label_pc (listing s) (handler_label s) with
  | Some pc =>
      match at_line table pc with
      | Some k =>
          let wrong := add_claim k (Span RCX (Origin RDX 0) 8 Write 1) in
          Some (accepted s (firstn pc table ++ Some wrong :: skipn (S pc) table))
      | _ => None end
  | _ => None end.

Definition missing_branch s :=
  let code := listing s in
  firstn (position s - 2) code ++ skipn (position s - 1) code.

Example rejected_changes :
  match build with
  | Some s =>
      match two_paths (listing s) (spec s) with
      | Some table =>
          accepted s table = true /\
          changed_handler s table = Some false /\
          two_paths (missing_branch s) (spec s) = None
      | _ => False end
  | _ => False end.
Proof. vm_compute. repeat split. Qed.

(** The first example branches after a check and
    reuses its permission on both sides of the branch
    and after the join. A [[poll]] on the backedge
    makes the next iteration establish permission again. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate IRNotation.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64StaticUsesLines
  Amd64AuditClaims Amd64AuditInterface Amd64AuditSafety Amd64AuditArrival
  Amd64AuditDecode Amd64AuditPermit Amd64AuditEffect Amd64Machine
  Amd64EmitAllocation Amd64AllocatedCollision Amd64WordSubset Amd64WordCompiler Amd64WordRecognize Amd64WordProduce.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition fork :=
  ir_fn{ "export" "choose"(P %"p", L %"choice") -> RVoid {
    @"entry": => goto "again";
    @"again":
      %"q" : A = (Check 0 24 Write 1) %"p";
      (Touch (TAtom "q"))
      => goto "split";
    @"split": => br %"choice" ? "left" : "right";
    @"left":
      store Wl [%"q" + 8] <- %"choice"
      => goto "join";
    @"right":
      %"x" : L = (RawLoad LdL 0) %"q";
      store Wl [%"q" + 16] <- %"x"
      => goto "join";
    @"join":
      %"y" : L = (RawLoad LdL 8) %"q"
      => br %"y" ? poll "again" : "done";
    @"done": => ret void
  } }.

Definition example_module := [IFunc fork].
Definition example_symbols := module_symbols example_module.
Definition explanation_of_fork := explain example_module example_symbols fork.

Example fork_valid : valid example_module = Some true.
Proof. vm_compute. reflexivity. Qed.

Example fork_supported : native_word fork = true.
Proof. vm_compute. reflexivity. Qed.

Example fork_checked : option_map accepts explanation_of_fork = Some true.
Proof. vm_compute. reflexivity. Qed.


(** ## Two edits to the listing

    A word at displacement seventeen would extend one
    byte past the checked range. Redirecting the backedge
    to the split would instead skip the check after a poll.
    The proposed rows are the same in both tests. *)

Definition extend_store l :=
  match l with
  | Ins "lea" s [OMem (LInt 16) b; OReg "rax"] =>
      Ins "lea" s [OMem (LInt 17) b; OReg "rax"]
  | _ => l
  end.

Definition skip_again l :=
  match l with
  | Ins "jmp" None [OSym (ELit (LSym ".Lchoose.again"))] =>
      Ins "jmp" None [OSym (ELit (LSym ".Lchoose.split"))]
  | _ => l
  end.

Definition test_edit edit :=
  option_map (fun e => accepts (Explanation (map edit (listing e))
    (convention e) (certificate e))) explanation_of_fork.

Example store_outside : test_edit extend_store = Some false.
Proof. vm_compute. reflexivity. Qed.

Example jumped_over_check : test_edit skip_again = Some false.
Proof. vm_compute. reflexivity. Qed.


(** ## Changing the allocation

    We force all the values into stack slots and then
    try two input registers. A third assignment would
    put both arguments in the same register. *)

Definition try_assignment rm :=
  let '(tm,cm,ns,_) := numbering fork in
  match lower_function example_symbols fork with
  | Some pl =>
      Some (valid_alloc cm (parameters fork tm) (numbered_blocks pl tm) rm,
        accepts (explain_map example_module example_symbols fork (TAtom "p") pl tm cm ns rm))
  | None => None
  end.

Definition both_inputs first second :=
  zmap_add_nat 0 first (zmap_add_nat 1 second (ZMap.empty hreg)).

Example all_spilled : try_assignment (ZMap.empty hreg) = Some (true,true).
Proof. vm_compute. reflexivity. Qed.

Example reassigned : try_assignment (both_inputs HR15 HR14) = Some (true,true).
Proof. vm_compute. reflexivity. Qed.

Example aliased : try_assignment (both_inputs HR15 HR15) = Some (false,false).
Proof. vm_compute. reflexivity. Qed.

Example poll_clobbers : try_assignment (both_inputs HR10 HR14) = Some (false,false).
Proof. vm_compute. reflexivity. Qed.

(** ## Validation and emission

    The IR accepts a request for sixteen-byte alignment.
    The native emitter implements checks with alignment
    up to eight bytes. The source predicate identifies
    instructions and leaves encoding to the emitter. *)

Definition aligned :=
  ir_fn{ "export" "aligned"(P %"p") -> RVoid {
    @"entry":
      %"q" : A = (Check 0 16 Read 16) %"p";
      %"x" : L = (RawLoad LdL 0) %"q"
      => ret void
  } }.

Example aligned_valid : valid [IFunc aligned] = Some true.
Proof. vm_compute. reflexivity. Qed.

Example aligned_supported : native_word aligned = true.
Proof. vm_compute. reflexivity. Qed.

Example aligned_declined :
  item_code_allocated (module_symbols [IFunc aligned]) (IFunc aligned) = None /\
  explain [IFunc aligned] (module_symbols [IFunc aligned]) aligned = None.
Proof. vm_compute. split; reflexivity. Qed.


(** A poll can invalidate a permission. This program
    has the right instructions but the validator rejects
    its use of a proof from the previous block. *)
Definition stale :=
  ir_fn{ "export" "stale"(P %"p") -> RVoid {
    @"entry":
      %"q" : A = (Check 0 16 Read 1) %"p";
      (Touch (TAtom "q"))
      => goto poll "next";
    @"next":
      %"x" : L = (RawLoad LdL 8) %"q"
      => ret void
  } }.

Example stale_permission :
  native_word stale = true /\ valid [IFunc stale] = Some false /\
  option_map accepts (explain [IFunc stale] (module_symbols [IFunc stale]) stale) = Some false.
Proof. vm_compute. repeat split. Qed.

(** The first store checks the pointer. The middle block
    reuses its permission to read and write a word. We ask
    the ordinary allocator where it put the operands and
    produce the rows for that block. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate Memory.
From Backend Require Import Asm Plan Abi Layout Emit Regs Text Amd64Machine Amd64Flow
  Amd64ProcedureLoop Amd64AuditDecode Amd64AuditClaims Amd64AuditTable
  Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64EmitTable Amd64EmitLinear
  Amd64EmitStable Amd64EmitWords Amd64EmitBlock Amd64EmitSafety
  Amd64Word Amd64AllocatedHome Amd64EmitReuse Amd64AuditState Amd64AuditWorld
  Amd64AuditInfer Amd64AuditRun Amd64AuditControl Amd64AuditAccess Amd64AuditPermit Checks Compile
  Amd64Compiled PizlonateEvidenceProof.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Open Scope Z_scope.
Definition source := PizlonateProof.enc_umodule [UIFunc
  (mkUFunc (TAtom "relay") (TAtom "export") (RClass L) [(P,TAtom "p")]
    [mkUBlock (TAtom "entry") [] [UStore Wl (Const 19) (Tmp (TAtom "p"))]
       ir{ goto "body" };
     mkUBlock (TAtom "body") []
       [ULoad (TAtom "y") L LdL (Tmp (TAtom "p"));
        UStore Wl (Tmp (TAtom "y")) (Tmp (TAtom "p"))]
       ir{ goto "exit" };
     mkUBlock (TAtom "exit") []
       [ULoad (TAtom "z") L LdL (Tmp (TAtom "p"))]
       ir{ ret %"z" }])].
Local Open Scope nat_scope.
Definition program := final_module CMCombined source.

Record sample := Sample {
  fn : func; layout : plan; homes : rctx; listing : list line; spec : interface
}.

Definition build :=
  match program with
  | Some [IFunc f] =>
     let sy := module_symbols [IFunc f] in
     match lower_function sy f, function_interface sy f with
     | Some pl, Some it =>
       match allocated_context sy f pl, function_code_allocated sy f pl with
       | Some rc, Some code => Some (Sample f pl rc code it)
       | _,_ => None end
     | _,_ => None end
  | _ => None end.

Definition seed s :=
  let it := spec s in
  infer_table 4 (listing s) (symbol it) starts weaker
    (abi_transfer (bounds it) (listing s) (context it)) common.

Definition first s := List.length (allocated_head (fn s) (layout s) (homes s)).
Definition position s := first s +
  List.length (preceding_blocks (homes s) 1 (allocated_blocks (layout s))).
(** ## Replacing the middle rows

    The independent audit proposes the surrounding rows.
    We drop the facts about the scratch and destination
    registers where the new fragment takes over. The exit
    block needs the weaker facts until it computes its own
    address in the scratch register. *)

Definition drop_scratch k :=
  Knowledge (forget (words k) [RAX;R11]) (claims k).

Definition incoming s :=
  match nth_error (seed s) (position s) with
  | Some (Some k) => drop_scratch k
  | _ => starts
  end.

Definition exit_target := To (TAtom "exit").
Definition propose s k pc eb rest :=
  goto_block (bounds (spec s)) (listing s) (context (spec s))
    (homes s) pc k eb rest exit_target.

Definition produce s pc eb rest :=
  let old := firstn (List.length (emitted_block (homes s) eb rest)) (skipn pc (seed s)) in
  if Nat.eqb pc (position s) then
    match propose s (incoming s) pc eb rest with Some rows => rows | None => [] end
  else if Nat.ltb (position s) pc then
    map (option_map drop_scratch) (firstn 2 old) ++ skipn 2 old
  else old.

Definition header s := firstn (first s) (seed s).
Definition footer s := skipn (first s +
  List.length (reblocks_lines_acc (homes s) (allocated_blocks (layout s)) [])) (seed s).
Definition body s := body_rows (homes s) (produce s) (first s) (allocated_blocks (layout s)).
Definition generated s := header s ++ body s ++ footer s.
Definition accepted s table :=
  abi_table (bounds (spec s)) (listing s) (symbol (spec s)) (context (spec s)) table.

Example whole_table : match build with
| Some s => accepted s (generated s) = true
| None => False end.
Proof. vm_compute. reflexivity. Qed.

(** ## Safety of the compiled function

    We prove that the actual output has a safe entry.
    We compute the checks for the surrounding code. For
    the middle block we apply the general rule for words,
    including its premises about the allocator and the
    permission left by the first store. *)

Definition sy s := module_symbols [IFunc (fn s)].

Theorem relay_safe :
  exists s, build = Some s /\ valid [IFunc (fn s)] = Some true /\
    program = Some [IFunc (fn s)] /\
    item_code_allocated (sy s) (IFunc (fn s)) = Some (listing s) /\
    safe_entry (sy s) (fn s) (spec s) (listing s).
Proof.
  eexists. split; [vm_compute; reflexivity|].
  match goal with |- valid [IFunc (fn ?s)] = _ /\ _ => set (r := s) end.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  assert (Spec : function_interface (sy r) (fn r) = Some (spec r)) by (vm_compute; reflexivity).
  assert (Code : function_code_allocated (sy r) (fn r) (layout r) = Some (listing r))
    by (vm_compute; reflexivity).
  destruct (allocated_safe _ _ _ _ _ Spec Code)
    as (rc & tail & Context & Layout & Safety).
  assert (Found : allocated_context (sy r) (fn r) (layout r) = Some (homes r))
    by (vm_compute; reflexivity).
  rewrite Found in Context. injection Context as <-.
  apply (Safety (header r) (footer r) (produce r)).
  - vm_compute. reflexivity.
  - apply (f_equal (@List.length _)) in Layout. rewrite !length_app in Layout.
    revert Layout. vm_compute. lia.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - (* Expose the three blocks while keeping the table folded. *)
    let bs := eval vm_compute in (allocated_blocks (layout r)) in
      replace (allocated_blocks (layout r)) with bs by (vm_compute; reflexivity).
    cbn [planned]. split; [intros _ _; vm_compute; split; reflexivity|].
    split.
    + apply (words_ready _ _ _ _ _ _ (incoming r) _ _ exit_target).
      * reflexivity.
      * vm_compute. reflexivity.
      * cbn [eb_insts].
        assert (Pair : forall i need, supported_word (homes r) (incoming r)
          (word_site i need (TAtom "p") 0 (TAtom "y"))).
        { intros i need. apply (SupportedWord _ _ _ _ _ _ _ HR10 HR11).
          - vm_compute. reflexivity.
          - vm_compute. reflexivity.
          - reflexivity.
          - exists (Origin RDX 0). split; [vm_compute; reflexivity|].
            apply direct_span, existsb_exists. exists (Span RCX (Origin RDX 0) 8 Write 1).
            split; [vm_compute; now left|destruct need; reflexivity].
          - split; [|intro]; vm_compute; reflexivity. }
        constructor; [exact (Pair 0%Z Read)|].
        constructor; [exact (Pair 1%Z Write)|constructor].
      * vm_compute. reflexivity.
      * vm_compute. reflexivity.
    + split; [intros _ _; vm_compute; split; reflexivity|exact I].
  - vm_compute. reflexivity.
Qed.

(** ## What happens if the producer is wrong?

    We turn the middle block into a loop and start with
    the same facts as before. Each time we change the
    instructions we also regenerate the proposed rows.
    The ordinary checker must inspect the code even if the
    producer agrees with the change. *)

Definition loop_check s k off dst target :=
  let rc := homes s in
  let name := TAtom "body" in
  let t := To (TAtom target) in
  let eb := mkEBlock name []
    [word_site 0 Read (TAtom "p") off (TAtom dst);
     word_site 1 Write (TAtom "p") 0 (TAtom "y")]
    (EJumpPlain (PJump (JGoto t))) in
  let code := emitted_block rc eb [] in
  let a := bounds (spec s) in
  let cx := context (spec s) in
  option_map (check_control code (block_label (rc_cx rc) name) k weaker
    (abi_transfer a code cx)) (goto_block a code cx rc 0 k eb [] t).

Definition read_only k :=
  Knowledge (words k) [Span RCX (Origin RDX 0) 8 Read 1; Nonzero RCX].

Example backedge_and_mutations :
  match build with
  | Some s =>
      let k := incoming s in
      [loop_check s k 0 "y" "body";
       loop_check s k 1 "y" "body";
       loop_check s k 0 "p" "body";
       loop_check s (read_only k) 0 "y" "body";
       loop_check s k 0 "y" "missing"] =
      [Some true; Some false; Some false; Some false; Some false]
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

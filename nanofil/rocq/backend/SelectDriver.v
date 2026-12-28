(** A proof for one instruction can stop where the next proof starts.
    We enumerate those boundaries from the allocator's plan, so the
    coverage check and the simulation use the same list of instructions.
    A branch owns the moves on both of its outgoing edges. *)

From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64StaticUsesLines Amd64Survives
  Amd64AuditCompiler Amd64Compiled Amd64File Located LocatedAllocation
  SelectLayout SelectEdges SelectFile Gimso.
Import ListNotations.
Local Open Scope nat_scope.

(** A block label leads to its first instruction, or to the terminator
    if the block is empty. We keep the block and the next label because
    the emitter can omit a jump to that label. *)
Inductive part :=
| Entry
| PrivateEntry
| Instruction (ordinal : nat) (block_code : eblock) (offset : nat) (op : einst)
| Terminator (ordinal : nat) (block_code : eblock).

Record plan_item := Item {
  index : nat; fn : func; lowered : plan; context : rctx; action : part
}.

Fixpoint numbered {A B : Type} (emit : nat -> A -> list B) n xs :=
  match xs with
  | [] => []
  | x :: rest => emit n x ++ numbered emit (S n) rest
  end.

Definition function_items i f p r :=
  let make := Item i f p r in
  make Entry :: (if has_private_entry (entry_plan f p) then [make PrivateEntry] else []) ++
  numbered (fun n eb =>
    numbered (fun k op => [make (Instruction n eb k op)]) 0 (eb_insts eb) ++
    [make (Terminator n eb)]) 0 (allocated_blocks p).

(** A failed lowering or a function using the stack backend must not
    pass the check by contributing an empty list. *)
Definition items_of sy i it : option (list plan_item) :=
  match it with
  | IFunc f => if setjmp_func f then None else
      match Abi.lower_function sy f with
      | Some p => match allocated_context sy f p with
                  | Some r => Some (function_items i f p r)
                  | None => None end
      | None => None end
  | _ => Some []
  end.

Definition pieces md := numbered (fun i it => [items_of (Abi.module_symbols md) i it]) 0 md.
Definition items md := flat_map (fun part => match part with Some xs => xs | None => [] end) (pieces md).
Definition all_in_family (family : plan_item -> bool) md :=
  forallb (fun part => match part with Some xs => forallb family xs | None => false end) (pieces md).

Lemma checked family md x : all_in_family family md = true -> In x (items md) -> family x = true.
Proof.
  unfold all_in_family, items. intros All InList. apply in_flat_map in InList as (part & Member & Here).
  apply forallb_forall with (x:=part) in All; [|exact Member].
  destruct part; [now apply forallb_forall with (x:=x) in All|discriminate].
Qed.

(** ## Line numbers in the whole file

    The entry starts just after the function symbol. Within a block we
    count emitted lines, so a fused group contributes once and an erased
    group shares its address with the next item. *)
Section Listing.
Context (outputs : list (list (list line))).

(** A direct call to a local function skips the public argument moves.
    The private label immediately precedes the ordinary frame setup. *)
Definition shim f p r :=
  let ep := entry_plan f p in
  if has_private_entry ep then
    let '(ls, _, _) := typed_locations (pl_incoming ep) (pl_return ep) in
    private_shim_acc (pl_incoming ep) ls [] ++ [label (private_label (cx_name (rc_cx r)))]
  else [].

Definition start x :=
  let i := index x in let f := fn x in let p := lowered x in let r := context x in
  let body := fun n eb prefix => S (List.length (before_block outputs i f p r n)) +
    List.length (flat_map (reinst_lines r (eb_label eb)) prefix) in
  match action x with
  | Entry => List.length (output_lines (firstn i outputs) ++ symbol_lines (entry_plan f p) (rc_cx r))
  | PrivateEntry => List.length (output_lines (firstn i outputs) ++ symbol_lines (entry_plan f p) (rc_cx r) ++ shim f p r)
  | Instruction n eb k _ => body n eb (firstn k (eb_insts eb))
  | Terminator n eb => body n eb (eb_insts eb)
  end.

Lemma private_target i f p r : listing outputs i f p r ->
  Amd64Labels.unique_labels (output_lines outputs) = true -> has_private_entry (entry_plan f p) = true ->
  label_pc (output_lines outputs) (private_label (cx_name (rc_cx r))) =
    Some (start (Item i f p r PrivateEntry)).
Proof.
  intros [tail File] Unique Private. unfold head, allocated_head in File.
  cbn [start index fn lowered context action]. unfold shim. cbn zeta in File |- *.
  rewrite Private in File |- *.
  destruct (typed_locations _ _) as [[ls n] m]. rewrite <- !app_assoc in File.
  rewrite !app_assoc, length_app. cbn [List.length]. rewrite Nat.add_1_r.
  eapply label_pc_at; [exact Unique|]. rewrite <- !app_assoc. exact File.
Qed.

Definition emitted x :=
  let r := context x in
  let ep := entry_plan (fn x) (lowered x) in
  match action x with
  | Entry => if has_private_entry ep then shim (fn x) (lowered x) r else rentry_lines r ep
  | PrivateEntry => rentry_lines r ep
  | Instruction _ eb _ op => reinst_lines r (eb_label eb) op
  | Terminator n eb => rejump_lines r (eb_label eb) (following (lowered x) n) (eb_jump eb)
  end.

(** A local call saves the address just after the call instruction.
    The caller may still have moves to run there before the next item. *)
Definition resumes x := numbered (fun pc l =>
  match local_call (output_lines outputs) l with Some _ => [S pc] | None => [] end)
  (start x) (emitted x).

Definition cuts md pc := existsb (fun x => existsb (Nat.eqb pc) (start x :: resumes x)) (items md).

(** A jump skips the label. Fallthrough can instead reach the label
    itself when the preceding jump disappears. Both lines then name
    the same pending block entry, since a label cannot take an IR step.
    We reserve the initial entry without a predecessor for the prologue. *)
Definition matches x pt pc :=
  let pos := position outputs (index x) (fn x) (lowered x) (context x) pt in
  match action x, pt with
  | (Entry | PrivateEntry), Enter name None => pc = start x /\ exists b bs, fn_blocks (fn x) = b :: bs /\ b_label b = name
  | (Entry | PrivateEntry), _ | _, Snapshot _ _ => False
  | _, Enter _ None => False
  | _, Enter _ (Some _) => (pc = start x \/ S pc = start x) /\ pos (start x) []
  | _, Exec _ _ _ => (pc = start x /\ pos pc (emitted x)) \/
      (In pc (resumes x) /\ exists lines, pos (start x + List.length (emitted x)) lines)
  end.

Definition site md x l pc := In x (items md) /\ lf_fn (lc_frame l) = fn x /\
  listing outputs (index x) (fn x) (lowered x) (context x) /\
  matches x (lf_at (lc_frame l)) pc.

(** The located return has already run when the caller resumes. At
    that address the result may still be in RDX. At the next item the
    same located configuration needs the result in its assigned home. *)
Definition rep md (inv : function_call -> lconfig -> nat -> machine -> Prop) c l pc u :=
  (exists x, site md x l pc) /\ inv c l pc u.
End Listing.

(** ## From coverage to selection

    The calling convention must supply the initial located frame.
    Each accepted item then owes one finite tree of machine steps.
    Its leaves name the next items and restore the same invariant. *)
Section Driver.
Context (family : plan_item -> bool) (honest : linkage -> Prop)
  (ready : Syntax.module -> function_call -> Prop)
  (owned : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
  (result : function_call -> procedure_exit -> machine -> outcome -> Memory.mem -> Prop).

Definition layout_of md := allocated_layout (Abi.module_symbols md).

Record family_sound md outputs {rt} (a : addresses rt (output_lines outputs)) hs ge
    (inv : function_call -> lconfig -> nat -> machine -> Prop) : Prop := {
  seed : forall c pc, ready md c -> returns_outside a c -> label_pc (output_lines outputs) (call_label c) = Some pc ->
    exists fr st fuel, call_frame (call_function c) (call_arguments c) = Some fr /\ (fuel < 0)%Z /\
      loaded (lo_place (layout_of md) (call_function c)) (fr_env fr) st /\ cuts outputs md pc = true /\
      rep outputs md inv c (mkLConfig (placed fr st) [] (call_memory c) fuel) pc (call_machine c);
  run_item : forall x c l pc u, family x = true -> site outputs md x l pc -> cuts outputs md pc = true ->
    inv c l pc u -> segment owned result a hs ge (layout_of md) (cuts outputs md) (rep outputs md inv) c false l pc u
}.

Definition covered md := plain_module md /\ no_dropped_reads md /\ all_in_family family md = true.

Definition sound md := forall outputs rt (a : addresses rt (output_lines outputs)) hs ge,
  validated md -> covered md -> force_pieces (module_code_allocated md) = Some outputs ->
  Amd64Labels.unique_labels (output_lines outputs) = true -> environment_of md ge -> honest rt ->
  exists inv, family_sound md outputs a hs ge inv.

Theorem driver md (proofs : sound md) assembly rt (a : line_addresses rt assembly) hs ge :
  validated md -> covered md -> compiles_to_amd64 md assembly -> environment_of md ge -> honest rt ->
  inhabited (SelectFile.selected (fun c => ready md c /\ returns_outside a c) owned result a hs ge (layout_of md)).
Proof.
  intros Valid Covered (outputs & Built & -> & Unique) Env Honest.
  destruct (proofs outputs rt a hs ge Valid Covered Built Unique Env Honest) as (inv & Seed & Run).
  constructor. apply (compose _ _ _ _ _ _ _ (cuts outputs md) (rep outputs md inv)).
  - intros c l pc u Cut [[x Site] State]. apply (Run x c l pc u); try assumption.
    exact (checked family md x (proj2 (proj2 Covered)) (proj1 Site)).
  - intros c pc [Ready Outside]. exact (Seed c pc Ready Outside).
Qed.

Theorem safe (proofs : forall md, sound md) md code : validated md -> covered md -> compiles_to_amd64 md code ->
  memory_safe honest ready owned md code.
Proof.
  exact (GIMSO covered honest ready owned result (fun _ H => conj (proj1 H) (proj1 (proj2 H)))
    (fun program => driver program (proofs program)) md code).
Qed.
End Driver.

(** Clearing a pointer can call the collector twice. The destination
    address must survive both calls, so we accept a register that the
    callee saves. The [[lower]] and the [[aux]] array occupy separate
    slots in the caller's frame. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine
  Amd64Asm Amd64Flow Amd64File Amd64Guarded Amd64AuditCompiler Located LocatedAllocation
  SelectDriver SelectAccessSource SelectAccessSetup SelectAccessRun SelectAccessPath SelectALU
  SelectLayout SelectWindows Emit Amd64Survives SelectLoadForm SelectAuxSlot SelectExternal
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing Amd64AuditEffect.
From Backend Require SelectPollFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition clear_ok x p :=
  let rc := context x in let pm := allocated_placement (fn x) (lowered x) rc in
  match nm_find p (rc_reg rc), slot (rc_cx rc) (KLower (KTmp p)), slot (rc_cx rc) KAux with
  | Some r, Some _, Some aux => hreg_callee_saved r && has_kind x 8 Write 8 && temp x p P && kept x p &&
      SelectPollFrame.check pm rc && aux_slot rc pm aux
  | _,_,_ => false end.

Definition external_line line := match helper_form line with
  | Ins "call" None [OPlt (LSym name)] => runtime_name name
  | _ => true end.

(** The barrier can call the collector before the processor reloads
    the pointer. Its address must survive in a frame slot or a
    callee-saved register. The collector updates its [[lower]] slot. *)
Definition saved_source x n := let rc := context x in
  temp x n P && kept x n &&
  match slot (rc_cx rc) (KLower (KTmp n)) with
  | None => false
  | Some _ => match nm_find n (rc_reg rc) with
    | Some r => hreg_callee_saved r
    | None => match slot (rc_cx rc) (KTmp n) with Some _ => true | _ => false end end end.

Definition pointer_store_form (accept : value -> bool) x := match action x with
  | Instruction ord eb off (EPlain _ (PInst (FFused (HalfCheck _ 0 8 Write 8)
      (AStorePointer 0 src (AtValue (Tmp p)) [AuxEnsure;LowerBarrier;RootedReload;LowerWrite;AddressWrite]))) as e)
  | Instruction ord eb off (EPlain _ (PInst (FFused (Check 0 8 Write 8)
      (AStorePointer 0 src (AtValue (Tmp p)) [AuxEnsure;LowerBarrier;RootedReload;LowerWrite;AddressWrite]))) as e) =>
    clear_ok x p && accept src && match nth_error (fn_blocks (fn x)) ord with
    | Some b => original_at true b eb off e && forallb external_line (emitted x)
    | None => false end
  | _ => false end.

Definition fam_clear x := pointer_store_form (fun v => match v with Const _ => true | _ => false end) x.
Definition fam_variable x := pointer_store_form (fun v => match v with Tmp n => saved_source x n | _ => false end) x.

Lemma clear_source raw q p src : proven_access Heap raw q (AtValue p) =
  Some (AStorePointer 0 src (AtValue p) Validate.store_effects) ->
  raw = RawStorePointer 0 src (Tmp q) Validate.store_effects.
Proof.
  unfold proven_access. intro E. repeat match type of E with
  | (if name_eqb ?x ?y && ?test then _ else _) = _ => destruct (name_eqb x y && test) eqn:Same
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E; intros; apply andb_true_iff in Same as [Eq _];
    apply term_eqb_eq in Eq; subst; reflexivity.
Qed.

Lemma clear_site os md x accept : force_pieces (module_code_allocated md) = Some os -> pointer_store_form accept x = true ->
  exists ord eb off e p src index side, action x = Instruction ord eb off e /\ clear_ok x p = true /\ accept src = true /\
    resumes os md x = [] /\ (forall b, nth_error (fn_blocks (fn x)) ord = Some b -> original_at true b eb off e = true) /\
    (forall b, reinst_lines (context x) b e = checked_lines (context x) p None side 8 Write 8
      (flat_map (rpointer_store_effect (context x) b index src (Tmp p)) Validate.store_effects)) /\
    forall xs, selected_chunk xs e -> exists q old, xs = [prepared_guard q (Tmp p) side 8 Write 8 old;
      RawStorePointer 0 src (Tmp q) Validate.store_effects].
Proof.
  intro Built. unfold pointer_store_form.
  repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: rewrite !andb_true_iff; intros [[Good Accepted] Block].
  all: lazymatch type of Good with clear_ok _ ?p = true =>
    let side := match type of Block with context [FFused (HalfCheck ?bd _ _ _ _) _] => constr:(Some bd) | _ => constr:(@None bound) end in
    do 4 eexists; exists p; do 2 eexists; exists side; split; [reflexivity|]; split; [exact Good|]
  end.
  all: split; [exact Accepted|]; destruct (nth_error _ _) as [blk|] eqn:B; [|discriminate];
    apply andb_true_iff in Block as [All No]; split.
  all: try solve [apply no_resumes; apply Forall_forall; intros l L; apply forallb_forall with (x:=l) in No; [|exact L];
    unfold external_line in No; unfold local_call;
    repeat match type of No with (match ?v with _ => _ end) = _ => destruct v; try reflexivity end;
    exact (runtime_external _ _ _ Built No)].
  all: split; [intros b' E; congruence|]; split.
  all: try solve [intro label; unfold checked_lines; cbn [reinst_lines rpinst_lines access_place rflight_load rraw_access];
      rewrite ?app_assoc; reflexivity].
  all: intros xs Pick; lazymatch type of Pick with selected_chunk _ (EPlain _ (PInst (FFused ?op ?ac))) =>
    let side := match op with HalfCheck ?bd _ _ _ _ => constr:(Some bd) | _ => constr:(@None bound) end in
    destruct (selected_check xs _ [] _ side 8 Write 8 ac Pick eq_refl ltac:(split; reflexivity))
      as (q & old & raw & Eq & Access & _); rewrite (clear_source _ _ _ _ Access) in Eq; now exists q,old
  end.
Qed.

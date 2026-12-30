(** Clearing a pointer can call the collector twice. The destination
    address must survive both calls, so we accept a frame slot or a
    callee-saved register. The [[lower]] and the [[aux]] array occupy separate
    slots in the caller's frame. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine
  Amd64Asm Amd64Flow Amd64File Amd64Guarded Amd64AuditCompiler Located LocatedAllocation
  SelectDriver SelectAccessSource SelectAccessSetup SelectAccessRun SelectAccessPath SelectALU
  SelectLayout SelectWindows Emit Amd64Survives SelectLoadForm SelectAuxSlot SelectExternal
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing Amd64AuditEffect.
From Backend Require SelectPollFrame.
From Backend Require Import SelectClearStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition external_line := uninterrupted runtime_name.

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

Definition clear_ok (atomic : bool) x p :=
  let rc := context x in let pm := allocated_placement (fn x) (lowered x) rc in
  saved_source x p && has_kind x 8 Write 8 && SelectPollFrame.check pm rc &&
  if atomic then true else match slot (rc_cx rc) KAux with
  | Some aux => aux_slot rc pm aux
  | None => false end.

Definition pointer_store_form (atomic : bool) (accept : value -> bool) x := match action x with
  | Instruction ord eb off (EPlain _ (PInst (FFused (HalfCheck _ 0 8 Write 8)
      (AStorePointer 0 src (AtValue (Tmp p)) es))) as e)
  | Instruction ord eb off (EPlain _ (PInst (FFused (Check 0 8 Write 8)
      (AStorePointer 0 src (AtValue (Tmp p)) es))) as e) =>
    (match es with [AtomicWrite] => atomic
     | [AuxEnsure;LowerBarrier;RootedReload;LowerWrite;AddressWrite] => negb atomic
     | _ => false end) && clear_ok atomic x p && accept src && match nth_error (fn_blocks (fn x)) ord with
    | Some b => original_at true b eb off e && forallb external_line (emitted x)
    | None => false end
  | _ => false end.

Definition fam_clear x := pointer_store_form false (fun v => match v with Const _ => true | _ => false end) x.
Definition fam_variable x := pointer_store_form false (fun v => match v with Tmp n => saved_source x n | _ => false end) x.
Definition fam_atomic_store x := pointer_store_form true (fun v => match v with
  | Tmp n => saved_source x n | Const _ => true | Global _ => false end) x.

Lemma clear_source raw q p src es : proven_access Heap raw q (AtValue p) =
  Some (AStorePointer 0 src (AtValue p) es) ->
  raw = RawStorePointer 0 src (Tmp q) es.
Proof.
  unfold proven_access. intro E. repeat match type of E with
  | (if name_eqb ?x ?y && ?test then _ else _) = _ => destruct (name_eqb x y && test) eqn:Same
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E; intros; apply andb_true_iff in Same as [Eq _];
    apply term_eqb_eq in Eq; subst; reflexivity.
Qed.

Lemma clear_site os md x atomic accept : force_pieces (module_code_allocated md) = Some os -> pointer_store_form atomic accept x = true ->
  exists ord eb off e p src index side, action x = Instruction ord eb off e /\ clear_ok atomic x p = true /\ accept src = true /\
    resumes os md x = [] /\ (forall b, nth_error (fn_blocks (fn x)) ord = Some b -> original_at true b eb off e = true) /\
    (forall b, reinst_lines (context x) b e = checked_lines (context x) p None side 8 Write 8
      (flat_map (rpointer_store_effect (context x) b index src (Tmp p)) (pointer_effects atomic))) /\
    forall xs, selected_chunk xs e -> exists q old, xs = [prepared_guard q (Tmp p) side 8 Write 8 old;
      RawStorePointer 0 src (Tmp q) (pointer_effects atomic)].
Proof.
  intro Built. unfold pointer_store_form.
  repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: rewrite !andb_true_iff; intros [[[Protocol Good] Accepted] Block].
  all: destruct atomic; repeat match type of Protocol with (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
  all: lazymatch type of Good with clear_ok _ _ ?p = true =>
    let side := match type of Block with context [FFused (HalfCheck ?bd _ _ _ _) _] => constr:(Some bd) | _ => constr:(@None bound) end in
    do 4 eexists; exists p; do 2 eexists; exists side; split; [reflexivity|]; split; [exact Good|]
  end.
  all: split; [exact Accepted|]; destruct (nth_error _ _) as [blk|] eqn:B; [|discriminate];
    apply andb_true_iff in Block as [All No]; split.
  all: try solve [apply no_resumes; apply Forall_forall; intros l L; apply forallb_forall with (x:=l) in No; [|exact L];
    exact (uninterrupted_outside _ _ _ (fun name => runtime_external _ _ name Built) No)].
  all: split; [intros b' E; congruence|]; split.
  all: try solve [intro label; unfold checked_lines; cbn [reinst_lines rpinst_lines access_place rflight_load rraw_access];
      rewrite ?app_assoc; reflexivity].
  all: intros xs Pick; lazymatch type of Pick with selected_chunk _ (EPlain _ (PInst (FFused ?op ?ac))) =>
    let side := match op with HalfCheck ?bd _ _ _ _ => constr:(Some bd) | _ => constr:(@None bound) end in
    destruct (selected_check xs _ [] _ side 8 Write 8 ac Pick eq_refl ltac:(split; reflexivity))
      as (q & old & raw & Eq & Access & _); rewrite (clear_source _ _ _ _ _ Access) in Eq; now exists q,old
  end.
Qed.

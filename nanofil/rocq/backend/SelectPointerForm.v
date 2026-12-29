(** A pointer load reads two words even though its [[check]] covers
    only the eight bytes that hold the address. We recognize the
    ordinary load with an aligned read check. An atomic load also
    needs a frame where the caller can save the [[origin]]. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine
  Amd64Asm Amd64Flow Amd64File Amd64FlightAdd Amd64AuditEffect Amd64Guarded
  Amd64AllocatedHome Amd64AuditCompiler Located LocatedAllocation SelectDriver SelectAccessSource
  SelectAccessSetup SelectAccessRun SelectAccessPath SelectALU SelectLayout SelectWindows Emit Amd64Survives SelectLoadForm.
From Backend Require Import SelectExternal Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing.
From Backend Require SelectAllocForm SelectPollFrame.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma pointer_source raw q p d delta es : proven_access Heap raw q (AtValue p) =
  Some (ALoadPointer d delta es (AtValue p)) -> raw = Let d P (RawLoadPointer delta es) [Tmp q].
Proof.
  unfold proven_access. intro E. repeat match type of E with
  | (if name_eqb ?x ?y && ?test then _ else _) = _ => destruct (name_eqb x y && test) eqn:Same
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E; intros; apply andb_true_iff in Same as [Eq _];
    apply term_eqb_eq in Eq; subst; reflexivity.
Qed.

Definition pointer_ok x p ptr delta d :=
  let rc := context x in
  match base_ok rc p delta, slot (rc_cx rc) (KLower (KTmp p)),
    slot (rc_cx rc) (KLower (KTmp d)), access_offset_ok x delta with
  | true, Some _, Some dest, true =>
    SelectAllocForm.address_ok rc d dest && SelectPanic.link_ok rc && has_kind x 8 Read 8 && negb (temp_is_w rc d) &&
    temp x p P && kept x p && temp x d P && kept x d &&
    match delta with Some _ => temp x ptr P && negb (kept x ptr) | None => name_eqb p ptr end
  | _,_,_,_ => false end.

Definition pointer_item x e := match e with
  | EPlain _ (PInst (FFused (HalfCheck _ 0 8 Read 8) (ALoadPointer d 0 [AtomicRead] (AtValue (Tmp p)))))
  | EPlain _ (PInst (FFused (Check 0 8 Read 8) (ALoadPointer d 0 [AtomicRead] (AtValue (Tmp p))))) =>
      pointer_ok x p p None d && SelectPollFrame.check (allocated_placement (fn x) (lowered x) (context x)) (context x)
  | EPlain _ (PInst (FFused (HalfCheck _ 0 8 Read 8)
      (ALoadPointer d 0 [AuxRead;LowerResolve;AddressRead] (AtValue (Tmp p)))))
  | EPlain _ (PInst (FFused (Check 0 8 Read 8)
      (ALoadPointer d 0 [AuxRead;LowerResolve;AddressRead] (AtValue (Tmp p))))) => pointer_ok x p p None d
  | EFlightFused _ _ ptr Add [FAddress (Tmp p); FValue delta] (LowerOf (Tmp base)) (mkKind 8 false 8)
      (ALoadPointer d 0 [AuxRead;LowerResolve;AddressRead] (AtValue (Tmp use))) =>
      name_eqb p base && name_eqb ptr use && pointer_ok x p ptr (Some (SelectOffset.Increase,delta)) d
  | EFlightFused _ _ ptr Sub [FAddress (Tmp p); FValue delta] (LowerOf (Tmp base)) (mkKind 8 false 8)
      (ALoadPointer d 0 [AuxRead;LowerResolve;AddressRead] (AtValue (Tmp use))) =>
      name_eqb p base && name_eqb ptr use && pointer_ok x p ptr (Some (SelectOffset.Decrease,delta)) d
  | _ => false end.

Definition fam_pointer_load x := match action x with
  | Instruction ord eb off e => pointer_item x e &&
    match nth_error (fn_blocks (fn x)) ord with
    | Some b => original_at true b eb off e && forallb (uninterrupted runtime_name) (emitted x)
    | None => false end
  | _ => false end.

Lemma pointer_site os md x : force_pieces (module_code_allocated md) = Some os ->
  fam_pointer_load x = true -> exists ord eb off e,
  action x = Instruction ord eb off e /\ pointer_item x e = true /\ resumes os md x = [] /\
  forall b, nth_error (fn_blocks (fn x)) ord = Some b -> original_at true b eb off e = true.
Proof.
  intro Built. unfold fam_pointer_load. destruct (action x); try discriminate. rewrite andb_true_iff. intros [Test Block].
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Block as [All No].
  do 4 eexists. split; [reflexivity|]. split; [exact Test|]. split; [|intros b' E; congruence].
  apply no_resumes. apply Forall_forall. intros l L. apply forallb_forall with (x:=l) in No; [|exact L].
  exact (uninterrupted_outside _ _ _ (fun name => runtime_external _ _ name Built) No).
Qed.

(** The label names depend on the index of the load, even when the
    compiler folds an earlier address calculation into the check. *)
Lemma pointer_shape x e : pointer_item x e = true -> exists p ptr delta side d index es,
  pointer_ok x p ptr delta d = true /\
  (es = load_effects \/ (es = [AtomicRead] /\ SelectPollFrame.check (allocated_placement (fn x) (lowered x) (context x)) (context x) = true)) /\
  (forall b, reinst_lines (context x) b e = checked_lines (context x) p delta side 8 Read 8
    (flat_map (pointer_load_effect (rc_cx (context x)) b index) es ++ rflight_store (context x) d)) /\
  forall xs, selected_chunk xs e -> exists q old, xs = prefix p ptr delta ++
    [prepared_guard q (Tmp ptr) side 8 Read 8 old; Let d P (RawLoadPointer 0 es) [Tmp q]].
Proof.
  unfold pointer_item. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: try (rewrite !andb_true_iff, !name_eqb_true; intros [[-> ->] Good]).
  all: try (rewrite andb_true_iff; intros [Good Frame]).
  all: try intro Good.
  all: lazymatch type of Good with pointer_ok _ ?p ?ptr ?delta ?d = true =>
    let side := match goal with |- context [FFused (HalfCheck ?bd _ _ _ _) _] => constr:(Some bd) | _ => constr:(@None bound) end in
    let es := match goal with Frame : SelectPollFrame.check _ _ = true |- _ => constr:([AtomicRead]) | _ => constr:(load_effects) end in
    exists p,ptr,delta,side,d; eexists; exists es; split; [exact Good|]; split; [auto|]; split;
    [intro label; unfold checked_lines; cbn [reinst_lines rpinst_lines access_place rflight_load rraw_access]; rewrite ?app_assoc; reflexivity|];
    intros xs Pick; destruct (selected_check xs _ (prefix p ptr delta) (Tmp ptr) side 8 Read 8
      (ALoadPointer d 0 es (AtValue (Tmp ptr))) Pick eq_refl ltac:(repeat split; try congruence))
      as (q & old & raw & Eq & Access & _); rewrite (pointer_source _ _ _ _ _ _ Access) in Eq; now exists q,old
  end.
Qed.

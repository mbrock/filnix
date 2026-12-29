(** A pointer load reads two words even though its [[check]] covers
    only the eight bytes that hold the address. We recognize the
    ordinary load with an aligned read check. An atomic load calls a
    helper instead and needs a different proof. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine
  Amd64Asm Amd64Flow Amd64File Amd64FlightAdd Amd64AuditEffect Amd64Guarded
  Amd64AllocatedHome Amd64AuditCompiler Located LocatedAllocation SelectDriver SelectAccessSource
  SelectAccessSetup SelectAccessRun SelectAccessPath SelectALU SelectLayout SelectWindows Emit Amd64Survives SelectLoadForm.
From Backend Require SelectAllocForm.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma pointer_source raw q p d delta : proven_access Heap raw q (AtValue p) =
  Some (ALoadPointer d delta load_effects (AtValue p)) -> raw = Let d P (RawLoadPointer delta load_effects) [Tmp q].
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
  | EPlain _ (PInst (FFused (HalfCheck _ 0 8 Read 8)
      (ALoadPointer d 0 [AuxRead;LowerResolve;AddressRead] (AtValue (Tmp p)))))
  | EPlain _ (PInst (FFused (Check 0 8 Read 8)
      (ALoadPointer d 0 [AuxRead;LowerResolve;AddressRead] (AtValue (Tmp p))))) => pointer_ok x p p None d
  | EFlightFused _ _ ptr Add [FAddress (Tmp p); FValue delta] (LowerOf (Tmp base)) (mkKind 8 false 8)
      (ALoadPointer d 0 [AuxRead;LowerResolve;AddressRead] (AtValue (Tmp use))) =>
      name_eqb p base && name_eqb ptr use && pointer_ok x p ptr (Some (false,delta)) d
  | EFlightFused _ _ ptr Sub [FAddress (Tmp p); FValue delta] (LowerOf (Tmp base)) (mkKind 8 false 8)
      (ALoadPointer d 0 [AuxRead;LowerResolve;AddressRead] (AtValue (Tmp use))) =>
      name_eqb p base && name_eqb ptr use && pointer_ok x p ptr (Some (true,delta)) d
  | _ => false end.

Definition fam_pointer_load := access_family true pointer_item.

(** The label names depend on the index of the load, even when the
    compiler folds an earlier address calculation into the check. *)
Lemma pointer_shape x e : pointer_item x e = true -> exists p ptr delta side d index,
  pointer_ok x p ptr delta d = true /\
  (forall b, reinst_lines (context x) b e = checked_lines (context x) p delta side 8 Read 8
    (flat_map (pointer_load_effect (rc_cx (context x)) b index) load_effects ++ rflight_store (context x) d)) /\
  forall xs, selected_chunk xs e -> exists q old, xs = prefix p ptr delta ++
    [prepared_guard q (Tmp ptr) side 8 Read 8 old; Let d P (RawLoadPointer 0 load_effects) [Tmp q]].
Proof.
  unfold pointer_item. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: try (rewrite !andb_true_iff, !name_eqb_true; intros [[-> ->] Good]).
  all: try intro Good.
  all: lazymatch type of Good with pointer_ok _ ?p ?ptr ?delta ?d = true =>
    let side := match goal with |- context [FFused (HalfCheck ?bd _ _ _ _) _] => constr:(Some bd) | _ => constr:(@None bound) end in
    exists p,ptr,delta,side,d; eexists; split; [exact Good|]; split;
    [intro label; unfold checked_lines; cbn [reinst_lines rpinst_lines access_place rflight_load rraw_access]; rewrite ?app_assoc; reflexivity|];
    intros xs Pick; destruct (selected_check xs _ (prefix p ptr delta) (Tmp ptr) side 8 Read 8
      (ALoadPointer d 0 load_effects (AtValue (Tmp ptr))) Pick eq_refl ltac:(repeat split; try congruence))
      as (q & old & raw & Eq & Access & _); rewrite (pointer_source _ _ _ _ _ Access) in Eq; now exists q,old
  end.
Qed.

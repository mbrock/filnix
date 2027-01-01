(** Permission to read a value does not imply permission to change
    it. We accept a store only when we can trace it
    back to a [[check]] that asks for write access. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine SelectLiteral
  Amd64Asm Amd64Flow Amd64File Amd64FlightAdd Amd64RawStore Amd64AuditEffect Amd64Guarded
  Amd64AllocatedHome Amd64AuditCompiler Located LocatedAllocation SelectDriver SelectAccessSource
  SelectAccessSetup SelectAccessRun SelectAccessPath SelectALU SelectLayout SelectWindows Emit Amd64Survives SelectLoadForm.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma store_source raw q p w d {off} : proven_access Heap raw q (AtValue p) = Some (AStore w off d (AtValue p)) ->
  raw = RawStore w off d (Tmp q).
Proof.
  unfold proven_access. intro E. repeat match type of E with
  | (if name_eqb ?x ?y then _ else _) = _ => destruct (name_eqb x y) eqn:Same
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E; intros; apply term_eqb_eq in Same; subst; reflexivity.
Qed.

Definition store_value x d k := match d with
  | Tmp name => (temp x name k || (class_eqb k W && temp x name L)) &&
      kept x name && SelectLet.has_location (context x) name
  | Const _ => true
  | Global _ => false end.

Definition store_ok x p ptr delta n al d w :=
  let rc := context x in
  match scalar_store_size w, Semantics.width_value_class w, base_ok rc p delta,
    slot (rc_cx rc) (KLower (KTmp p)), access_offset_ok x delta with
  | Some z, Some k, true, Some _, true =>
    SelectPanic.link_ok rc && has_kind x n Write al && (operand_size z <=? n) &&
    temp x p P && kept x p && store_value x d k &&
    match delta with Some _ => temp x ptr P && negb (kept x ptr) | None => name_eqb p ptr end
  | _,_,_,_,_ => false end.

Definition store_item x e := match e with
  | EPlain _ (PInst (FFused (HalfCheck _ 0 n Write al) (AStore w 0 d (AtValue (Tmp p)))))
  | EPlain _ (PInst (FFused (Check 0 n Write al) (AStore w 0 d (AtValue (Tmp p))))) =>
      store_ok x p p None n al d w
  | EFlightFused _ _ ptr Copy [FValue bits] (LowerOf (Tmp p)) ck
      (AStore w 0 d (AtValue (Tmp use))) =>
      name_eqb ptr use && ck_write ck &&
      store_ok x p ptr (Some (SelectOffset.Unchanged,bits)) (ck_size ck) (ck_align ck) d w
  | EFlightFused _ _ ptr Add [FAddress (Tmp p); FValue delta] (LowerOf (Tmp base)) ck
      (AStore w 0 d (AtValue (Tmp use))) =>
      donor_ok x base && name_eqb ptr use && ck_write ck &&
      store_ok x p ptr (Some (SelectOffset.Increase,delta)) (ck_size ck) (ck_align ck) d w
  | EFlightFused _ _ ptr Sub [FAddress (Tmp p); FValue delta] (LowerOf (Tmp base)) ck
      (AStore w 0 d (AtValue (Tmp use))) =>
      donor_ok x base && name_eqb ptr use && ck_write ck &&
      store_ok x p ptr (Some (SelectOffset.Decrease,delta)) (ck_size ck) (ck_align ck) d w
  | _ => false end.

Definition fam_store := access_family true store_item.

Lemma store_shape x e : store_item x e = true -> exists p donor ptr delta side n al d w,
  supplies_lower x p donor delta /\
  store_ok x p ptr delta n al d w = true /\
  (forall b, reinst_lines (context x) b e = checked_lines_from (context x) p donor delta side n Write al (rraw_store (context x) w d)) /\
  forall xs, selected_chunk xs e -> exists q old, xs = prefix_from p donor ptr delta ++
    [prepared_guard q (Tmp ptr) side n Write al old; RawStore w 0 d (Tmp q)] /\ Amd64Checks.supported_check n al.
Proof.
  unfold store_item. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: try match goal with ck : check_kind |- _ => destruct ck as [width [] alignment]; cbn [ck_size ck_write ck_align] end.
  all: try (rewrite !andb_true_iff, !name_eqb_true; intros [[Names WriteOK] Good];
    try discriminate WriteOK; lazymatch type of Names with _ /\ _ => destruct Names as [Supply ->] | _ => subst end).
  all: try intro Good.
  all: lazymatch type of Good with store_ok _ ?p ?ptr ?delta ?n ?al ?d ?w = true =>
    let side := match goal with |- context [FFused (HalfCheck ?bd _ _ _ _) _] => constr:(Some bd) | _ => constr:(@None bound) end in
    let donor := match goal with H : donor_ok _ ?v = true |- _ => constr:(v) | _ => constr:(p) end in
    exists p,donor,ptr,delta,side,n,al,d,w; split; [reflexivity || exact Supply|]; split; [exact Good|]; split;
    [intro block_name; try reflexivity; unfold checked_lines_from; cbn [reinst_lines rpinst_lines access_place rflight_load]; rewrite ?app_assoc; reflexivity|];
    intros xs Pick; destruct (selected_check xs _ (prefix_from p donor ptr delta) (Tmp ptr) side n Write al
      (AStore w 0 d (AtValue (Tmp ptr))) Pick eq_refl ltac:(repeat split; try congruence))
      as (q & old & raw & Eq & Access & Size & _); rewrite (store_source _ _ _ _ _ Access) in Eq; now exists q,old
  end.
Qed.

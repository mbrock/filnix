(** An integer [[cas]] can change memory even when its caller only
    wants the old value. We require a write check for the full operand
    and a register or slot for the result. A pointer exchange needs a
    different proof because the runtime also updates the [[shadow]]. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine SelectLiteral
  Amd64Asm Amd64Flow Amd64File Amd64FlightAdd Amd64RawStore Amd64AuditEffect Amd64Guarded Amd64CmpXchg
  Amd64AllocatedHome Amd64AuditCompiler Located LocatedAllocation SelectDriver SelectAccessSource
  SelectAccessSetup SelectAccessRun SelectAccessPath SelectALU SelectLayout SelectWindows Emit Amd64Survives
  SelectLoadForm SelectStoreForm SelectCompare SelectMoves.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition cas_ok x p n al d k t e v :=
  let rc := context x in
  match integer_cas t k, SelectLet.has_location rc d, slot (rc_cx rc) (KLower (KTmp p)) with
  | Some z, true, Some _ =>
    base_ok rc p None && SelectPanic.link_ok rc && has_kind x n Write al &&
    (operand_size z =? n) && (n =? al) && temp x p P && kept x p &&
    temp x d k && kept x d && Bool.eqb (temp_is_w rc d) (class_eqb k W) &&
    store_value x e k && store_value x v k
  | _,_,_ => false end.

Definition cas_item x i := match i with
  | EPlain _ (PInst (FFused (HalfCheck _ 0 n Write al) (ACas d k t 0 (AtValue (Tmp p)) e v)))
  | EPlain _ (PInst (FFused (Check 0 n Write al) (ACas d k t 0 (AtValue (Tmp p)) e v))) =>
      cas_ok x p n al d k t e v
  | _ => false end.

Definition fam_cas := access_family true cas_item.

Lemma cas_source raw q p d k t e v : proven_access Heap raw q (AtValue p) = Some (ACas d k t 0 (AtValue p) e v) ->
  raw = Let d k (RawCas t 0) [Tmp q;e;v].
Proof.
  unfold proven_access. intro E. repeat match type of E with
  | (if name_eqb ?x ?y then _ else _) = _ => destruct (name_eqb x y) eqn:Same
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E; intros; apply term_eqb_eq in Same; subst; reflexivity.
Qed.

Lemma cas_shape x i : cas_item x i = true -> exists p side n al d k t e v,
  cas_ok x p n al d k t e v = true /\
  (forall b, reinst_lines (context x) b i = checked_lines (context x) p None side n Write al (rraw_cas (context x) t k d e v)) /\
  forall xs, selected_chunk xs i -> exists q old, xs =
    [prepared_guard q (Tmp p) side n Write al old; Let d k (RawCas t 0) [Tmp q;e;v]] /\ Amd64Checks.supported_check n al.
Proof.
  unfold cas_item. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: intro Good; lazymatch type of Good with cas_ok _ ?p ?n ?al ?d ?k ?t ?e ?v = true =>
    let side := match goal with |- context [FFused (HalfCheck ?bd _ _ _ _) _] => constr:(Some bd) | _ => constr:(@None bound) end in
    exists p,side,n,al,d,k,t,e,v; split; [exact Good|]; split;
    [intro label; unfold checked_lines; cbn [reinst_lines rpinst_lines access_place rflight_load]; rewrite ?app_assoc; reflexivity|];
    intros xs Pick; destruct (selected_check xs _ [] (Tmp p) side n Write al
      (ACas d k t 0 (AtValue (Tmp p)) e v) Pick eq_refl ltac:(repeat split; try congruence))
      as (q & old & raw & Eq & Access & Size & _); rewrite (cas_source _ _ _ _ _ _ _ _ Access) in Eq; now exists q,old
  end.
Qed.

(** A load or store can reuse a previous [[check]] without reading
    the header again. We accept the access when the check names the
    same pointer and some path still needs that pointer. After its
    last use, we can follow the address register across one jump. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate Dominance.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine
  Amd64RawLoad Amd64RawStore Amd64AllocatedHome Located LocatedAllocation SelectDriver
  SelectAccessSource SelectLayout SelectWindows SelectLoadForm SelectStoreForm SelectForwardUse.
From Backend Require LocatedForward SelectForwardWindow SelectAllocForm.
Import ListNotations.
Local Open Scope Z_scope.

Definition held_source x b eb off p q :=
  temp x q A && negb (kept x q) &&
  let pm := allocated_placement (fn x) (lowered x) (context x) in
  SelectForwardWindow.checked_since pm p q (SelectForwardWindow.incoming_check pm (fn x) (b_label b) p q)
    (rev (firstn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b)))).

Definition same_source x p := match action x with
  | Instruction ord eb off _ => match nth_error (fn_blocks (fn x)) ord with
    | Some b => match forward_suffix b eb off with
      | i::rest => match Validate.raw_access i with
        | Some (q,k,_,_) => LocatedForward.source (fn x) q p &&
            (path_use (fn x) (b_label b) p (i::rest) (b_jump b) ||
             match k with XPtr => false | _ => held_source x b eb off p q end)
        | None => false end
      | [] => false end
    | None => false end
  | _ => false end.

Definition forward_base x p off kind := let rc := context x in
  match slot (rc_cx rc) (KLower (KTmp p)) with
  | Some _ => fits_signed S32 off && temp x p P && kept x p && same_source x p &&
      match kind with XPtr => SelectLet.has_location rc p
      | _ => match nm_find p (rc_reg rc) with Some _ => true | None => false end end
  | None => false end.

(** A pointer load reads the [[lower]] from its slot to find the shadow
    array. Keeping the address alone suffices only for scalar accesses. *)
Definition forward_item x e := match e with
  | EPlain _ (PInst (FReused (ALoadPointer d off [AuxRead;LowerResolve;AddressRead] (AtValue (Tmp p))))) =>
    match slot (rc_cx (context x)) (KLower (KTmp d)) with
    | Some dest => (SelectAllocForm.address_ok (context x) d dest && negb (temp_is_w (context x) d)) &&
        (temp x d P && kept x d) && forward_base x p off XPtr
    | None => false end
  | EPlain _ (PInst (FReused (ALoad d k t off (AtValue (Tmp p))))) =>
    match SelectLoadLine.scalar_load t k, SelectLet.has_location (context x) d with
    | Some _, true => temp x d k && kept x d && forward_base x p off (XLoad t)
    | _,_ => false end
  | EPlain _ (PInst (FReused (AStore w off v (AtValue (Tmp p))))) =>
    match integer_store_size w, Semantics.width_value_class w with
    | Some _, Some k => rc_framed (context x) && store_value x v k && forward_base x p off (XWidth w)
    | _,_ => false end
  | _ => false end.

Definition fam_forward := access_family true forward_item.

(** An annotation can sit between two instructions that the processor
    runs back to back. We skip those annotations when looking for the
    next use, but keep them in the located program. *)
Lemma same_source_at x ord eb off e b pre g post p i q kind delta rights :
  action x = Instruction ord eb off e -> nth_error (fn_blocks (fn x)) ord = Some b ->
  aligned (lowered x) b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  filter unlocated (source g) = [i] -> Validate.raw_access i = Some (q,kind,delta,rights) ->
  same_source x p = true -> LocatedForward.source (fn x) q p = true /\
  (path_use (fn x) (b_label b) p
    (filter unlocated (source g ++ flat_map source post ++ residual b (pre ++ g :: post))) (b_jump b) = true \/
   kind <> XPtr /\ held_source x b eb off p q = true).
Proof.
  intros Act Found Aligned Prefix Only Raw. unfold same_source.
  rewrite Act,Found,(forward_tail _ _ _ _ _ _ _ Aligned Prefix),filter_app,Only. cbn [app].
  rewrite Raw,andb_true_iff,orb_true_iff. destruct kind; intuition congruence.
Qed.

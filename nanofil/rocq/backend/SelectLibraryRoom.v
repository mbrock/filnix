(** A library can allocate heap objects while a caller still has
    local objects to allocate. We show that the heap stays below
    the space the caller needs for those objects. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Steps ExternalCalls.
From Backend Require Import SelectRuntime SelectLocalSpace OpenIR.
From Backend Require SelectBank.
Import ListNotations.
Local Open Scope Z_scope.

Definition may_nest md i := match i with
  | RawCall _ _ _ | Call _ (Tmp _) _ => true
  | Call _ (Global n) _ => match find_direct n md with
    | Some (Semantics.Defined g) => match local_objects g with [] => false | _ => true end
    | _ => false end
  | _ => false end.

(** A library may allocate below the local arena. If the caller still
    has locals to allocate, we need the lower bound that the runtime
    supplies for modules with nested calls. A standalone caller may
    lack that bound. *)
Definition nesting md := existsb (fun item => match item with
  | IFunc f => existsb (fun b => existsb (may_nest md) (b_insts b)) (fn_blocks f)
  | _ => false end) md.

Lemma nesting_sound md h : In (IFunc h) md -> local_objects h <> [] -> nesting md = true -> nested md.
Proof.
  intros H L Test. apply existsb_exists in Test as (item & Member & Test).
  destruct item; try discriminate.
  apply existsb_exists in Test as (b & B & Test). apply existsb_exists in Test as (i & At & Test).
  destruct i; try discriminate.
  - destruct callee as [p|z|n]; try discriminate.
    + exists f,b,h,r,args. repeat split; auto. right. left. now exists p.
    + cbn [may_nest] in Test. destruct (find_direct n md) as [[g|]|] eqn:Found; try discriminate.
      exists f,b,g,r,args. repeat split; auto.
      * exact (find_direct_in _ _ _ Found).
      * destruct (local_objects g); discriminate.
      * left. now exists n.
  - exists f,b,h,r,args. repeat split; auto. right. right. now exists callee.
Qed.

Lemma library_reserved ge site xs m o t lo hi n old : E_safe ge site xs m o t ->
  2^47 <= lo -> SelectBank.reserved lo hi n m old -> SelectBank.reserved lo hi n t old.
Proof.
  intros (born & u & sources & writes & releases & ys & Grow & _ & _ & Effect & _) High Before.
  assert (After : SelectBank.reserved lo hi n u old).
  { clear Effect. induction Grow as [m|m al size b bs u q Size Fresh [Base End] More IH]; [exact Before|].
    destruct Before as (P & A & Bound & Limit & Clear). apply IH. repeat split; try assumption.
    intros x Range i r Found Life. cbn [allocated m_regions object_region r_id] in Found.
    destruct (oid_eqb (new_id m b) i) eqn:E.
    - apply oid_eqb_eq in E. subst i. injection Found as <-. right. right.
      change (b < x /\ b + req_extent q <= x). lia.
    - rewrite lookup_retire in Found. destruct (object_region i _) as [s|] eqn:At; [|discriminate].
      injection Found as <-. unfold retire in *. destruct (victim q b s); [discriminate|exact (Clear x Range i s At Life)]. }
  destruct After as (P & A & Bound & Limit & Clear). repeat split; try assumption.
  intros x Range i r Found Life.
  destruct (proj1 (local_effect_kept _ _ _ _ _ _ Effect) _ _ Found) as (s & At & [->|[_ ->]]);
    [exact (Clear x Range i s At Life)|discriminate].
Qed.

Lemma pending_room w md c h ge site xs m o t lo n : SelectRuntime.ready w md c ->
  In (IFunc h) md -> local_objects h <> [] -> nesting md = true ->
  E_safe ge site xs m o t -> fst (local_space w) <= lo ->
  room (lo,snd (local_space w)) m n -> room (lo,snd (local_space w)) t n.
Proof.
  intros Ready InH Has Test Safe Low Room.
  refine (SelectBank.restore _ _ _ _ [] _ (library_reserved _ _ _ _ _ _ _ _ _ _ Safe _ (SelectBank.initially _ _ _ _ Room)) eq_refl).
  exact (Z.le_trans _ _ _ (local_high _ _ _ (initial_locals _ _ _ Ready) (nesting_sound _ _ InH Has Test)) Low).
Qed.

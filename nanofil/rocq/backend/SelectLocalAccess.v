(** The compiler combines a local [[check]] with the operation that
    uses its result. We recover both source instructions and the
    locations between them. The check supplies the entire offset. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Syntax.
From Backend Require Import Plan Layout Fuse EmitInst Regs SelectLayout SelectWindows
  SelectAccessSource SelectRenew.
Import ListNotations.
Local Open Scope Z_scope.

Definition local_raw_source q ac raw := match ac with
  | ALoad d k t off _ => raw = Let d k (RawLoad t off) [Tmp q]
  | AStore w off v _ => raw = RawStore w off v (Tmp q)
  | ALoadPointer d off es _ => raw = Let d P (RawLoadPointer off es) [Tmp q]
  | AStorePointer off v _ es => raw = RawStorePointer off v (Tmp q) es
  | _ => True end.

Lemma local_origin raw q x off ac : proven_access Local raw q (AtLocal x off) = Some ac ->
  local_raw_source q ac raw.
Proof.
  unfold proven_access. intro E. repeat match type of E with
  | (if name_eqb ?x ?y && ?test then _ else _) = _ => destruct (name_eqb x y && test) eqn:Both; [apply andb_true_iff in Both as [Same _]|discriminate]
  | (if name_eqb ?x ?y then _ else _) = _ => destruct (name_eqb x y) eqn:Same
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection E as <-; try exact I; apply term_eqb_eq in Same; now subst.
Qed.

Lemma local_pair xs idx x off n r al ac :
  selected_chunk xs (EPlain idx (PInst (FFused (CheckLocal x off n r al) ac))) ->
  exists q raw, xs = [Let q A (CheckLocal x off n r al) [];raw] /\
    local_raw_source q ac raw /\ access_offset ac = 0.
Proof.
  intro C. inversion C as [ys j pi Plan|a b reads j p q e First Second Flight]; subst.
  2: { unfold try_fuse_flight in Flight. repeat match type of Flight with
       | (match ?v with _ => _ end) = _ => destruct v end; discriminate. }
  destruct Plan as (fi & sy & payload & reads & F & L).
  assert (Fi : fi = FFused (CheckLocal x off n r al) ac).
  { unfold Abi.lower_inst in L. repeat match type of L with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection L as <- <-; reflexivity. }
  subst fi. inversion F as [single pr src rest fi take Step]; subst.
  unfold fused_step in Step. match type of Step with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] end.
  - destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
  - unfold fused_inst in Step. repeat match type of Step with
    | (match proven_access ?st ?raw ?q ?ptr with _ => _ end) = _ => destruct (proven_access st raw q ptr) eqn:Access
    | (if access_offset ?a =? 0 then _ else _) = _ => destruct (access_offset a =? 0) eqn:Zero
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Step; intros; subst.
    eexists _,_. split; [reflexivity|]. split; [exact (local_origin _ _ _ _ _ Access)|now apply Z.eqb_eq].
Qed.

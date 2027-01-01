(** The caller must recover precisely the space the callee releases.
    If a new stack object were still live but absent from the cleanup
    list, it would survive the return and violate the linked call's
    lifetime guarantee. *)
From Stdlib Require Import List.
From Nanofil Require Import Syntax Values Memory Semantics ExternalMachine.
From Backend Require LinkedIR SelectLocalFrame History Ledger.
Lemma refund w m last child t : Ledger.account w m last -> invalidate_locals child last = Some t ->
  LinkedIR.rows m t -> History.carry w m last child.
Proof.
  intros (locals & [P Bank] & Rows & New) Pop [_ Born].
  split; [exact P|]. intros c ls Prior S High Stable lo k Start K R.
  destruct (Bank c ls Prior S High Stable lo k Start K R) as (A & B & C & D & Clear).
  repeat split; try assumption. intros x X b r At Life. destruct (Clear x X b r At Life) as [Hit|Away]; [|now right].
  left. rewrite map_app,in_app_iff in Hit |- *. destruct Hit as [Temp|Old]; [left|now right].
  assert (Dec : forall x y : option oid, {x=y}+{x<>y}).
  { decide equality. destruct (oid_eqb a o) eqn:Eq; [left; now apply oid_eqb_eq|right; now apply oid_eqb_neq]. }
  destruct (in_dec Dec (Some b) (map snd child)) as [Yes|No]; [exact Yes|].
  destruct (Rows _ Temp _ At Life) as [_ [e [_ ->]]].
  rewrite <- (proj1 (SelectLocalFrame.return_other _ _ _ _ No Pop)) in At.
  destruct (Born _ _ (proj1 (New _ Temp)) At); discriminate.
Qed.

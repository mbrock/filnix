(** A library object supplies an address, while the loader supplies an
    expected key. We check both against the caller's actual link map.
    A local line or a destination in another file takes precedence. *)
From Stdlib Require Import String ZArith Bool.
From Stdlib Require Fin.
From Backend Require Import Amd64Flow Amd64File SelectImport SelectCrossEdge.
From Backend Require FunctionImage.
Local Open Scope Z_scope.

Section Image.
Context {count:nat} (files : Fin.t count -> file)
  (locate : Z -> option (Fin.t count * nat)).

Definition check i x key :=
  match FunctionImage.lookup files locate i x, external_at (addr (files i)) x,
        reporter_reason key with
  | None, Some found, None =>
      negb (x =? 0) && String.eqb found key && negb (String.eqb key "filc_optimized_access_check_fail")
  | _,_,_ => false end.

Lemma sound i x key : check i x key = true ->
  FunctionImage.lookup files locate i x = None /\ outside_entry (addr (files i)) x key.
Proof.
  unfold check. destruct (FunctionImage.lookup _ _ _ _) eqn:Away; [discriminate|].
  destruct (external_at _ _) as [s|] eqn:Ext; [|discriminate].
  destruct (reporter_reason _) eqn:Ordinary; [discriminate|].
  rewrite !andb_true_iff,negb_true_iff,String.eqb_eq,negb_true_iff,String.eqb_neq.
  intros [[_ ->] Ne]. split; [reflexivity|]. unfold outside_entry.
  unfold FunctionImage.lookup in Away. destruct (line_at _ _); [discriminate|].
  repeat split; assumption.
Qed.

(** Restrict a shared map to keys that the caller actually resolves.
    An accepted key has the same address in every accepting caller.
    No claim about a service's behavior follows from this check. *)
Variable shared : Z -> option string.
Definition restrict i x := match shared x with
  | Some k => if check i x k then Some k else None
  | None => None end.

Lemma coherent i x key : restrict i x = Some key ->
  shared x = Some key /\ symbol_address (rt (files i)) key = Some x /\
  FunctionImage.lookup files locate i x = None /\ outside_entry (addr (files i)) x key.
Proof.
  unfold restrict. destruct (shared x) as [k|]; [|discriminate].
  destruct (check i x k) eqn:H; [|discriminate]. injection 1 as <-.
  pose proof (sound _ _ _ H) as Ok. split; [reflexivity|]. split; [|exact Ok].
  exact (proj1 (external_linked _ _ (addr (files i)) x k (proj1 (proj2 (proj2 Ok))))).
Qed.
End Image.

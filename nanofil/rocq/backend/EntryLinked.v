(** The entry checks must inspect the very file that the linked image
    supplies to the adapter. The image check already covers the inventory
    of every file, including the one that receives the packet. *)
From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Syntax.
From Backend Require Import Amd64Machine SelectTerms SelectRep SelectRuntime SelectCrossEdge ImageViews.
From Backend Require BufferEntry DirectInventory LinkedSafety DirectEntry Ownership EntryTarget ImageBuild.
From Backend Require EntryInventory.
Import ListNotations.
Local Open Scope Z_scope.

(** An index selects the function from the actual module. We derive
    its public label and check the two arguments the body expects.
    The caller cannot supply a different function with the same name. *)
Definition select (md : Syntax.module) index :=
  match nth_error md index with
  | Some (IFunc f) =>
      match variadic_func f, fn_params f, fn_ret f, fn_blocks f, BufferEntry.label f with
      | false, [(W,_);(P,_)], RClass W, _ :: _, Some label => Some (f,label)
      | _,_,_,_,_ => None end
  | _ => None end.

Lemma selected md index f label : select md index = Some (f,label) ->
  In (IFunc f) md /\ variadic_func f = false /\ BufferEntry.label f = Some label /\
  (exists x y, fn_params f = [(W,x);(P,y)]) /\ fn_ret f = RClass W /\ fn_blocks f <> [].
Proof.
  unfold select. destruct (nth_error md index) as [item|] eqn:At; [|discriminate].
  destruct item as [g| | |]; try discriminate.
  destruct (variadic_func g) eqn:Fixed; [discriminate|].
  destruct (fn_params g) as [|[k x] rest] eqn:Params; [discriminate|].
  destruct k; try discriminate. destruct rest as [|[k y] rest]; [discriminate|].
  destruct k; try discriminate. destruct rest; [|discriminate].
  destruct (fn_ret g) as [k| | |] eqn:Ret; try discriminate. destruct k; try discriminate.
  destruct (fn_blocks g) eqn:Blocks; [discriminate|].
  destruct (BufferEntry.label g) eqn:Label; [|discriminate].
  injection 1 as <- <-. split; [eapply nth_error_In; exact At|].
  repeat split; try assumption; [now exists x,y|rewrite Blocks; discriminate].
Qed.

Lemma inventory image choices runtime V start first
    (passed : LinkedSafety.check_image image choices runtime V first = true) :
  DirectInventory.check (at_file V start)
    (program (LinkedSafety.files image choices runtime V first passed start)) (call_machine first) = true.
Proof.
  destruct (LinkedSafety.checks image choices runtime V start first passed) as (_ & _ & _ & Checked & _).
  pose proof (proj1 (forallb_forall _ _) Checked start (Ownership.full _ start)) as Row.
  exact (proj1 (proj1 (andb_true_iff _ _) Row)).
Qed.

Theorem checked image choices runtime V start first
    (passed : LinkedSafety.check_image image choices runtime V first = true) :
  let A := LinkedSafety.files image choices runtime V first passed start in
  let w := at_file V start in
  let raw := ImageBuild.files (LinkedSafety.symbols image) (LinkedSafety.image_base image)
    (LinkedSafety.modules image) (LinkedSafety.listings image) (LinkedSafety.addresses image)
    (LinkedSafety.size image) (LinkedSafety.accepted image choices runtime V first passed)
    (LinkedSafety.choose image choices) runtime (fun _ _ => None) in
  honest w (rt A) -> In (IFunc (call_function first)) (program A) ->
  variadic_func (call_function first) = false -> BufferEntry.label (call_function first) = Some (call_label first) ->
  represents_memory w (call_machine first) (call_memory first) ->
  lock_state w (bytes (call_machine first)) (tls (call_machine first)) = released ->
  registered_frame w = empty_frame ->
  (EntryTarget.check raw V (LinkedSafety.providers image choices) start first = true <->
   EntryInventory.image w A first).
Proof.
  intros A w raw Honest Member Fixed Label Start Free Empty.
  rewrite (EntryTarget.checked raw V (LinkedSafety.providers image choices) start first Honest Start Fixed).
  split; [intro Target|exact (EntryInventory.target w A first)].
  constructor; try assumption. exact (inventory image choices runtime V start first passed).
Qed.

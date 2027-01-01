(** A registered function fixes three words without fixing the integers
    that model their bytes. A generic function can keep its header while
    changing both public words and the private address of its body. *)
From Stdlib Require Import List ZArith Bool.
From Backend Require Import Amd64Machine Amd64Memory Amd64Word Amd64Step SelectRuntime
  SelectFootprint SelectCrossEdge ImageViews FixedSlots.
From Backend Require FastObject VarImage RemoteFixedControl IndirectStartup.
Import ListNotations.
Local Open Scope Z_scope.

Section Fast.
Import FastObject.
Let view := V register entry 135.
Let slots := inventory raw (fun _ => O) (fun _ _ => None) view providers T IndirectStartup.calls (arm view).
Let before := input entry 135.
Let after := set_bytes (fun x => if x =? base then bytes before x + 256 else bytes before x) before.

Example all_registered : slots = [base+16;base+8;base] /\ remaining (shared_world view) [n] slots = [].
Proof. vm_compute. repeat split. Qed.

Example words_only m : represents_memory (shared_world view) before m /\
  represents_memory (shared_world view) after m /\ bytes before base <> bytes after base /\
  forall a, In a slots -> forall t u, represents_memory (shared_world view) t u ->
    accessible S64 a t = true /\ word_at t a = word_at before a.
Proof.
  assert (Rep : represents_memory (shared_world view) before m) by (vm_compute; repeat split; easy).
  split; [exact Rep|]. split; [vm_compute; repeat split; easy|]. split; [vm_compute; discriminate|].
  apply (residual (shared_world view) (rt (raw i)) [n] slots before m (fun _ => false) runtime Rep).
  - rewrite (proj2 all_registered). reflexivity.
  - intros t u _ x Bad. discriminate.
Qed.
End Fast.

Section Mixed.
Import RemoteFixedControl.
Let slots := inventory raw (fun _ => O) (fun _ _ => None) V providers T calls calls.
Let rest := remaining (shared_world V) (map fst providers) slots.
Example mixed_words : slots = [4112;4104;4096;4176;4168;cell] /\ rest = [4176;4168;cell].
Proof. vm_compute. repeat split. Qed.
End Mixed.

From Backend Require Import SelectRep.
Section Generic.
Import VarImage.
Let w := World (fun _ _ => False) (fun _ _ _ => False)
  (fun u _ => function_header u base /\ accessible S32 32 u = true)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None)
  [] 2064 (I.lower T) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0).

Lemma generic_runtime : honest w (rt (raw i)).
Proof.
  constructor; try solve [unfold contract; intros; discriminate]; try solve [intros; discriminate]; try reflexivity.
  all: try solve [intros n which o info []].
  all: try solve [intros name b Pin; destruct (pin _ _ Pin) as [-> ->]; split; [vm_compute; reflexivity|]; intros v m H; exact (proj1 H)].
  all: try solve [intros v m H; exists 32; split; [vm_compute;reflexivity|]; split; [vm_compute; easy|exact (proj2 H)]].
  all: try solve [intros c name v t H; contradiction (checked_valid _ _ _ H)].
  all: try solve [intros name v H; contradiction (checked_valid _ _ _ H)].
  all: try solve [intros name v why H; contradiction (checked_valid _ _ _ H)].
  all: try solve [unfold atomic_update; intros c v K m ro arrays b p H; contradiction (checked_valid _ _ _ H)].
  all: intros; contradiction.
Qed.

Let initial := input target.
Let changed := set_bytes (write_at S64 (write_at S64 (bytes (input 0)) (base+8) 0) (base+16) 1) (input 0).
Example generic_changes m : honest w (rt (raw i)) /\
  represents_memory w initial m /\ represents_memory w changed m /\
  remaining w [n] [base-16;base-8;base+8;base+16;cell] = [base+8;base+16;cell] /\
  word_at initial (base+8) <> word_at changed (base+8) /\
  word_at initial (base+16) <> word_at changed (base+16) /\ word_at initial cell <> word_at changed cell.
Proof. split; [exact generic_runtime|]. vm_compute. repeat split; easy. Qed.
End Generic.

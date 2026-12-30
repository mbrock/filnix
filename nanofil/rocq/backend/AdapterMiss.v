(** The runtime can refuse a half-published cache. Even when both
    words are zero, a provider that borrows only against the named
    parameters cannot meet the adapter's [[getter]] contract. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectImportedExample ViewFiles ViewReady ViewCold
  LockHeap LockHelpers LockReady AdapterFiles AdapterReady AdapterRun AdapterVisit.
From Backend Require ImageOrigin PacketRoot Amd64GetterCold SelectRetained.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Abbreviation execute := (replay files locate reloc).
Definition half := set_bytes (write_at S64 (bytes before) 16 64) before.
Example half_stop : word_at half 16 = 64 /\ word_at half 24 = 0 /\
  match execute 11 [] src 42 half with
  | Some ([into i p _ j q],k,r,v) => i = src /\ p = 42%nat /\ j = dst /\ q = 153%nat /\
    k = dst /\ r = 165%nat /\ match nth_error (code (files k)) r with
    | Some l => match step files locate reloc k r quiet l v with
      | Some (done (RuntimeStop name why),_) => name = Amd64GetterCold.begin_name /\ why = Exhausted /\
        allowed_stop (world_at dst) name v why
      | _ => False end
    | _ => False end
  | _ => False end.
Proof. vm_compute. repeat split. now right. Qed.

Definition at_start := match execute 9 [] src 42 before with Some (_,_,_,v) => v | _ => input end.
Lemma helper_reached : reached [into src 42 before dst 153] dst 165 at_start.
Proof.
  assert (T : match execute 9 [] src 42 before with
    | Some (log,i,p,_) => log = [into src 42 before dst 153] /\ i = dst /\ p = 165%nat
    | _ => False end).
  { rewrite push. generalize [into src 42 before dst 153]. intro log. vm_compute. repeat split. }
  unfold at_start. destruct (execute 9 [] src 42 before) as [[[[log i] p] v]|] eqn:R; [|contradiction].
  destruct T as [-> [-> ->]]. eapply replay_steps; [exact arrived|exact R].
Qed.
Lemma helper_history : represented true at_start memory.
Proof.
  split; [|vm_compute; easy]. apply (move input at_start memory (proj1 initial_input)).
  - intros x X. vm_compute. reflexivity.
  - assert (Same : forallb (fun i => bytes at_start (Z.of_nat i) =? bytes input (Z.of_nat i)) (seq 48 32) = true)
      by (vm_compute; reflexivity).
    intros x X. apply forallb_forall with (x:=Z.to_nat x) in Same; [|rewrite in_seq; lia].
    rewrite Z2Nat.id in Same by lia. now apply Z.eqb_eq.
Qed.
Definition named_only := Views (base true) (fun _ => permit)
  (fun _ c _ _ => high (call_machine c) /\ fn_params (call_function c) <> [])
  (rows_of V) (imports_of V) (origins_of V) (same_rows V) (same_origins V).
Example insufficient : let W := active_world named_only dst D in
  (forall name v, borrows W origin name v) /\ ~ cold_sites files locate reloc (world_at src) W src origin dst 153 key.
Proof.
  intros W. split; [intros; split; [exact above|discriminate]|]. intro Sites.
  assert (Site : site input Amd64GetterCold.begin_name at_start).
  { split; [vm_compute; easy|]. split; [vm_compute; reflexivity|]. split; [left; vm_compute; reflexivity|right; right; now left]. }
  destruct (Sites 42%nat before pair false eq_refl eq_refl binding eq_refl accepted (or_introl eq_refl)
    [] 165%nat Amd64GetterCold.begin_name at_start memory empty_depth helper_reached eq_refl
    (or_introl eq_refl) helper_history Site ltac:(change (coherent at_start released); apply clean)) as (_ & _ & _ & _ & Bad).
  exact (Bad eq_refl).
Qed.

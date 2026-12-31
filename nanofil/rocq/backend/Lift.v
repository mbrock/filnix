(** Stores can change bytes without changing which objects exist.
    When the next cut has the same regions, the driver keeps the
    allocation history alongside its usual invariant. *)
From Stdlib Require Import Relations.
From Backend Require Import Amd64Machine Amd64Flow Amd64File Located SelectTerms SelectRouting SelectDriver SelectInv.
From Backend Require ExitHistory.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition recorded w L (state : function_call -> lconfig -> nat -> machine -> Prop) c l p u :=
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) /\ state c l p u.

(** A nested return frees its local objects before execution reaches
    the next cut. We take the region table after that cleanup. *)
Lemma from_memory {rt code} {a : addresses rt code} (mode : routing a) (E : OpenIR.effect) owned result ge lo cut os md state c l p u w L m :
  run_by mode (OutsideStep:=E) owned result ge lo cut (region_post m (rep os md state)) c false l p u ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) m ->
  run_by mode (OutsideStep:=E) owned result ge lo cut (rep os md (recorded w L state)) c false l p u.
Proof.
  intros Run H. eapply settle_by; [|exact Run].
  intros last j v _ [Same [Site Inv]]. exists last. split; [apply rt_refl|].
  exact (conj Site (conj (ExitHistory.same _ _ _ _ _ H Same) Inv)).
Qed.

Lemma lift {rt code} {a : addresses rt code} (mode : routing a) (E : OpenIR.effect) owned result ge lo cut os md state c l p u w L :
  run_by mode (OutsideStep:=E) owned result ge lo cut (region_post (lc_mem l) (rep os md state)) c false l p u ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
  run_by mode (OutsideStep:=E) owned result ge lo cut (rep os md (recorded w L state)) c false l p u.
Proof. apply from_memory. Qed.
End PrivateRoots.

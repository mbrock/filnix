(** A function that receives an argument packet has no incoming argument
    slots on the stack. Its [[fast-generic-convention|adapter]] can still
    call helpers. We use the original function to find their permissions
    and the physical stack to determine which bytes they may borrow. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax.
From Backend Require Import SelectTerms SelectRuntime SelectCrossEdge ImageViews.
From Backend Require BufferedOrigin ColdOrigin PacketRoot StackWindow Joint DirectGrants
  DirectManifest NextChoice.

(** Removing the parameters can change the function, so the physical
    lender need not occur in the module. The original function does. *)
Lemma member w md c how : BufferedOrigin.source w md c how -> In (IFunc (call_function c)) md.
Proof.
  destruct how; [|intros [M _]; exact M].
  cbn [BufferedOrigin.source]. destruct (BufferedOrigin.fixed_buffer c).
  - intros (_ & site & xs & [M _] & _). exact M.
  - intros Source. apply ColdOrigin.source_entry in Source as [R|R].
    + exact (proj1 (proj1 (initial_call _ _ _ R))).
    + exact (proj1 (PacketRoot.Generic.initial_call _ _ _ R)).
Qed.

(** A runtime that decides whether to lend by looking at the machine
    satisfies this rule. A runtime that inspects the parameter list
    must justify the shorter loan separately. *)
Definition accepts_lender w := forall c n v,
  borrows w c n v -> borrows w (BufferedOrigin.lender c) n v.

(** The [[getter]] sees the same stack pointer, limit and thread under
    both descriptions. Only the permission to borrow needs transferring. *)
Theorem loans {count} (raw : Fin.t count -> file) V names first locate relocate i D c how :
  let files := NextChoice.image raw (DirectManifest.owner names) V in
  DirectGrants.guarded_grants files V first locate relocate ->
  accepts_lender (at_file V i) -> DirectGrants.frame first (call_machine c) ->
  BufferedOrigin.source (active_world V i D) (program (files i)) c how ->
  Joint.loans raw V names locate relocate i D c.
Proof.
  intros files Grants Accept Frame Source n v m Names Local Stay Rep Site Lock Input.
  unfold data_getter_site in Site. rewrite !StackWindow.machine_of_lender in Site,Lock,Input.
  destruct (Grants i c n v m Local Stay Names Frame (member _ _ _ _ Source) Rep Site Lock Input)
    as [Valid Borrow]. exact (conj Valid (Accept c n v Borrow)).
Qed.

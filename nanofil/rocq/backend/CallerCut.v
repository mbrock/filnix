(** The provider needs the caller's live objects and the space left for
    new ones. It need not know which helper allocated each object. *)
From Stdlib Require Import List.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Located SelectTerms SelectRuntime SelectCrossEdge ImageViews SelectDriver.
From Backend Require DirectManifest NextChoice JointPolicy JointInvariant SelectImportRoots SelectInv SelectReserved LiveReturn.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Calls.
Context {count:nat}.
Variable raw : Fin.t count -> file.
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Variable i : Fin.t count.
Variable D : footprint.
Let A := NextChoice.image raw (DirectManifest.owner providers) V i.
Let w := active_world V i D.
Definition cut how c l site xs :=
  JointPolicy.path (private:=extra) raw V providers i how (JointInvariant.initial raw V providers i c) l /\
  SelectImportRoots.call_at l site /\
  map_option (arg_x (env A) (fr_env (c_frame (config_of (layout_of (program A)) l)))) (site_args site) = Some xs /\
  SelectInv.balance w true c (lc_frame l) (lc_callers l) (lc_mem l) /\
  SelectReserved.local_rows w (lc_mem l) (LiveReturn.waiting l).

Lemma forget how c l site xs : JointInvariant.cut (extra:=extra) raw V providers i D how c l site xs -> cut how c l site xs.
Proof. intros (Path & Call & Args & _ & Bank). exact (conj Path (conj Call (conj Args Bank))). Qed.
End Calls.
End PrivateRoots.

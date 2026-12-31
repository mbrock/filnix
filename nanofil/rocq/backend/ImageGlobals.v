(** A file imports a function when another file supplies its definition.
    The loader pins the name by recording the address of its function
    object. For imported data, a live global region means that memory
    still contains the global object at the payload address. *)
From Stdlib Require Import Bool.
From Nanofil Require Import Values Memory.
From Backend Require Import SelectRuntime.

Definition pin w n := match function_lower w n with Some _ => true | None => false end.
Definition foreign_fn w n := imported w n && pin w n.
Definition live m g := exists obj, object_region (global_id (payload_base g)) (m_regions m) = Some obj /\
  r_kind obj = GlobalData /\ r_life obj = Live.

Lemma pin_ok w n : pin w n = true -> exists b, function_lower w n = Some b.
Proof. unfold pin. destruct (function_lower w n); [eauto|discriminate]. Qed.
Lemma foreign_ok w n : foreign_fn w n = true -> imported w n = true /\ exists b, function_lower w n = Some b.
Proof. unfold foreign_fn. rewrite andb_true_iff. intros [A B]. exact (conj A (pin_ok w n B)). Qed.

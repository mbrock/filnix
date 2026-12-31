(** A missed call identifies a function through the destination environment.
    Without the build certificate the destination program can omit it.
    No top-level theorem uses this counterexample. *)
From Stdlib Require Import List Fin.
From Backend Require Import SelectCrossEdge SelectTerms SelectRuntime.
From Backend Require Import RelayFirst.
From Nanofil Require Import Syntax.
From Backend Require BufferedOrigin GenericMiss ImageViews.
From Backend Require Import MissEntry.
Import ListNotations RelayFirst.Pair.

(** Keep the compiled lines, environment and addresses but erase the
    destination program. The caller still sees the same machine event. *)
Definition erased z := let f := files z in
  File (if Fin.eq_dec z i then program f else []) (code f) (rt f) (addr f) (env f) (table f).

(** The [[fast-generic-convention|adapter]] still receives the original packet. *)
Lemma still_misses : GenericMiss.miss erased locate no_reloc V link i p u j 60 empty_frame first
  BufferedOrigin.ordinary saved_bytes child mode receipt /\ variadic_func (call_function child) = true.
Proof. split; [exact RelayFirst.instance|reflexivity]. Qed.

(** The empty program cannot supply the provider's function. *)
Lemma no_entry : forall K ro site ys words rc,
  ~ entry (ImageViews.active_world V j saved_bytes) (program (erased j)) child K ro site ys words rc.
Proof. intros K ro site ys words rc [[Missing _] _]. exact Missing. Qed.

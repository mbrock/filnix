(** Before a packet call to a library, the caller reads a zero signature
    and the address of a [[fast-generic-convention|generic entry]].
    Several files can read the same function object. We check the two
    words once for each distinct pair of object and destination. The
    library still owes a separate reply to each caller. *)
From Stdlib Require Import List Bool ZArith.
From Stdlib Require Fin.
From Backend Require Import Amd64Word Amd64Machine Amd64Step Amd64Flow
  SelectRuntime SelectImport ImageViews.
From Backend Require LibraryMixed LibraryOffer LinkedRequests Ownership PacketWords.
Import ListNotations.
Local Open Scope Z_scope.

Definition same (x y : option (Z * Z)) : {x = y} + {x <> y}.
Proof. decide equality. decide equality; apply Z.eq_dec. Defined.

Section Image.
Context {count : nat} (V : @views count) (library : Fin.t count -> LibraryOffer.manifest)
  (required : Fin.t count -> list LinkedRequests.service).
Let w := shared_world V.

(** A missing binding fails the check. Two files that disagree about
    the destination keep both rows, so no startup state can pass. *)
Definition row i r := match r with
  | LinkedRequests.Generic n =>
      match library i n, function_lower w n with
      | Some spec,Some b => [Some (b,LibraryMixed.destination spec)]
      | _,_ => [None] end
  | _ => [] end.
Definition objects := nodup same (flat_map (fun i => flat_map (row i) (required i)) (Ownership.enumerate count)).

Definition check v := forallb (fun obj => match obj with
  | Some (b,pc) => (b+24 <=? size_modulus S64) && PacketWords.read v (b+16,0) && PacketWords.read v (b+8,pc)
  | None => false end) objects.

(** The runtime keeps these words readable and unchanged. It need not
    know which file requested the object or which frames are active. *)
Definition preserved v := forall b pc, In (Some (b,pc)) objects -> forall a, a = b+16 \/ a = b+8 ->
  forall t m, represents_memory w t m -> accessible S64 a t = true /\ word_at t a = word_at v a.

Theorem header v : check v = true -> preserved v -> forall i n,
  In (LinkedRequests.Generic n) (required i) -> forall spec b,
  library i n = Some spec -> function_lower w n = Some b ->
  generic_header w b (LibraryMixed.destination spec).
Proof.
  intros Test Keep i n Used spec b Spec Lower. set (pc := LibraryMixed.destination spec).
  assert (InList : In (Some (b,pc)) objects).
  { apply nodup_In,in_flat_map. exists i. split; [apply Ownership.full|].
    apply in_flat_map. exists (LinkedRequests.Generic n). split; [exact Used|].
    cbn [row]. rewrite Spec,Lower. now left. }
  apply forallb_forall with (x:=Some (b,pc)) in Test; [|exact InList].
  unfold PacketWords.read in Test. cbn [fst snd] in Test.
  rewrite !andb_true_iff,Z.leb_le,!Z.eqb_eq in Test. destruct Test as [[Range [_ Sig]] [_ Dest]].
  split; [exact Range|]. intros t m Rep.
  destruct (Keep b pc InList (b+16) (or_introl eq_refl) t m Rep) as [A S].
  destruct (Keep b pc InList (b+8) (or_intror eq_refl) t m Rep) as [B P].
  now rewrite S,P,Sig,Dest.
Qed.
End Image.

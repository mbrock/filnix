(** The ordinary [[getter]] test rejects exported data that needs
    relocations. A second test can accept a read-only table when the
    loader has checked its entries. Both tests must identify the file
    and line that the processor actually calls. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Amd64ProcedureLoop
  Gimso SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require ColdGetter DirectGetter DirectProvider ImageEnvironment Frozen.
Import ListNotations.
Local Open Scope string_scope.

Section Alternative.
Context {count : nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (relocate : Fin.t count -> string -> option Z) (V : @views count) (T : ImageEnvironment.table)
  (data : list Frozen.object) (hs : list Frozen.handle) (s : Frozen.store)
  (frames : list Frozen.frame) (gs : list Frozen.global) (i : Fin.t count).
Let A := files i.
Let table := ColdGetter.check files locate relocate V T data hs s frames gs i.
Let plain := DirectProvider.check files locate relocate V i.

(** Keep the existing library and compiled routes first. The caller
    must agree with the returned pointer on the additional route too. *)
Definition check n := plain n || match table n with Some _ => true | None => false end.
Definition provided n := DirectGetter.library files V i n ||
  (DirectGetter.agrees (at_file V i) (env A) n && check n).

Lemma preserves n : DirectGetter.provided files locate relocate V i n = true -> provided n = true.
Proof.
  unfold DirectGetter.provided,provided,check,plain,A.
  destruct (DirectGetter.library files V i n), (DirectGetter.agrees (at_file V i) (env (files i)) n),
    (DirectProvider.check files locate relocate V i n); simpl; congruence.
Qed.

(** An indirect name can also denote a function. The table check
    excludes every direct call through that name and records the
    destination before accepting the loader's description. *)
Lemma target n u j q g a its k r : table n = Some (k,r,g,a,its) ->
  (value_only_import (program A) n \/ outside_name (program A) n) ->
  foreign files locate relocate i (ins0 "call" [plt (DirectProvider.sym_of n)]) u = Some (j,q) ->
  k = j /\ r = q /\ value_only_import (program A) n.
Proof.
  intros Test Kind Hit. unfold table,ColdGetter.check in Test. unfold foreign in Hit.
  set (key := DirectProvider.sym_of n) in *.
  assert (Dest : destination files locate relocate i (ins0 "call" [plt key]) u =
    match relocate i key with Some x => FunctionImage.lookup files locate i x | None => None end).
  { unfold destination,file_decode,local_call. cbn [helper_form ins0 plt].
    destruct (label_pc (code (files i)) key); reflexivity. }
  rewrite Dest in Hit. destruct (relocate i key) as [x|]; [|discriminate].
  unfold FunctionImage.lookup in Hit. destruct (line_at _ _) in Hit; [destruct (Fin.eq_dec i i); congruence|].
  destruct (imported_data _ _) as [[b []]|] in Test; try discriminate.
  destruct (locate x) as [[dst pc]|]; [|discriminate].
  destruct (Fin.eq_dec i dst); [discriminate|]. injection Hit as E F. subst dst pc.
  destruct (_ && _) eqn:Call in Test; [|discriminate].
  destruct (ColdGetter.row _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[t xs]|] in Test; [|discriminate].
  injection Test as J Q _ _ _. subst k r. split; [reflexivity|]. split; [reflexivity|].
  destruct Kind as [Value|[(f & b' & d & args & Fn & Block & Op) _]]; [exact Value|].
  apply andb_true_iff in Call as [_ NoCall]. apply negb_true_iff in NoCall.
  exfalso. apply Bool.diff_true_false. rewrite <- NoCall. symmetry. apply existsb_exists.
  exists (IFunc f). split; [exact Fn|]. apply existsb_exists. exists b'. split; [exact Block|].
  apply existsb_exists. exists (Call d (Global n) args). split; [exact Op|apply term_eqb_refl].
Qed.

Variable D : footprint.
Let w := active_world V i D.

(** Every accepted compiled call has the same return and binding
    guarantees. On the table route the continuation also learns
    which declaration to track from startup to the current cut. *)
Theorem resolved n u j q : check n = true -> environment_of (program A) (rt A) (env A) -> honest w (rt A) ->
  (value_only_import (program A) n \/ outside_name (program A) n) ->
  foreign files locate relocate i (ins0 "call" [plt (DirectProvider.sym_of n)]) u = Some (j,q) ->
  getter_route files locate i j q n /\ provider_row files w (at_file V j) i j n /\
  (forall p, nth_error (code A) p = Some (ins0 "call" [plt (DirectProvider.sym_of n)]) -> getter_return_pc files locate i p j) /\
  (forall k, DirectProvider.sym_of n = DirectProvider.sym_of k -> getter_binding files w i j k -> n = k) /\
  (plain n = true \/ (value_only_import (program A) n /\ exists g a its,
    table n = Some (j,q,g,a,its) /\ data_binding files w i j n g /\ imported_data w n = Some (g,true))).
Proof.
  unfold check. intros Test Env Honest Kind Hit. destruct (plain n) eqn:Old.
  - destruct (DirectProvider.resolved files locate relocate V i D n u j q Old Env Honest Kind Hit)
      as (Route & Row & PC & Same & _). auto 6.
  - destruct (table n) as [[[[[k r] g] a] its]|] eqn:New; [|discriminate].
    destruct (target _ _ _ _ _ _ _ _ _ New Kind Hit) as (J & Q & Value). subst k r.
    destruct (ColdGetter.sound files locate relocate V T data hs s frames gs i D n j q g a its New Value Env Honest)
      as (Route & Bind & Import & Row & PC & Same & _).
    split; [exact Route|]. split; [exact Row|]. split; [exact PC|]. split; [exact Same|].
    right. split; [exact Value|]. exists g,a,its. auto.
Qed.
End Alternative.

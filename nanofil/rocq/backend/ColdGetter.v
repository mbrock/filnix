(** A caller can import a read-only table whose entries point to private
    objects in another file. The [[getter]] must return the table that
    the loader checked, and the collector must see every pointer in it. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Amd64ProcedureLoop Amd64Checks
  Located Gimso SelectRuntime SelectCrossEdge FunctionImage ImageViews DirectProvider.
From Backend Require ColdProvider ColdPublication FrozenCold GetterReturn Ownership ImageEnvironment
  SelectGetterRoots SelectRetained SelectHelper ImagePoint ImageOrigin ImageGetterRow SelectGetter
  Amd64Asm Amd64Word Amd64GetterCold EmitData SelectRep SelectCold ColdVisit ImageCold FileCuts ColdOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Image.
Context {count : nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (relocate : Fin.t count -> string -> option Z) (V : @views count) (T : ImageEnvironment.table)
  (data : list Frozen.object) (hs : list Frozen.handle) (s : Frozen.store)
  (frames : list Frozen.frame) (gs : list Frozen.global) (i : Fin.t count).
Let A := files i.
Let index := Ownership.number count.

(** The relocation chooses the provider. We replay its declaration and
    compare both the cache and the table label with that file's linkage. *)
Definition row j q n g := let B := files j in
  match label_pc (code B) (sym_of n),
        ColdProvider.replay T (fun _ => Some (program B)) (index i) n (index j) data hs s frames gs with
  | Some r, Some (_,h,a,its) =>
    if Nat.eqb q r && Z.eqb (address h) (address g) && Z.eqb (payload_base h) (payload_base g) &&
      located_at (symbol_address (rt B) (ColdProvider.table_name n)) a &&
      located_at (symbol_address (rt B) (".LpizlonatedGP_" ++ name_text n)) (address g) &&
      located_at (symbol_address (rt B) (data_object_symbol (name_text n))) (payload_base g-16) &&
      cache_ok (at_file V j) n g true &&
      Amd64Asm.immediate_fits Amd64Word.S32 (Zlength (rev' (snd (EmitData.payload_items its 0 [])))) &&
      GetterReturn.checked files locate i n j
    then Some (a,its) else None
  | _,_ => None end.

Definition check n := match relocate i (sym_of n), imported_data (at_file V i) n with
  | Some x, Some (g,true) => match locate x with
    | Some (j,q) => if Fin.eq_dec i j then None else
      if located_at (symbol_address (rt A) (sym_of n)) x && unambiguous (program A) n &&
        negb (existsb (fun it => Validate.calls_global it n) (program A))
      then option_map (fun '(a,its) => (j,q,g,a,its)) (row j q n g) else None
    | None => None end
  | _,_ => None end.

Variable D : footprint.
Let w := active_world V i D.
Let resolve j := ColdProvider.resolve T (index j) (program (files j)).

(** The caller and provider must agree on the address and permission.
    The result also identifies the loader test for this exact declaration. *)
Theorem sound n j q g a its : check n = Some (j,q,g,a,its) ->
  value_only_import (program A) n -> environment_of (program A) (rt A) (env A) -> honest w (rt A) ->
  getter_route files locate i j q n /\ data_binding files w i j n g /\ imported_data w n = Some (g,true) /\
  provider_row files w (at_file V j) i j n /\
  (forall p, nth_error (code A) p = Some (ins0 "call" [plt (sym_of n)]) -> getter_return_pc files locate i p j) /\
  (forall k, sym_of n = sym_of k -> getter_binding files w i j k -> n = k) /\
  In (IData n (LRo (TAtom "export")) 8 its) (program (files j)) /\
  symbol_address (rt (files j)) (ColdProvider.table_name n) = Some a /\
  Amd64Asm.immediate_fits Amd64Word.S32 (Zlength (rev' (snd (EmitData.payload_items its 0 [])))) = true /\
  FrozenCold.start data hs s frames gs (program (files j)) (resolve j) a n its (payload_base g) = true.
Proof.
  unfold check. destruct (relocate _ _) as [x|]; [|discriminate].
  destruct (imported_data _ _) as [[h []]|] eqn:Import; try discriminate.
  destruct (locate x) as [[k r]|] eqn:Dest; [|discriminate].
  destruct (Fin.eq_dec i k) as [|Ne]; [discriminate|].
  destruct (_ && _) eqn:Call; [|discriminate]. unfold row. cbv zeta.
  destruct (label_pc _ _) as [p|] eqn:Label; [|discriminate].
  destruct (ColdProvider.replay _ _ _ _ _ _ _ _ _ _) as [[[[md b] t] xs]|] eqn:Replay; [|discriminate].
  destruct (_ && GetterReturn.checked files locate i n k) eqn:Test; [|discriminate].
  cbn [option_map]. intros [= <- <- <- <- <-] Value Env Honest.
  rewrite !andb_true_iff,Nat.eqb_eq,!Z.eqb_eq in Test.
  destruct Test as [[[[[[[[Eq X] Y] Table] GP] Obj] Cache] Fits] PC]. subst p.
  assert (b = h) by (destruct b,h; cbn in X,Y; congruence). subst b.
  destruct (ColdProvider.linked _ _ _ _ _ _ _ _ _ _ _ _ _ _ Replay) as (M & Body & _ & _ & _ & Start).
  injection M as E. subst md. rewrite !andb_true_iff in Call. destruct Call as [[Addr Unique] _].
  unfold located_at in Addr,Table,GP,Obj.
  destruct (symbol_address _ _) eqn:S in Addr; [|discriminate].
  destruct (symbol_address _ _) eqn:R in Table; [|discriminate].
  destruct (symbol_address _ _) eqn:G in GP; [|discriminate].
  destruct (symbol_address _ _) eqn:O in Obj; [|discriminate].
  apply Z.eqb_eq in Addr,Table,GP,Obj. subst.
  split; [exact (conj Ne (conj Label (ex_intro _ x (conj S Dest))))|].
  change (imported_data w n = Some (h,true)) in Import.
  split.
  - split; [exact Value|]. exists true. split.
    { exists (LRo (TAtom "export")),8,xs,[EmitData.FlReadonly]. now split. }
    split; [exact Import|]. split; [exact G|]. split; [exact O|].
    apply (linked_imported_value _ _ _ Env n _ _ Value).
    unfold imported_data in Import. destruct (existsb _ _) eqn:L; [|discriminate].
    pose proof (linked_data _ _ Honest _ _ _ Import) as Link. rewrite L in Link. exact (proj2 (proj2 (proj2 Link))).
  - split; [reflexivity|]. split.
    + intros h' bit _ Row. rewrite Import in Row. injection Row as E F. subst h' bit.
      unfold cache_ok in Cache. destruct (data_cache _ _) as [[c bit]|]; [|discriminate].
      rewrite !andb_true_iff,!Z.eqb_eq,negb_true_iff in Cache. destruct Cache as [[[CX CY] B] N].
      apply Bool.eqb_prop in B. destruct c,h. cbn in CX,CY. subst. now split.
    + split; [exact (GetterReturn.sound files locate i n k PC)|].
      split; [intros z; exact (DirectProvider.same files V i D n k z Unique)|]. auto 6.
Qed.

(** The caller needs the table in its current IR memory. The loader
    checked an earlier memory, so the proof that carries the entries
    to this cut remains separate from the provider's return contract. *)
Definition request n j q g a its l u :=
  check n = Some (j,q,g,a,its) /\
  foreign files locate relocate i (ins0 "call" [plt (sym_of n)]) u = Some (j,q) /\
  SelectHelper.miss u g /\ ColdPublication.contents (lc_mem l) (payload_base g) (resolve j) its.

(** The runtime may stop at any of the three helper calls. If it
    returns, the caller gets the same IR memory and a published cache.
    The provider borrows the caller's roots and the backing stack. *)
Definition helpers := [Amd64GetterCold.begin_name;Amd64GetterCold.end_name;SelectHelper.relocator].

Theorem visit n j q g a its c l p u K flags arrays :
  request n j q g a its l u -> value_only_import (program A) n ->
  environment_of (program A) (rt A) (env A) -> honest w (rt A) ->
  ImageOrigin.source w (program A) c -> built (files j) -> honest (active_world V j D) (rt (files j)) ->
  nth_error (code A) p = Some (ins0 "call" [plt (sym_of n)]) ->
  (exists log, reaches files locate relocate i c log i p u /\ depth log O) ->
  FileCuts.pushable files i p u -> room c u ->
  ImageCold.permissions files locate relocate V D i c helpers j q p u ->
  SelectRetained.retained_on w (program A) c l u K flags arrays -> SelectCold.entry_roots w c l K u ->
  exists state, ImageCold.visits_for files locate relocate V D i c helpers j p u
    (cold_result files w i c l K flags u g true) state /\
    state q (SelectRep.push_address u (address_of (addr A) (S p))).
Proof.
  intros (Test & Route & Miss & _) Value Env Honest Source Built H Line Reach Push Room Sites State Roots.
  destruct (sound _ _ _ _ _ _ Test Value Env Honest) as
    (Target & Bind & Import & Provider & Return & _ & Decl & Table & Fits & _).
  eapply (ColdVisit.visit_for files locate relocate V D i c j p u q
    (ImageOrigin.source w (program A) c) helpers n l K flags arrays g true);
    [|now left|simpl; auto|].
  - intro Src. split; [exact (ColdOrigin.source_preservation _ _ _ Src)|exact (ColdOrigin.private_outside _ _ _ Src)].
  - split; [exact Line|]. split; [exact Route|]. split; [exact Reach|]. split; [exact Source|].
    split; [exact Built|]. split; [exact H|]. split; [exact Target|]. split; [exact (Return p Line)|].
    split; [exact Push|]. split; [exact Room|]. split; [exact Bind|]. split; [exact Import|]. split; [exact Provider|].
    split.
    + exists (LRo (TAtom "export")),8,its,[EmitData.FlReadonly]. split; [exact Decl|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Fits|]. intros _. split; [simpl; auto|now exists a].
    + split; [exact Sites|]. split; [exact Miss|]. split; [exact State|]. now split.
Qed.

(** Once the provider returns, the caller recovers the imported pointer.
    The same retained heap gives the collector a path from the published
    cache to each leaf, including repeated references to one object. *)
Theorem receive n j q g a its c l u K flags t :
  request n j q g a its l u -> value_only_import (program A) n ->
  environment_of (program A) (rt A) (env A) -> honest w (rt A) -> ready w (program A) c ->
  cold_result files w i c l K flags u g true t ->
  SelectGetterRoots.getter_return w (program A) (env A) c n u l K flags t /\
  exists K' flags' arrays', SelectGetter.growth (lc_mem l) K K' flags flags' /\
    SelectRetained.retained_on w (program A) c l t K' flags' arrays' /\
    forall r x, nth_error its r = Some x -> let b := FrozenCold.target (resolve j) x in
      ColdPublication.warm K' flags' t (payload_base g) (8*Z.of_nat r) b /\
      forall origin, traced w K' t origin (lc_mem l) (global_id b).
Proof.
  intros (Test & _ & _ & Contents) Value Env Honest Ready
    (Keep & _ & Word & Lock & Pub & X & Y & K' & flags' & arr & Grow & After & Held & _).
  destruct (sound _ _ _ _ _ _ Test Value Env Honest) as (_ & Bind & Import & _).
  destruct Bind as (_ & flag & _ & Other & _ & _ & Lookup). rewrite Import in Other. injection Other as <-.
  unfold imported_data in Import. destruct (existsb _ _) eqn:L; [|discriminate].
  split.
  - unfold ImageOrigin.lender in Keep. rewrite (ImagePoint.fixed_not_adapter _ _ _ Ready) in Keep.
    exists (payload_base g),(object_cap (global_id (payload_base g)) true),K',flags',arr.
    split; [exact Lookup|]. split; [exact Keep|]. split; [now right|]. split; [exact Lock|].
    split; [exact X|]. split; [exact Y|]. split; [exact Grow|]. split; [exact After|].
    destruct Pub as (_ & _ & AX & DX). pose proof (linked_data _ _ Honest _ _ _ Import) as Link.
    rewrite L in Link. destruct Link as [Range _].
    exact (proj2 (ImageGetterRow.data_home files V i D _ _ _ _ _ _ _ _ _ After Import ltac:(lia) ltac:(lia))).
  - exists K',flags',arr. split; [exact Grow|]. split; [exact After|]. intros r x At b.
    specialize (Contents r x At). split.
    + exact (ColdPublication.warm_slot _ _ _ _ _ _ _ _
        (SelectRetained.retained_heap _ _ _ _ _ _ _ _ After) Held Contents).
    + destruct Contents as ((obj & F & Pos) & _ & Cap & _ & leaf & Found & _ & Live).
      intro origin. eapply through_shadow; [eapply registered; [exact Import|exact Pub]|exact Held|
        exact F|exact Pos|right; exact Cap|exact Found|exact Live].
Qed.
End Image.

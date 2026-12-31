(** A call through a function pointer can reach any function that the
    image registers. We check each registration against the file that
    defines the function. An accepted pointer then names a local body,
    a body in another file, or a function outside the image. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Gimso SelectRuntime
  SelectTerms SelectDriver SelectImport SelectIndirectLink SelectCrossEdge FunctionImage ImageViews.
From Backend Require ImageEnvironment ImageRows ImageRegistry Ownership NextChoice DirectManifest
  Joint Hit SelectDynamicForm SelectFamilies SelectImportLane SelectReservation ImageFold BufferEntry.
Import ListNotations.
Local Open Scope Z_scope.
Module I := ImageEnvironment.
Section Inventory.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable marks : id -> bool.
Variable T : I.table.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable i : id.
Let ge := env (files i).
Definition absent n := match find_fn ge n with None => true | _ => false end.
Definition assigned r := let n := ImageEnvironment.key r in
  match ImageEnvironment.provider r,owner n with
  | None,None => absent n
  | Some k,Some j => Nat.eqb (Ownership.number count j) k &&
    match find_fn (env (files j)) n with
    | Some (Semantics.Defined _) => if Fin.eq_dec i j then true else absent n
    | _ => false end
  | _,_ => false end.
Lemma dropped r k : I.provider r = Some k -> owner (I.key r) = None -> assigned r = false.
Proof. unfold assigned. intros -> ->. reflexivity. Qed.
Definition outside n b := exists r, I.named (I.functions T) n = Some r /\ I.key r = n /\
  I.value r = I.Function b /\ I.provider r = None.
Definition named_coverage names b cap :=
  exists n, cap = Fn n /\ In n names /\ I.lower T n = Some b /\
    function_pointer ge n = Some (mkPtr b (Fn n)) /\
    ((owner n = Some i /\ exists f, find_fn ge n = Some (Semantics.Defined f)) \/
     (exists j f, i <> j /\ owner n = Some j /\ find_fn ge n = None /\
       L ge n = Some (env (files j),f)) \/
     (outside n b /\ owner n = None /\ find_fn ge n = None /\ L ge n = None)).
Definition coverage names := forall b cap, function_check_res ge (mkPtr b cap) = Some ok ->
  named_coverage names b cap \/ (cap = OpaqueFn b /\ In b (I.opaque_rows T)).
Theorem ownership_split : I.coherent T = true -> ge = I.image_env T (Ownership.number count i) (program (files i)) ->
  forallb assigned (I.functions T) = true -> coverage (map I.key (I.functions T)).
Proof.
  intros Good Env Rows b cap Accepted. rewrite Env in Accepted.
  apply (ImageRegistry.accepts _ _ _ _ _ Good) in Accepted as [(n & -> & Low)|Opaque]; [left|now right].
  pose proof Low as At. unfold I.lower in At.
  destruct (I.named (I.functions T) n) as [r|] eqn:Row; [|discriminate].
  destruct (ImageRows.named_spec _ _ _ Row) as (_ & Member & Key).
  exists n. split; [reflexivity|]. split; [apply in_map_iff; now exists r|]. split; [exact Low|].
  split; [rewrite Env,(ImageRegistry.bridge _ _ _ _ Good),Low; reflexivity|].
  apply forallb_forall with (x:=r) in Rows; [|exact Member]. unfold assigned,absent in Rows. rewrite Key in Rows.
  destruct (I.provider r) as [k|] eqn:Provider, (owner n) as [j|] eqn:Owner; try discriminate.
  - apply andb_true_iff in Rows as [_ Rows].
    destruct (find_fn (env (files j)) n) as [[f|]|] eqn:Found; try discriminate.
    destruct (Fin.eq_dec i j) as [<-|Ne].
    + left. split; [reflexivity|]. now exists f.
    + destruct (find_fn ge n) eqn:Missing; [discriminate|]. right; left. exists j,f.
      split; [exact Ne|]. split; [reflexivity|]. split; [reflexivity|].
      unfold L,NextChoice.links. now rewrite Missing,Owner,Found.
  - destruct (find_fn ge n) eqn:Missing; [discriminate|]. right; right. split.
    + exists r. split; [exact Row|]. split; [exact Key|]. split; [|exact Provider].
      apply filter_In in Member as [_ Kind]. cbn [option_map] in At. unfold I.pointer in At.
      destruct (I.value r) eqn:Value; [discriminate|]. injection At as Eq. now rewrite <- Eq.
    + split; [reflexivity|]. split; [reflexivity|]. unfold L,NextChoice.links. now rewrite Missing,Owner.
Qed.
Corollary ownership_empty : I.coherent T = true -> ge = I.image_env T (Ownership.number count i) (program (files i)) ->
  forallb assigned (I.functions T) = true -> I.opaque_rows T = [] ->
  forall b cap, function_check_res ge (mkPtr b cap) = Some ok -> named_coverage (map I.key (I.functions T)) b cap.
Proof.
  intros Good Env Rows Empty b cap Check. destruct (ownership_split Good Env Rows b cap Check) as [Named|[_ Here]];
    [exact Named|rewrite Empty in Here; contradiction].
Qed.
End Inventory.

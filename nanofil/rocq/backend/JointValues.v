(** A variadic entry needs live data for every import that its file
    copies without calling. The file check rules out function addresses
    in that role. The inventory then identifies a data object, and the
    caller's account says that the object is still live. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Amd64Flow Amd64File Gimso SelectTerms SelectRuntime SelectCrossEdge ImageViews.
From Backend Require Joint DirectInventory DirectEntry DirectManifest Ownership NextChoice ImageExtended ImageGlobals LibraryOffer.
Import ListNotations.

From Backend Require JointFamilies.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.

(** The check covers copies in other functions too, since the entry
    condition describes the whole file that contains the adapter. *)
Theorem imported_value first i D c : let md := program (files i) in
  Joint.checked_with raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) = true ->
  DirectEntry.check V first i md = true ->
  In (IFunc (call_function c)) md -> variadic_func (call_function c) = true ->
  ImageExtended.globals files V (call_memory c) ->
  forall n, value_only_import md n -> exists g flag obj,
    imported_data (active_world V i D) n = Some (g,flag) /\
    object_region (global_id (payload_base g)) (m_regions (call_memory c)) = Some obj /\
    r_kind obj = GlobalData /\ r_life obj = Live.
Proof.
  intros md Checked Inventory Member Var Globals n Value.
  pose proof (proj1 (forallb_forall _ _) Checked i (Ownership.full _ i)) as File.
  unfold Joint.file_check_with in File. apply andb_true_iff in File as [File _].
  apply andb_true_iff in File as [_ Guard]. unfold Joint.packet_values in Guard.
  apply orb_true_iff in Guard as [NoneHere|All].
  { apply negb_true_iff in NoneHere. exfalso. rewrite <- not_true_iff_false in NoneHere.
    apply NoneHere,existsb_exists. exists (IFunc (call_function c)). now split. }
  apply andb_true_iff in Inventory as [Test _].
  pose proof Value as (CopyOp & Target & Direct & Alias & Data & Free & Calls).
  pose proof (DirectInventory.copied _ _ first Test n CopyOp) as Row.
  destruct CopyOp as (f & b & d & Fn & Block & Copy).
  pose proof (proj1 (forallb_forall _ _) All _ Fn) as Blocks.
  cbn beta iota in Blocks. pose proof (proj1 (forallb_forall _ _) Blocks _ Block) as Ops.
  pose proof (proj1 (forallb_forall _ _) Ops _ Copy) as Guard.
  cbn [Joint.packet_value] in Guard. fold files md in Guard.
  rewrite Target,Direct,Alias,Data,Free,Calls in Guard. apply negb_true_iff in Guard.
  cbn [DirectInventory.op_ok] in Row. rewrite Direct,Alias,Data,Guard in Row.
  destruct (imported_data (at_file V i) n) as [[g flag]|] eqn:Cache; [|discriminate].
  destruct (Globals i n g flag Value Guard Cache) as (obj & LiveData).
  exists g,flag,obj. exact (conj Cache LiveData).
Qed.
End Image.

(** A direct call can bypass its [[thunk]] only if the linker supplies
    a compiled definition. We find the original call in the IR block
    and use the provider check on that instruction. The library table
    can then stay empty. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Plan SelectCrossEdge SelectDriver SelectFamilies SelectInvoke ImageRedirect.
From Backend Require SelectDirect SelectWindows SelectScope SelectOutsideForm SelectStubGetter
  ImageViews SelectRuntime LibraryChoice DirectCheck DirectManifest DirectSelect ImageLocalBindings Ownership.
Import ListNotations.

Lemma suffix xs n : incl (SelectDirect.seek n xs) xs.
Proof.
  revert n. induction xs as [|op xs IH]; intros n; [apply incl_refl|].
  destruct op,n; first [apply incl_refl | apply incl_tl; apply IH].
Qed.

Lemma source md x n sig d args : In x (items md) -> fam_outside md x = true ->
  request x = Some (n,sig,d,args) -> find_direct n md = None /\ find_alias n md = None /\
  exists f b, In (IFunc f) md /\ In b (fn_blocks f) /\ In (Call d (Global n) args) (b_insts b).
Proof.
  intros X Call Req. unfold request in Req. unfold fam_outside,thunk_family,thunk_for,thunk_with in Call.
  destruct (action x) as [| |ord eb off op| |]; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx dest] [|name tag]] actual]|]; try discriminate.
  destruct tag as [k|]; [|discriminate]. injection Req as <- <- <- <-.
  destruct (nth_error _ _) as [b|] eqn:At; [|discriminate].
  apply andb_true_iff in Call as [_ Call]. rewrite !andb_true_iff in Call.
  destruct Call as [[[_ Src] _] Check].
  destruct (Abi.call_signature _ _); [|discriminate].
  destruct (Amd64Compiled.force_pieces _) as [os|]; [|discriminate].
  apply andb_true_iff in Check as [Check _]. apply andb_true_iff in Check as [_ Span].
  destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Span) as [Ext _].
  destruct (SelectStubGetter.external_spec _ _ _ _ Ext) as (_ & _ & Direct & Alias & _).
  split; [exact Direct|]. split; [exact Alias|]. exists (fn x),b.
  split; [exact (nth_error_In _ _ (proj1 (SelectWindows.item_facts _ _ X)))|].
  split; [now apply nth_error_In in At|]. destruct (source_spec _ _ _ _ Src) as (rest & Eq & _).
  unfold SelectDirect.call_suffix in Eq. apply (suffix _ (SelectAccessSource.preceding (firstn off (Regs.eb_insts eb)))).
  rewrite Eq. now left.
Qed.

Section Empty.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Let files := DirectManifest.image raw V providers.
Hypothesis Ok : DirectManifest.check raw units V providers = true.

Lemma providers_ok : DirectManifest.providers_ok raw units V providers = true.
Proof.
  apply forallb_forall. intros i _. apply forallb_forall. intros it I.
  destruct it as [f| | |]; try reflexivity.
  apply forallb_forall. intros b B. apply forallb_forall. intros op Op.
  unfold DirectManifest.provided. destruct op; try reflexivity.
  repeat match goal with |- match ?v with _ => _ end = _ => destruct v; try reflexivity end.
  exact (DirectManifest.inspected raw units V providers Ok i _ f b _ _ I B Op).
Qed.

Variable i : id.
Let md := program (files i).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Definition empty (_ : id) (_ : name) : option LibraryMixed.spec := None.

Lemma route x : In x (items md) -> fam_outside md x = true -> DirectCheck.route files units V i x = true ->
  LibraryChoice.check raw locate units relocate V providers empty i x = true.
Proof.
  intros X Call Test. unfold LibraryChoice.check.
  destruct (DirectCheck.sound files units V i (SelectRuntime.registered_frame (ImageViews.at_file V i)) x Test)
    as (j & n & sig & d & args & dst & q & Req & Fast & _).
  destruct (source md x n sig d args X Call Req) as (Direct & Alias & f & b & F & B & C).
  pose proof (DirectManifest.inspected raw units V providers Ok i n f b d args F B C) as Row.
  rewrite Req. destruct (DirectManifest.owner providers n) eqn:Own; [rewrite Row; exact Test|].
  unfold DirectManifest.row in Row. change (SelectRuntime.fast_object (ImageViews.shared_world V) n = Some (sig,dst)) in Fast.
  change (find_direct n (program (raw i)) = None) in Direct.
  change (find_alias n (program (raw i)) = None) in Alias.
  now rewrite Fast,Direct,Alias,Own in Row.
Qed.

(** The nested check excludes functions with local objects. Its first
    test proves that every function in this file meets that restriction. *)
Lemma routes s : forallb (SelectScope.includes s) md = true -> DirectCheck.routes files units V i s = true ->
  SelectScope.all_on (fun prog x => negb (fam_outside prog x) ||
    LibraryChoice.check raw locate units relocate V providers empty i x) md (fun _ => true) = true.
Proof.
  intros All Test. rewrite SelectScope.all_functions. unfold all_in_family. apply forallb_forall.
  intros part Part. pose proof Part as P. apply numbered_in in P as (k & it & At & [Eq|[]]). subst part.
  pose proof (proj1 (forallb_forall _ _) All _ (nth_error_In _ _ At)) as Active.
  destruct it as [f| | |]; try reflexivity.
  destruct (SelectScope.selected_piece _ _ _ _ _ Test At Active) as (xs & E & Pass).
  fold md in E. cbn [Nat.add] in Part |- *. rewrite E in Part |- *. apply forallb_forall.
  intros x X. pose proof (proj1 (forallb_forall _ _) Pass x X) as R. cbn beta in R. fold md in R.
  destruct (fam_outside md x) eqn:Call; [|reflexivity]. apply route; [|exact Call|exact R].
  apply in_flat_map. exists (Some xs). now split.
Qed.

(** The direct check excludes all local objects. Its scope therefore
    includes every function the registered check visits in this file. *)
Lemma widen test : forallb (SelectScope.includes no_local_objects) md = true ->
  SelectScope.all_on test md no_local_objects = true -> SelectScope.all_on test md DirectSelect.nested = true.
Proof.
  intros All Pass. unfold SelectScope.all_on in *. apply forallb_forall. intros bit Hit.
  apply numbered_in in Hit as (k & it & At & Hit).
  apply (proj1 (forallb_forall _ _) Pass). apply numbered_in. exists k,it. split; [exact At|].
  rewrite (proj1 (forallb_forall _ _) All _ (nth_error_In _ _ At)).
  destruct (SelectScope.includes _ _) in Hit; [exact Hit|contradiction].
Qed.

Lemma checks os : DirectCheck.check files units V i (fun _ => true) os || DirectCheck.mixed files units V i os = true ->
  LibraryChoice.checks raw locate units relocate V providers empty i (fun _ => true) os = true.
Proof.
  unfold LibraryChoice.checks. intros Test. apply orb_true_iff in Test as [Flat|Mixed].
  - apply andb_true_iff in Flat as [Cases Test]. apply andb_true_iff. split; [apply orb_true_iff; now left|].
    apply routes with (s:=fun _ => true); [|exact Test].
    apply forallb_forall. intros it _. now destruct it.
  - apply andb_true_iff in Mixed as [Cases Test].
    rewrite !andb_true_iff in Cases. destruct Cases as [[[[All Closed] Bind] Fam] Sel].
    apply andb_true_iff. split; [apply orb_true_iff; right|exact (routes _ All Test)].
    assert (Full : forallb (SelectScope.includes DirectSelect.nested) md = true).
    { apply forallb_forall. intros it Hit. pose proof (proj1 (forallb_forall _ _) All _ Hit) as Active.
      destruct it as [f| | |]; try reflexivity. apply orb_true_iff. now left. }
    rewrite !andb_true_iff. repeat split; [exact Full| | |exact (widen _ All Fam)|exact (widen _ All Sel)].
    + apply forallb_forall. intros it Member. destruct it as [f| | |]; try reflexivity.
      pose proof (proj1 (forallb_forall _ _) Closed _ Member) as Calls.
      assert (Here : no_local_objects f = true) by exact (proj1 (forallb_forall _ _) All _ Member).
      cbn [SelectScope.includes] in Calls. rewrite Here in Calls. cbn [negb orb] in Calls.
      apply orb_true_iff. right. apply forallb_forall. intros b B.
      apply forallb_forall. intros op Op.
      pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Calls _ B) _ Op) as Stay.
      destruct op; try reflexivity; [|exact Full]. destruct callee; try reflexivity.
      cbn [SelectScope.stays] in Stay |- *. destruct (find_fn _ _) as [[g|]|]; try reflexivity.
      apply orb_true_iff. now left.
    + apply forallb_forall. intros x Hit. pose proof (proj1 (forallb_forall _ _) Bind _ Hit) as Pass.
      pose proof (proj1 (SelectWindows.item_facts _ _ Hit)) as At.
      assert (Here : no_local_objects (fn x) = true) by exact (proj1 (forallb_forall _ _) All _ (nth_error_In _ _ At)).
      cbn beta in Pass. rewrite Here in Pass. apply orb_true_iff. now right.
Qed.
End Empty.

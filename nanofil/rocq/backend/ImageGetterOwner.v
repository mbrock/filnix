(** A caller may fetch a global through another file's [[getter]].
    Before running that code we must show that both files agree on
    the cache address, the payload address and the read-only bit.
    The provider's two symbols fix the addresses. Its data declaration
    fixes the read-only bit. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax.
From Backend Require Import Layout Amd64Flow SelectRuntime SelectCrossEdge FunctionImage
  ImageViews ImageEnvironment ImageRows ImageShift ImageInventory.
From Backend Require EmitData.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A provider may call its own getter, as progname does for program_name.
    It cannot list that name as an import. Otherwise the proof would
    treat the file that initializes the cache as another caller waiting
    for the object. Each import has a visible row, and only one visible
    row can have the name of this definition. *)
Lemma not_imported U k n r : named (rows U k) n = Some r -> reads k r = false ->
  existsb (name_eqb n) (imports U k) = false.
Proof.
  intros Named Local. destruct (existsb _ _) eqn:Listed; [|reflexivity].
  apply existsb_exists in Listed as (a & Here & Eq). apply in_map_iff in Here as (p & <- & Here).
  apply filter_In in Here as [Mem Test]. apply andb_true_iff in Test as [Read _].
  assert (Hit : In p (filter (fun x => name_eqb n (key x)) (rows U k))).
  { apply filter_In. split; [|exact Eq]. apply filter_In. split; [exact Mem|].
    unfold visible. now rewrite Read,orb_true_r. }
  unfold named in Named. destruct (filter _ _) as [|x [|y ys]]; try discriminate.
  destruct Hit as [->|[]]. injection Named as E. subst p. congruence.
Qed.

(** The provider can read its own object. The file check [candidate]
    already rejects a row that lists the owner as an importer, so we
    need no separate assumption about such reads.

    A third file may define a private object with the same name.
    The provider sees that cache under a reserved name. The check
    rejects duplicate cache names in the provider's view, so the
    private object cannot replace the exported one. *)
Theorem provider_cache {count} (files : Fin.t count -> file) (V : @views count) i j D n T L H k seed :
  let U := ImageEnvironment.relocate L T in
  candidate T H k (program (files j)) <> None -> admissible L T ->
  symbol_address (rt (files j)) = symbol U k -> at_file V j = view_of U k seed ->
  provider_row files (active_world V i D) (at_file V j) i j n.
Proof.
  intros U Candidate Valid Symbols View g flag
    (_ & ro & (lk & a & items & fs & Member & Flags & RO) & Import & GP & Obj & _) Row.
  rewrite Row in Import. injection Import as E. subst flag ro. rewrite Symbols in GP,Obj.
  pose proof (moved L T Valid H k _ Candidate) as Checked. fold U in Checked.
  unfold candidate in Checked. destruct (_ && _)%bool eqn:Ok in Checked; [|contradiction].
  rewrite !andb_true_iff in Ok. destruct Ok as [[[[[[Labels _] _] Caches] Fits] Items] _].
  rewrite forallb_forall in Fits,Items. specialize (Items _ Member). cbn [item_ok] in Items. rewrite Flags in Items.
  destruct (named (rows U k) n) as [r|] eqn:Named; [|discriminate].
  destruct (named_spec _ _ _ Named) as (_ & Here & Key). rewrite !andb_true_iff in Items.
  destruct Items as [[[Own _] Kind] _]. destruct (value r) as [h bit|] eqn:Value; [|discriminate].
  apply Bool.eqb_prop in Kind. subst bit. specialize (Fits r Here). unfold fits in Fits.
  rewrite Own,Value in Fits. apply andb_true_iff in Fits as [NoRead Addr].
  cbn in NoRead. apply negb_true_iff in NoRead. rewrite NoRead,Key in Addr. cbn [orb] in Addr.
  apply andb_true_iff in Addr as [Payload Cache]. apply at_spec in Payload; [|exact Labels].
  apply at_spec in Cache; [|exact Labels]. rewrite GP in Cache. rewrite Obj in Payload.
  injection Cache as Same. injection Payload as Base.
  unfold pointer in Base. rewrite Value in Base.
  assert (g = h) by (destruct g,h; cbn in Same,Base; f_equal; lia). subst h.
  rewrite View. split; [|exact (not_imported _ _ _ _ Named NoRead)].
  apply cache_hit; [exact Caches|]. unfold caches. apply in_flat_map. exists r.
  apply filter_In in Here as [Mem Visible]. split; [exact Mem|]. unfold data,cache_name.
  rewrite Value,Visible,Key. now left.
Qed.

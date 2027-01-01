(** A local child runs under the packet that entered its parent.
    A function in the listing cannot receive that packet unless a
    caller in the linked image supplied enough arguments through a
    registered function pointer. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import SelectTerms SelectRuntime SelectCrossEdge ImageViews
  Amd64File Gimso Regs Amd64Compiled SelectDriver SelectFamilies.
From Backend Require DirectManifest NextChoice BufferedOrigin RemoteHistory JointInvariant
  Joint JointItems LibraryOffer BufferedTarget.
Import ListNotations.

Section Image.
Context {extra : list Values.ptr} {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable ys : list Values.word.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let how := BufferedOrigin.packet ys (call_arguments c).
Hypothesis Entry : JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how.

(** The caller must lack a local definition. A short packet traps
    before the callee can enter its body or call a child. *)
Theorem registered : let f := call_function c in let n := fn_name f in
  owner n <> None /\ function_lower (shared_world V) n <> None /\
  exists j g b d t args, find_fn (env (files j)) n = None /\
    In (IFunc g) (program (files j)) /\ In b (fn_blocks g) /\
    In (RawCall d (Tmp t) args) (b_insts b) /\ (List.length (fn_params f) <= List.length args)%nat.
Proof.
  destruct Entry as ((log & rest & pc & _ & _ & Why) & _).
  destruct (proj1 (RemoteHistory.history (extra:=extra) raw locate units relocate V providers start first log rest i i D c how Why) eq_refl)
    as [Bad|(j & p & u & q & old & parent & prev & receive & tail & zs & xs & _ & _ & Miss & _)]; [discriminate|].
  destruct Miss as (call & site & cfg & F & sent & words & fr & Ask & Conv & -> & _).
  destruct Ask as (_ & _ & _ & _ & _ & values & f & symbol & sig & thread & _ & _ & _ &
    (g & b & t & G & B & Inst) & _ & Lower & _ & _ & _ & _ & _ & _ & Link & _ & Name & _ & _ & _ & -> & _).
  cbn [BufferedOrigin.with_arguments call_function] in Conv |- *. rewrite Name.
  unfold NextChoice.links in Link. fold owner files in Link.
  destruct (find_fn _ _) eqn:Local in Link; [discriminate|].
  destruct (owner _) eqn:Own in Link; [|discriminate].
  split; [congruence|]. split; [intro Absent; discriminate (eq_trans (eq_sym Lower) Absent)|].
  exists j,g,b,(site_result site),t,(site_args site).
  refine (conj Local (conj G (conj B (conj Inst _)))).
  unfold indirect_call_conv in Conv. cbv zeta in Conv. rewrite length_map in Conv.
  destruct (Nat.ltb _ _) eqn:Short in Conv; [discriminate|now apply Nat.ltb_ge].
Qed.

Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variables dyn local : JointInvariant.test count.
Let md := program (files i).
Let choose := Joint.choose_route raw units V providers locate relocate library marks i.

(** The file check covers the child's instructions too. The runtime
    grants belong to the original packet call, even though the child
    supplies the arguments for this particular import. *)
Theorem outside os x :
  Joint.checked_with raw units V providers locate relocate library provide marks dyn local = true ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first ->
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  Joint.outside md x = true ->
  BufferedTarget.named (extra:=extra) raw locate units relocate V providers library marks i D c how os x.
Proof.
  intros Pass Supply Built X Out.
  destruct Entry as (Called & _ & [Source _] & _ & _ & _ & Frame & _).
  pose proof (proj2 (proj2 (Supply i D c how Called Frame Source)) x X) as Grant.
  pose proof (proj2 (JointItems.rows raw units V providers locate relocate library provide marks dyn local Pass i os Built)) as Rows.
  pose proof (SelectDriver.checked _ _ x Rows X) as Test.
  unfold Joint.selected_by in Test. apply andb_true_iff in Test as [_ Test]. fold choose owner files md in Test.
  apply (BufferedTarget.split_named (extra:=extra) raw locate units relocate V providers library marks i D c how os x _ X Grant).
  - assert (Away : choose x <> Joint.internal).
    { unfold choose,Joint.choose_route. cbv zeta. fold owner files md. rewrite Out.
      destruct (LibraryChoice.enabled raw locate relocate V providers library i && fam_free md x); [discriminate|].
      destruct (ImageRedirect.request x) as [[[[n sig] d] args]|]; [|discriminate].
      destruct (PacketChoice.route _ _ _ _ _ _ _ _ _); [destruct (owner n)|];
        match goal with |- (if ?b then _ else _) <> _ => destruct b; discriminate end. }
    fold choose owner files md. split; [exact Away|]. destruct (choose x); try contradiction; try discriminate;
      split; try discriminate; destruct (resumes os md x); congruence.
  - intros _ _ Free. unfold Joint.outside,fam_free,thunk_family,thunk_for,thunk_with in Out,Free.
    destruct (action x); try discriminate.
    destruct (SelectInvoke.decode_named _) as [[[[idx d] [|n tag]] args]|] in Out,Free; try discriminate.
    destruct (nth_error _ _) in Out,Free; [|discriminate].
    apply andb_true_iff in Out as [_ Out]. apply andb_true_iff in Free as [_ Free].
    repeat apply andb_true_iff in Out as [Out _].
    repeat apply andb_true_iff in Free as [Free _].
    unfold is_free_name in Out. rewrite negb_true_iff,orb_false_iff in Out.
    destruct d as [[[]|]| |],args as [|[k v] [|]]; try discriminate.
    all: destruct k; try discriminate.
    rewrite (proj1 Out) in Free. discriminate.
  - exact (fun H => H).
Qed.
End Image.

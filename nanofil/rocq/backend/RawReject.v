(** The joint checker rejects the dispatch that implements a raw call.
    This rules out a signature miss and leaves every reached function
    with the ordinary binding, including functions that use an adapter. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Semantics ExternalMachine.
From Backend Require Import Plan Layout Regs Amd64Survives SelectDriver SelectCrossEdge Amd64StaticUsesLines FunctionImage ImageViews ImageExtended.
From Backend Require SelectScope Joint DirectManifest NextChoice LibraryOffer Ownership BufferedOrigin NativeEntry GenericMiss.
From Backend Require Import RawPlan.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable protected_leaf : id -> bool.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let select := Joint.selected raw units V providers locate relocate library provide protected_leaf.
Hypothesis Pass : Joint.JointChecked raw units V providers locate relocate library provide protected_leaf = true.
Lemma reject i os md k f pl rc ord eb off idx p sig rt ws ch size cells need out :
  select i os md (Item k f pl rc (Instruction ord eb off (EPlain idx (dispatch p sig rt ws ch size cells need out)))) <> true.
Proof.
  unfold select, Joint.selected. intro H. apply andb_true_iff in H as [_ H].
  unfold Joint.choose_route in H. destruct (LibraryChoice.enabled _ _ _ _ _ _ _),rt,ord; discriminate H.
Qed.
Lemma excluded i f b r n args : In (IFunc f) (program (files i)) -> In b (fn_blocks f) ->
  In (RawCall r (Tmp n) args) (b_insts b) -> False.
Proof.
  intros Member Block Raw. pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as T.
  unfold Joint.file_check in T. apply andb_true_iff in T as [_ T].
  destruct (Amd64Compiled.force_pieces _) as [os|]; [|discriminate]. apply andb_true_iff in T as [_ T].
  apply In_nth_error in Member as [k At]. rewrite <- SelectScope.all_functions in T.
  destruct (SelectScope.selected_piece _ _ _ _ _ T At eq_refl) as [xs [Part All]].
  cbn [items_of] in Part. destruct (setjmp_func _); [discriminate|].
  destruct (Abi.lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|]; [|discriminate]. injection Part as <-.
  destruct (RawPlan.lowered _ _ _ _ _ _ _ Lower Block Raw)
    as (pb & p & sig & rt & ch & size & cells & need & out & _ & Pb & Pi).
  set (ws := Abi.fast_args args) in *.
  set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty).
  destruct (kept_block_instruction reads pb (dispatch p sig rt ws ch size cells need out) eq_refl Pi) as (idx & _ & Op).
  pose proof (selected_block_in pl pb Pb) as Eb.
  apply In_nth_error in Eb as [ord Eb]. apply In_nth_error in Op as [off Op].
  apply (reject i os (program (files i)) k f pl rc ord (build_eblock reads pb) off idx p sig rt ws ch size cells need out).
  apply (proj1 (forallb_forall _ _) All). right. apply in_or_app. right. apply numbered_in.
  exists ord,(build_eblock reads pb). split; [exact Eb|]. apply in_or_app. right. apply in_or_app. left.
  apply numbered_in. eexists off,_. split; [exact Op|now left].
Qed.
Lemma no_miss i p u j q D origin how d c bound receive :
  ~ GenericMiss.miss_roots files locate relocate V L extra i p u j q D origin how d c bound receive.
Proof.
  intros (a & site & cfg & F & ys & words & fr & Pk & _).
  destruct Pk as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ &
    (g & b & tmp & Member & Block & Raw) & _).
  exact (excluded i g b _ tmp _ Member Block Raw).
Qed.
Lemma history start first log stack i caller D c how :
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log stack i caller D c how ->
  how = BufferedOrigin.ordinary /\ Forall (fun fh => snd fh = BufferedOrigin.ordinary) stack.
Proof.
  induction 1; cbn zeta in *.
  1: split; [reflexivity|constructor].
  all: destruct IHexplains_extended_roots as [Now Saved].
  all: try solve [split; [reflexivity|constructor; [exact Now|exact Saved]]].
  all: try solve [split; [exact Now|constructor; [exact Now|exact Saved]]].
  - apply Forall_cons_iff in Saved as [Top Rest]. split; [exact Top|exact Rest].
  - exfalso. eapply no_miss. exact H0.
Qed.
Theorem ordinary start first i D c how :
  NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first i D c how -> how = BufferedOrigin.ordinary.
Proof. intros (log & rest & p & _ & _ & Why). exact (proj1 (history _ _ _ _ _ _ _ _ _ Why)). Qed.
End Image.
End PrivateRoots.

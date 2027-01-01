(** A signature miss can give a fixed function a packet binding.
    The image check rules out variadic targets for such calls. We
    follow the binding through each push and return, including the
    frames that wait beneath the current call. *)
From Backend Require Sites Hit Indirect BufferEntry PacketRoot ImageEnvironment SelectDynamicForm.
From Backend Require Import Asm SelectTerms SelectRuntime SelectImport.
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Semantics ExternalMachine.
From Backend Require Import Plan Layout Regs Amd64Survives SelectDriver SelectCrossEdge Amd64StaticUsesLines FunctionImage ImageViews ImageExtended.
From Backend Require SelectScope Joint DirectManifest NextChoice LibraryOffer Ownership BufferedOrigin NativeEntry GenericMiss.
From Backend Require Import RawPlan.
Import ListNotations.
Section Image.
Context {extra : list Values.ptr}.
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
Variable ptr local : id -> list (list (list line)) -> plan_item -> bool.
Variable abort : Indirect.decoder.
Let dyn := fun i os x => local i os x || ptr i os x.
From Backend Require PointerPlan.
Hypothesis Local : PointerPlan.named_only local.
Hypothesis Pass : Joint.checked_with raw units V providers locate relocate library provide protected_leaf dyn local = true.
Hypothesis Need : Indirect.requires_roots raw locate V providers extra protected_leaf abort ptr.
Lemma fixed i n base ge f : (exists os x, ptr i os x = true) ->
  function_lower (at_file V i) n = Some base -> L (env (files i)) n = Some (ge,f) -> variadic_func f = false.
Proof.
  intros (os & x & Test) Lower Link.
  destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x Test)))) as (T & _ & _ & Low & _ & Full).
  pose proof (proj1 (Full _ _ _ Test)) as H.
  assert (Member : In n (map ImageEnvironment.key (ImageEnvironment.functions T))).
  { unfold ImageEnvironment.lower,ImageEnvironment.named in Low.
    change (function_lower (shared_world V) n = Some base) in Lower. rewrite Low in Lower.
    destruct (filter _ _) as [|r [|r' rs]] eqn:F;try discriminate.
    assert (In r (filter (fun r => name_eqb n (ImageEnvironment.key r)) (ImageEnvironment.functions T))) by (rewrite F;now left).
    apply filter_In in H0 as [M Eq]. apply term_eqb_eq in Eq. rewrite Eq. now apply in_map. }
  unfold L,NextChoice.links in Link. destruct (find_fn (env (files i)) n) eqn:Absent; [discriminate|].
  destruct (owner n) as [j|] eqn:Owner; [|discriminate].
  destruct (find_fn (env (files j)) n) as [[g|]|] eqn:Found; try discriminate. injection Link as _ ->.
  assert (Ne : i <> j) by (intros <-; congruence).
  unfold Sites.full,Sites.check,Sites.site_ok in H. do 2 apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [_ H]. destruct (SelectDriver.action x); try discriminate.
  match type of H with context [SelectDynamicForm.decode ?op] =>
    destruct (SelectDynamicForm.decode op) as [[[[[[[[[idx out] p] tag] args] size] cells] need] results]|] end; [|discriminate].
  destruct (Abi.call_signature _ _) as [actual|] eqn:Sig; [|discriminate].
  rewrite !andb_true_iff in H. destruct H as [[[[Eq _] _] Hits] Rows]. apply Z.eqb_eq in Eq. subst actual.
  apply forallb_forall with (x:=n) in Rows; [|exact Member]. unfold Sites.row in Rows. fold owner files in Rows.
  rewrite Owner,Found in Rows. destruct (Fin.eq_dec i j); [contradiction|].
  do 2 apply andb_true_iff in Rows as [_ Rows]. unfold Sites.destination in Rows.
  destruct (fast_object _ _) as [[t a]|] eqn:Obj; [|discriminate].
  destruct (_ && _)%bool eqn:TestTag.
  - apply andb_true_iff in TestTag as [_ Eq]. apply Z.eqb_eq in Eq. subst t.
    destruct (locate a) as [[k q]|] eqn:At; [|discriminate]. apply andb_true_iff in Rows as [Addr Remote].
    apply Z.eqb_eq in Addr. apply andb_true_iff in Remote as [Pc _]. apply NextChoice.located in Pc.
    rewrite <- Addr,At in Pc. injection Pc as ->.
    unfold Hit.check in Hits. rewrite Sig in Hits. apply forallb_forall with (x:=n) in Hits; [|exact Member].
    unfold Hit.row in Hits. fold owner files in Hits. rewrite Obj,Z.eqb_refl,At in Hits.
    destruct (Fin.eq_dec i j); [contradiction|]. rewrite Owner,Absent,Found in Hits.
    do 2 apply andb_true_iff in Hits as [Hits _]. apply andb_true_iff in Hits as [_ Hits].
    unfold Abi.public_object in Hits. destruct (Abi.adapter_return _); [|discriminate].
    destruct (variadic_func f); [discriminate|reflexivity].
  - do 4 apply andb_true_iff in Rows as [Rows _]. now apply negb_true_iff.
Qed.
Lemma no_miss i p u j q D origin how d c bound receive :
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D origin how d c bound receive -> BufferedOrigin.fixed_buffer c = true.
Proof.
  intros (a & site & cfg & F & ys & words & fr & Pk & _ & -> & _).
  destruct Pk as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ &
    (g & b & tmp & Member & Block & Raw) & _ & Low & _ & _ & _ & _ & _ & _ & Link & _ & _ & _ & Label & _ & -> & _).
  destruct (PointerPlan.checked raw units V providers locate relocate library provide protected_leaf ptr local Local Pass
    i g b _ tmp _ Member Block Raw) as (os & x & ord & eb & off & idx & p' & sig' & rt & ch & size & cells & need & out & Ok & _).
  pose proof (fixed i _ _ _ _ (ex_intro _ os (ex_intro _ x Ok)) Low Link) as Fixed.
  unfold BufferedOrigin.fixed_buffer,BufferEntry.buffer,PacketRoot.adapter. cbn [BufferedOrigin.with_arguments call_function call_label].
  now rewrite Fixed,Label,String.eqb_refl.
Qed.
Definition valid c how := BufferedOrigin.fixed_buffer c = false -> how = BufferedOrigin.ordinary.
Lemma history start first log stack i caller D c how :
  explains_extended_roots files locate units relocate V L (extra:=extra) start first log stack i caller D c how ->
  valid c how /\ Forall (fun fh => valid (parent (fst fh)) (snd fh)) stack.
Proof.
  induction 1; cbn zeta in *.
  1: split; [intro;reflexivity|constructor].
  all: destruct IHexplains_extended_roots as [Now Saved].
  all: try solve [split; [intro;reflexivity|constructor; [exact Now|exact Saved]]].
  all: try solve [split; [exact Now|constructor; [exact Now|exact Saved]]].
  - apply Forall_cons_iff in Saved as [Top Rest]. split; [exact Top|exact Rest].
  - split; [|constructor;assumption]. unfold valid. rewrite (no_miss _ _ _ _ _ _ _ _ _ _ _ _ H0). discriminate.
Qed.
Theorem ordinary start first i D c how :
  NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first i D c how -> valid c how.
Proof. intros (log & rest & p & _ & _ & Why). exact (proj1 (history _ _ _ _ _ _ _ _ _ Why)). Qed.

(** A packet can also belong to a variadic adapter. In that case the
    child keeps the words sent by the caller. The binding retains the
    converted prefix as well. We recover the actual miss even after
    the child has called another file and resumed. *)
Definition origin first j d child bound := bound = BufferedOrigin.ordinary \/
  exists i p u q D c how receive,
    GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive /\
    child_account files V L first extra j child bound.
Lemma origins start first log stack i caller D c how :
  explains_extended_roots files locate units relocate V L (extra:=extra) start first log stack i caller D c how ->
  origin first caller D c how /\ Forall (fun fh => let h := fst fh in
    origin first (FunctionImage.owner h) (saved h) (parent h) (snd fh)) stack.
Proof.
  induction 1; cbn zeta in *.
  1: split; [now left|constructor].
  all: destruct IHexplains_extended_roots as [Now Saved].
  all: try solve [split; [now left|constructor; [exact Now|exact Saved]]].
  all: try solve [split; [exact Now|constructor; [exact Now|exact Saved]]].
  - apply Forall_cons_iff in Saved as [Top Rest]. split; [exact Top|exact Rest].
  - split; [|constructor;assumption]. right. do 8 eexists. split; eassumption.
Qed.
End Image.

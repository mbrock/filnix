(** Fixed and variadic callers share a check on each instruction in
    the file. We recover the cases that the two proofs need from the
    same successful check. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax.
From Backend Require Import Plan Layout Regs Amd64Compiled SelectDriver SelectFamilies SelectCrossEdge ImageViews
  SelectLayout SelectInvoke.
From Backend Require DirectManifest NextChoice LibraryOffer Joint DirectFrame SelectScope ImageLocalBindings
  Ownership Dispatch ImageLibraryLines DirectGetter ScalarInventory.
Import ListNotations.

(** The numeric check accepts the marker word as a number. The extended
    check reserves it for long signatures. The compiler chooses the long
    form before it emits the call, even for a call between copy markers. *)
Lemma numeric_chunk xs op idx d n sig args : selected_chunk xs op ->
  decode_named (unmark op) = Some (idx,d,TEntry n (SigNumber sig),args) ->
  (sig =? Abi.never_signature)%Z = false.
Proof.
  intros Chunk Dec. apply named_spec in Dec. unfold named_op in Dec.
  destruct Chunk as [xs i pi (fi & sy & payload & reads & _ & L)|xs ys reads i p q e A B Flight].
  2: { unfold try_fuse_flight in Flight. repeat match type of Flight with
       | (match ?v with _ => _ end) = _ => destruct v end; try discriminate;
       injection Flight as <-; discriminate. }
  unfold Abi.lower_inst in L. repeat match type of L with
  | (match Abi.call_symbol_signature ?r ?a with _ => _ end) = _ => destruct (Abi.call_symbol_signature r a) eqn:Tag
  | (match Abi.direct_target ?s ?m ?t with _ => _ end) = _ => destruct (Abi.direct_target s m t) eqn:Target
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection L as <-; try discriminate Dec.
  match type of Dec with context [Abi.small_copy ?s ?m ?r ?a] =>
    destruct (Abi.small_copy s m r a) eqn:Copy end.
  1: (unfold Abi.small_copy in Copy; repeat match type of Copy with
    | (match ?v with _ => _ end) = _ => destruct v
    | (if ?v then _ else _) = _ => destruct v end; try discriminate;
    injection Copy as <-).
  all: injection Dec; intros; subst.
  all: unfold Abi.direct_target in Target; destruct (Maps.nm_find _ _) as [fe|];
    [destruct (_ && _); [destruct (Abi.fe_sig fe)|]|]; try discriminate; injection Target as _ ->.
  all: unfold Abi.call_symbol_signature in Tag; destruct (Abi.call_signature _ _); try discriminate.
  all: cbn iota in Tag; destruct (Z.eqb _ _) eqn:Test in Tag; [destruct (Abi.word_codes _ _); discriminate|].
  all: injection Tag as <-; exact Test.
Qed.

Lemma extended md x : In x (items md) -> Joint.outside md x = true ->
  thunk_with true true false false md x = true.
Proof.
  intros X. unfold Joint.outside,thunk_with. destruct (action x) as [| |ord eb k op| |] eqn:Act; try discriminate.
  destruct (decode_named _) as [[[[idx d] [|n [sig|]]] args]|] eqn:Dec; try discriminate.
  all: destruct (nth_error _ _) as [b|] eqn:At; try discriminate.
  2: rewrite !andb_false_r; discriminate.
  destruct (Abi.call_signature _ _); [|rewrite !andb_false_r; discriminate].
  destruct (force_pieces _); [|rewrite !andb_false_r; discriminate].
  assert (Selected : exists xs, selected_chunk xs op).
  { apply item_origin in X as (i & f & pl & rc & _ & _ & Lower & _ & Member).
    unfold function_items in Member. cbn zeta in Member. destruct Member as [<-|Member]; [discriminate|].
    apply in_app_iff in Member as [Private|Blocks].
    { destruct (has_private_entry _) in Private; [destruct Private as [<-|[]]; discriminate|contradiction]. }
    apply numbered_in in Blocks as (j & e & Here & Block). apply in_app_iff in Block as [Label|Block].
    { destruct (targeted _ _) in Label; [destruct Label as [<-|[]]; discriminate|contradiction]. }
    apply in_app_iff in Block as [Ins|[<-|[]]]; [|discriminate].
    apply numbered_in in Ins as (off & inst & Hit & [<-|[]]). cbn [action] in Act. injection Act as -> -> -> ->.
    cbn [fn] in At. destruct (block_groups _ _ _ _ (lower_aligned _ _ _ Lower) At) as (e & gs & E & _ & _ & _ & Body & _ & _ & Good).
    rewrite E in Here. injection Here as <-. apply nth_error_In in Hit. rewrite Body in Hit.
    apply in_flat_map in Hit as (g & G & Hit). apply Forall_forall with (x:=g) in Good; [|exact G].
    unfold interval in Good. clear -Good Hit. induction Good; [contradiction|].
    destruct Hit as [<-|Hit]; [eauto|auto]. }
  destruct Selected as [xs Pick]. rewrite (numeric_chunk _ _ _ _ _ _ _ Pick Dec). exact (fun H => H).
Qed.

Lemma extend_family md x : In x (items md) ->
  family_with true false md x || Joint.long_outside md x = true -> family_with true true md x = true.
Proof.
  intros X. unfold family_with. fold (Joint.outside md x).
  destruct (thunk_with true true false false md x) eqn:Pass.
  - rewrite orb_true_r. intros _. reflexivity.
  - assert (Old : Joint.outside md x = false).
    { destruct (Joint.outside md x) eqn:Check; [rewrite (extended _ _ X Check) in Pass; discriminate|reflexivity]. }
    unfold Joint.long_outside. rewrite Old,Pass.
    destruct (PacketChoice.packet_request x) as [[[[n [|]] d] args]|]; now rewrite orb_false_r.
Qed.
Section Items.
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
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let choose := Joint.choose_route raw units V providers locate relocate library protected_leaf.
Section Dynamic.
Variables dyn local : id -> list (list (list Asm.line)) -> plan_item -> bool.
Let selected := Joint.selected_by raw units V providers locate relocate library provide protected_leaf dyn.
Hypothesis Pass : Joint.checked_with raw units V providers locate relocate library provide protected_leaf dyn local = true.
Variable i : id.
Let md := program (files i).
Variable os : list (list (list Asm.line)).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.

(** The file check accepts either a flat file or one whose local calls
    stay in the file. Both branches check every instruction. *)
Lemma rows : (DirectFrame.flat md (fun _ => true) = true \/
  SelectScope.closed_calls md (fun _ => true) = true /\ ImageLocalBindings.checked_by (local i os) md (code (files i)) (fun _ => true) = true) /\
  all_in_family (selected i os) md = true.
Proof.
  pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as T.
  unfold Joint.file_check_with in T. apply andb_true_iff in T as [_ T]. fold files md in T.
  rewrite Built,ScalarInventory.file_check in T. now rewrite andb_true_iff, orb_true_iff, andb_true_iff in T.
Qed.

(** The ordinary selection rules need only the common part of the check. *)
Lemma family : SelectScope.all_on (family_with true true) md (fun _ => true) = true.
Proof.
  rewrite SelectScope.all_functions. pose proof (proj2 rows) as H.
  unfold all_in_family in *. rewrite forallb_forall in *. intros part Hit. specialize (H part Hit).
  destruct part; [|discriminate]. rewrite forallb_forall in *. intros x X. specialize (H x X).
  unfold selected,Joint.selected_by in H. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
  refine (extend_family md x _ H). unfold items. apply in_flat_map. exists (Some l). split; [exact Hit|exact X].
Qed.

(** Once an instruction emits code, the caller must know which rule
    handles it. A call that leaves the file needs a separate route. *)
Lemma active_by x : In x (items md) -> fam_silent x = false ->
  dyn i os x = true \/
  Dispatch.handles md x = true \/
  (fam_return x = true /\ ImageLibraryLines.ordinary (emitted x) = true) \/
  DirectGetter.accepts (provide i) os md x = true \/ (fam_call_for true md x = true /\
    forallb (ImageLocalBindings.local_line (code (files i))) (emitted x) = true) \/
  (choose i x <> Joint.internal /\ choose i x <> Joint.reject /\ resumes os md x = []).
Proof.
  intros X Active. pose proof (checked _ _ _ (proj2 rows) X) as H. unfold selected,Joint.selected_by in H.
  apply andb_true_iff in H as [_ H]. fold choose in H. destruct (choose i x).
  { rewrite ScalarInventory.checked,Active,orb_false_r,!orb_true_iff,!andb_true_iff in H. intuition. }
  all: try discriminate.
  all: do 5 right; split; [discriminate|]; split; [discriminate|]; now destruct (resumes os md x).
Qed.
End Dynamic.
Hypothesis Pass : Joint.JointChecked raw units V providers locate relocate library provide protected_leaf = true.
Variable i : id.
Let md := program (files i).
Variable os : list (list (list Asm.line)).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Lemma active x : In x (items md) -> fam_silent x = false ->
  Dispatch.handles md x = true \/
  (fam_return x = true /\ ImageLibraryLines.ordinary (emitted x) = true) \/
  DirectGetter.accepts (provide i) os md x = true \/ (fam_call_for true md x = true /\
    forallb (ImageLocalBindings.local_line (code (files i))) (emitted x) = true) \/
  (choose i x <> Joint.internal /\ choose i x <> Joint.reject /\ resumes os md x = []).
Proof.
  intros X Active. destruct (active_by Joint.disabled Joint.disabled Pass i os Built x X Active); [discriminate|assumption].
Qed.
End Items.

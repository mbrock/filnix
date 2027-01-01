(** The ordinary startup scan refuses a [[getter]] whose table needs
    relocations. The wider test admits such a table, but a caller
    that fills it during a run needs two more facts. No other object
    may share the table's bytes, and no file may hold a writable
    pointer to the table. This file checks both facts once, before
    the first instruction runs. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Amd64ProcedureLoop Amd64Checks Amd64Compiled Located Gimso SelectTerms
  SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectGetterRun.
From Backend Require HeapCheck ColdPublication EmitData ColdGetter ColdProvider ColdAlternative ColdExclusive ColdTable ColdOverlap DirectGetter
  DirectManifest DirectProvider Frozen FrozenCold ImageEnvironment ImageFold ImageGetterBindings GetterReturn Joint NextChoice Ownership LibraryOffer.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ** Collecting the requests

    The scan keeps one row for each table address. Each row holds the
    pointers that the table must contain before the program starts. *)
Definition merge (r : Z * list Z) rows := match rows with
  | None => None
  | Some l => match find (fun x => fst x =? fst r) l with
    | None => Some (r :: l)
    | Some old => if list_eq_dec Z.eq_dec (snd old) (snd r) then Some l else None end end.
Definition gather := fold_right merge (Some []).

Lemma gathered rs l : gather rs = Some l -> NoDup (map fst l) /\ forall r, In r rs <-> In r l.
Proof.
  revert l. induction rs as [|r rs IH]; intros l; cbn [gather fold_right].
  - intros [= <-]. split; [constructor|easy].
  - fold (gather rs). unfold merge. destruct (gather rs) as [k|]; [|discriminate].
    destruct (IH k eq_refl) as [Once Same]. destruct (find _ k) as [old|] eqn:F.
    + destruct (list_eq_dec _ _ _) as [Words|]; [|discriminate]. intros [= <-]. split; [exact Once|].
      apply find_some in F as [Here Eq]. apply Z.eqb_eq in Eq.
      assert (old = r) by (destruct old,r; cbn in Eq,Words; congruence). subst old.
      intro x. cbn [In]. rewrite Same. split; [intros [<-|H]; auto|auto].
    + intros [= <-]. split.
      * cbn [map]. constructor; [|exact Once]. intro Hit. apply in_map_iff in Hit as (x & Eq & Here).
        pose proof (find_none _ _ F x Here) as No. cbn beta in No. rewrite Eq,Z.eqb_refl in No. discriminate.
      * intro x. cbn [In]. now rewrite Same.
Qed.

(** The collection succeeds exactly when every two requests for one
    address agree. Repeating a request can never make it fail. *)
Theorem compatible rs : (exists l, gather rs = Some l) <->
  forall x y, In x rs -> In y rs -> fst x = fst y -> snd x = snd y.
Proof.
  split.
  - intros [l Eq] x y X Y Same. destruct (gathered _ _ Eq) as [Once All].
    apply All in X,Y. clear Eq All. induction l as [|z l IH]; [easy|].
    cbn [map] in Once. apply NoDup_cons_iff in Once as [New Once].
    destruct X as [->|X], Y as [->|Y]; [reflexivity| | |now apply IH];
      exfalso; apply New; apply in_map_iff; [exists y|exists x]; split; auto.
  - induction rs as [|r rs IH]; intro Agree; [now exists []|].
    destruct IH as [k Eq]; [intros x y X Y; apply Agree; now right|].
    cbn [gather fold_right]. fold (gather rs). rewrite Eq. unfold merge.
    destruct (find _ k) as [old|] eqn:F; [|now eexists].
    apply find_some in F as [Here Same]. apply Z.eqb_eq in Same.
    destruct (list_eq_dec _ _ _) as [|Bad]; [now eexists|]. exfalso. apply Bad.
    apply Agree; [right; now apply (proj2 (gathered _ _ Eq))|now left|exact Same].
Qed.

Example repeated : gather [(4096,[8;16]);(8192,[24]);(4096,[8;16])] = Some [(8192,[24]);(4096,[8;16])].
Proof. reflexivity. Qed.
Example conflicting : gather [(4096,[8;16]);(8192,[24]);(4096,[8;24])] = None.
Proof. reflexivity. Qed.

Section Scan.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let all := Ownership.enumerate count.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let table := ColdGetter.check files locate relocate V T data hs s frames gs.
Let plain := DirectGetter.provided files locate relocate V.
Definition provide := ColdAlternative.provided files locate relocate V T data hs s frames gs.

(** ** Checking each table

    A table matters only when a file's code calls its getter. We look
    for that call in the code itself, so the result covers the call
    however the compiler came to emit it. *)
Definition line n := ins0 "call" [plt (DirectProvider.sym_of n)].
Definition calls i n := existsb (fun l => if ImageFold.line_dec l (line n) then true else false) (code (files i)).

Variable start : id.
Variable xs : list word.

(** Two files can ask for the same table, and one file can ask for it
    many times. The requests agree when they name the same address
    and the same pointers. A disagreement means that the loader's
    description of that address cannot be trusted, so the scan fails. *)
Definition exported it := match it with IData n (LRo _) 8 _ => [n] | _ => [] end.
Definition names := flat_map (fun j => flat_map exported (program (files j))) all.
Definition resolve j := ColdProvider.resolve T (Ownership.number count j) (program (files j)).
Definition described j g its := (payload_base g,map (FrozenCold.target (resolve j)) its).
Definition request i n := match table i n with
  | Some (j,_,g,_,its) => [described j g its]
  | None => [] end.
Definition requests := flat_map (fun i => flat_map (fun n => if calls i n then request i n else []) names) all.
Definition inventory := gather requests.

(** The entry file also receives the call's arguments. Every other
    file starts with its own globals alone. *)
Definition isolated p len := ColdExclusive.check (map Frozen.region_of data) p (p + 8 * Z.of_nat len) &&
  ColdTable.aliases data p (env (files start)) xs &&
  forallb (fun j => ColdTable.aliases data p (env (files j)) []) all.
Definition check := match inventory with
  | Some rows => forallb (fun r => isolated (fst r) (List.length (snd r))) rows
  | None => false end.

(** The checked declaration comes from the provider's own module, so
    the scan visits its name. The row also finds the getter's label,
    which is why no library route can claim the same name. *)
Lemma declared i n j q g a its : table i n = Some (j,q,g,a,its) ->
  In (IData n (LRo (TAtom "export")) 8 its) (program (files j)) /\
  (exists r, label_pc (code (files j)) (DirectProvider.sym_of n) = Some r) /\
  FrozenCold.start data hs s frames gs (program (files j)) (resolve j) a n its (payload_base g) = true.
Proof.
  unfold table,ColdGetter.check. destruct (relocate _ _) as [x|]; [|discriminate].
  destruct (imported_data _ _) as [[h []]|]; try discriminate.
  destruct (locate x) as [[k r]|]; [|discriminate]. destruct (Fin.eq_dec i k); [discriminate|].
  destruct (_ && _); [|discriminate]. unfold ColdGetter.row. cbv zeta.
  destruct (label_pc _ _) as [m|] eqn:Label; [|discriminate].
  destruct (ColdProvider.replay _ _ _ _ _ _ _ _ _ _) as [[[[md b] t] ys]|] eqn:Replay; [|discriminate].
  destruct (_ && GetterReturn.checked files locate i n k) eqn:Same; [|discriminate].
  cbn [option_map]. intros [= <- <- <- <- <-].
  rewrite !andb_true_iff,!Z.eqb_eq in Same. destruct Same as [[[[[[[[_ X] Y] _] _] _] _] _] _].
  assert (b = h) by (destruct b,h; cbn in X,Y; congruence). subst b.
  pose proof (ColdProvider.linked _ _ _ _ _ _ _ _ _ _ _ _ _ _ Replay) as (M & Member & _ & _ & _ & Start).
  injection M as <-. split; [exact Member|]. split; [now exists m|exact Start].
Qed.

(** ** What an accepted scan establishes

    Every reached table call gets the same answer, whatever path led
    to it. The proof that carries the table through the run can use
    these facts without looking at the scan again. *)
Lemma parts p len : isolated p len = true ->
  ColdExclusive.check (map Frozen.region_of data) p (p + 8 * Z.of_nat len) = true /\
  ColdTable.aliases data p (env (files start)) xs = true /\
  forall j, ColdTable.aliases data p (env (files j)) [] = true.
Proof.
  unfold isolated. rewrite !andb_true_iff. intros [[Own Entry] Files].
  split; [exact Own|]. split; [exact Entry|]. intro j.
  exact (proj1 (forallb_forall _ _) Files j (Ownership.full _ j)).
Qed.

Lemma accepted : check = true -> exists rows, inventory = Some rows /\ NoDup (map fst rows) /\
  forall p ws, In (p,ws) rows -> isolated p (List.length ws) = true.
Proof.
  unfold check. destruct inventory as [rows|] eqn:Rows; [|discriminate]. intro Pass.
  exists rows. split; [reflexivity|]. split; [exact (proj1 (gathered _ _ Rows))|].
  intros p ws Member. exact (proj1 (forallb_forall _ _) Pass (p,ws) Member).
Qed.

(** One call in the code is enough to put the table in the inventory.
    Every later call through the same getter finds the same row. *)
Theorem listed rows i n j q g a its p : inventory = Some rows -> table i n = Some (j,q,g,a,its) ->
  nth_error (code (files i)) p = Some (line n) -> In (described j g its) rows.
Proof.
  intros Rows Test At. apply (proj2 (gathered _ _ Rows)).
  destruct (declared _ _ _ _ _ _ _ Test) as [Member _].
  apply in_flat_map. exists i. split; [apply Ownership.full|]. apply in_flat_map. exists n. split.
  - apply in_flat_map. exists j. split; [apply Ownership.full|]. apply in_flat_map.
    eexists. split; [exact Member|now left].
  - assert (Call : calls i n = true).
    { apply existsb_exists. exists (line n). split; [exact (nth_error_In _ _ At)|].
      destruct (ImageFold.line_dec (line n) (line n)); [reflexivity|contradiction]. }
    rewrite Call. unfold request. rewrite Test. now left.
Qed.

(** Conversely, the inventory invents nothing. Each row describes a
    table that passed the loader's own test for a call in the code. *)
Theorem origin rows p ws : inventory = Some rows -> In (p,ws) rows -> exists i n j q g a its k,
  table i n = Some (j,q,g,a,its) /\ nth_error (code (files i)) k = Some (line n) /\
  p = payload_base g /\ ws = map (FrozenCold.target (resolve j)) its /\
  FrozenCold.start data hs s frames gs (program (files j)) (resolve j) a n its p = true.
Proof.
  intros Rows Member. apply (proj2 (gathered _ _ Rows)) in Member.
  apply in_flat_map in Member as (i & _ & Member). apply in_flat_map in Member as (n & _ & Member).
  destruct (calls i n) eqn:Call; [|contradiction]. unfold request in Member.
  destruct (table i n) as [[[[[j q] g] a] its]|] eqn:Test; [|contradiction].
  destruct Member as [Eq|[]]. unfold described in Eq. injection Eq as <- <-.
  apply existsb_exists in Call as (l & Hit & Eq). destruct (ImageFold.line_dec l (line n)) as [->|]; [|discriminate].
  apply In_nth_error in Hit as [k At]. exists i,n,j,q,g,a,its,k.
  repeat (split; [first [exact Test|exact At|reflexivity]|]). exact (proj2 (proj2 (declared _ _ _ _ _ _ _ Test))).
Qed.

Theorem sound i n j q g a its p : check = true -> table i n = Some (j,q,g,a,its) ->
  nth_error (code (files i)) p = Some (line n) ->
  let b := payload_base g in
  FrozenCold.start data hs s frames gs (program (files j)) (resolve j) a n its b = true /\
  ColdExclusive.check (map Frozen.region_of data) b (b + 8 * Z.of_nat (List.length its)) = true /\
  ColdTable.aliases data b (env (files start)) xs = true /\
  forall k, ColdTable.aliases data b (env (files k)) [] = true.
Proof.
  intros Scan Test At b. split; [exact (proj2 (proj2 (declared _ _ _ _ _ _ _ Test)))|].
  destruct (accepted Scan) as (rows & Rows & _ & Each).
  apply parts. pose proof (Each _ _ (listed _ _ _ _ _ _ _ _ _ Rows Test At)) as Row.
  now rewrite length_map in Row.
Qed.

(** Two rows never share a byte, so a memory can install the tables in
    any order. Each row's range belongs to one loader object, and the
    exclusivity test keeps every other object away from it. *)
Theorem disjoint rows p ws q vs : check = true -> inventory = Some rows ->
  In (p,ws) rows -> In (q,vs) rows -> p <> q ->
  p + 8 * Z.of_nat (List.length ws) <= q \/ q + 8 * Z.of_nat (List.length vs) <= p.
Proof.
  intros Scan Rows P Q Ne. destruct (accepted Scan) as (rows' & Rows' & _ & Each).
  rewrite Rows in Rows'. injection Rows' as <-.
  destruct (parts _ _ (Each _ _ P)) as [Own _].
  destruct (origin _ _ _ Rows Q) as (i & n & j & l & g & a & its & k & _ & _ & _ & Words & Start).
  rewrite Words. clear Words.
  unfold FrozenCold.start in Start. cbv zeta in Start.
  destruct (FrozenCold.regions data hs s (Some (q,map (FrozenCold.target (resolve j)) its))) as [_ Same].
  unfold FrozenCold.test_array,FrozenCold.cold in Start. cbv zeta in Start. rewrite !andb_true_iff in Start.
  destruct Start as [[_ [[[[[[_ Source] Size] _] _] _] _]] _]. apply Z.eqb_eq in Size.
  destruct (ColdPublication.bounds _ _ _ Source) as (_ & r & At & _ & _ & End).
  rewrite Same in At. rewrite Size in End.
  assert (Long : q < r_end r).
  { unfold FrozenCold.global_ok in Source. rewrite !andb_true_iff in Source. destruct Source as [_ Row].
    rewrite Same,At in Row. destruct r as [x e kind life]. cbn [r_end] in *.
    destruct kind,life; try discriminate. rewrite !andb_true_iff in Row. destruct Row as [[_ Row] _].
    now apply Z.ltb_lt in Row. }
  apply lookup_id in At as [Id Member].
  pose proof (proj1 (forallb_forall _ _) Own r Member) as Away. cbn beta in Away. rewrite Id in Away.
  rewrite !orb_true_iff,Z.leb_le in Away. destruct Away as [[Eq|Empty]|Away].
  - apply oid_eqb_eq in Eq. injection Eq as <-. contradiction.
  - change (r_end r <= q) in Empty. lia.
  - apply HeapCheck.separated in Away. change (Values.addr (global_id q)) with q in Away.
    rewrite length_map. lia.
Qed.

(** The linker can enter a file only through its own environment, so
    the test of each file also covers every link. *)
Lemma linked p len ge name dst f : isolated p len = true ->
  NextChoice.links files owner ge name = Some (dst,f) -> ColdTable.aliases data p dst [] = true.
Proof.
  intros Test Hit. destruct (parts _ _ Test) as (_ & _ & Files). unfold NextChoice.links in Hit.
  destruct (find_fn ge name); [discriminate|]. destruct (owner name) as [j|]; [|discriminate].
  destruct (find_fn _ _) as [[g|]|]; try discriminate. injection Hit as <- _. apply Files.
Qed.

(** ** The two getter tests

    The runtime still supplies only the names that the ordinary test
    accepts. A checked table never passes that test, because its
    declaration needs relocations, so the two routes never overlap. *)
Theorem separate i n r : table i n = Some r -> plain i n = false.
Proof.
  destruct r as [[[[j q] g] a] its]. intro Test.
  destruct (declared _ _ _ _ _ _ _ Test) as (_ & [r Label] & _).
  unfold plain,DirectGetter.provided. apply orb_false_iff. split.
  - unfold DirectGetter.library. apply andb_false_iff. right. apply not_true_is_false. intro Every.
    pose proof (proj1 (forallb_forall _ _) Every j (Ownership.full _ j)) as Missing.
    unfold DirectGetter.absent in Missing. unfold DirectProvider.sym_of in Label. now rewrite Label in Missing.
  - apply andb_false_iff. right. apply not_true_is_false. intro Old.
    refine (ColdOverlap.nonempty raw locate relocate V providers T data hs s frames gs i j n q g a its true Test _).
    unfold DirectProvider.check in Old. unfold table,ColdGetter.check in Test.
    destruct (relocate _ _) as [x|]; [|discriminate]. destruct (locate x) as [[k m]|].
    2: discriminate.
    destruct (Fin.eq_dec i k); [discriminate|]. fold files in Test,Old.
    destruct (imported_data _ _) as [[h []]|]; try discriminate.
    destruct (_ && _) in Test; [|discriminate].
    destruct (ColdGetter.row _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[t ys]|]; [|discriminate].
    cbn [option_map] in Test. injection Test as <- <- <- <- <-.
    apply andb_true_iff in Old as [_ Old]. apply andb_true_iff in Old as [_ Old].
    unfold DirectProvider.row in Old. cbv zeta in Old. destruct (label_pc _ _); [|discriminate].
    rewrite !andb_true_iff in Old. destruct Old as [[[[[_ Body] _] _] _] _].
    apply existsb_exists in Body as (it & Mem & One). destruct it; try discriminate.
    unfold ImageGetterBindings.exported in One. apply andb_true_iff in One as [Key One].
    apply term_eqb_eq in Key. subst.
    destruct (EmitData.linkage_flags _) as [[tag fs]|] eqn:Flags; [|discriminate].
    destruct (snd _) eqn:Empty; [|discriminate]. apply andb_true_iff in One as [Tag RO].
    apply term_eqb_eq in Tag. subst tag. apply Bool.eqb_prop in RO.
    unfold no_relocations. eauto 10.
Qed.

(** The wider test only adds names. A file that passed the ordinary
    scan therefore passes the wider one, with every other test kept. *)
Lemma wider i n : plain i n = true -> provide i n = true.
Proof. apply ColdAlternative.preserves. Qed.

Lemma accepts p q os md x : (forall n, p n = true -> q n = true) ->
  DirectGetter.accepts p os md x = true -> DirectGetter.accepts q os md x = true.
Proof.
  intros More. unfold DirectGetter.accepts. rewrite !andb_true_iff. intros [Form Name]. split; [exact Form|].
  destruct (external_name x); [|reflexivity]. apply andb_true_iff in Name as [Import Hit].
  apply andb_true_iff. auto.
Qed.

Theorem widen units library marks dyn local p q : (forall i n, p i n = true -> q i n = true) ->
  Joint.checked_with raw units V providers locate relocate library p marks dyn local = true ->
  Joint.checked_with raw units V providers locate relocate library q marks dyn local = true.
Proof.
  intros More Pass. apply forallb_forall. intros i Here.
  pose proof (proj1 (forallb_forall _ _) Pass i Here) as Row. clear Pass.
  unfold Joint.file_check_with in Row |- *. apply andb_true_iff in Row as [Head Row].
  apply andb_true_iff. split; [exact Head|]. destruct (force_pieces _) as [os|]; [|discriminate].
  apply andb_true_iff in Row as [Flat Items]. apply andb_true_iff. split; [exact Flat|].
  unfold all_in_family in Items |- *. apply forallb_forall. intros part Part.
  pose proof (proj1 (forallb_forall _ _) Items part Part) as Each. cbn beta in Each.
  destruct part as [ys|]; [|discriminate]. apply forallb_forall. intros x X.
  pose proof (proj1 (forallb_forall _ _) Each x X) as One. clear Items Each.
  unfold Joint.selected_by in One |- *. apply andb_true_iff in One as [Family One].
  apply andb_true_iff. split; [exact Family|]. destruct (Joint.choose_route _ _ _ _ _ _ _ _ _ _); try exact One.
  rewrite !orb_true_iff in One |- *. destruct One as [[One|Get]|Call]; [left; now left| |now right].
  left. right. exact (accepts _ _ _ _ _ (More i) Get).
Qed.
End Scan.

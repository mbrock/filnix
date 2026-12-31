(** A checked file must use the pointer listed for each object that it
    defines or imports. We recover the row from the printed name before
    using the file's own labels to check the address. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Runtime.
From Nanofil Require Validate.
From Backend Require Import Layout Amd64Machine Amd64Flow Amd64Checks Gimso SelectRuntime ImageEnvironment.
From Backend Require Plan Abi EmitData LocatedMemory.
Import ListNotations.
Local Open Scope Z_scope.

Lemma named_spec rs n r : named rs n = Some r ->
  lookup n (map (fun r => (key r,pointer r)) rs) = Some (pointer r) /\ In r rs /\ key r = n.
Proof.
  unfold named. induction rs as [|x rest IH]; cbn; [discriminate|].
  destruct (name_eqb n (key x)) eqn:E.
  - cbn. destruct (filter _ rest); [|discriminate]. intros [= <-]. split; [reflexivity|].
    split; [now left|]. symmetry. now apply term_eqb_eq.
  - intro H. destruct (IH H) as (A & B & C). split; [exact A|]. split; [now right|exact C].
Qed.

Lemma single {A : Type} (f : A -> string) xs r : unique (map f xs) = true -> In r xs ->
  filter (fun p => String.eqb (f r) (f p)) xs = [r].
Proof.
  induction xs as [|x xs IH]; [contradiction|]. cbn. rewrite andb_true_iff,negb_true_iff.
  intros [No Rest] [->|InTail].
  - rewrite String.eqb_refl. f_equal. destruct (filter _ _) as [|y ys] eqn:E; [reflexivity|].
    assert (In y (filter (fun p => String.eqb (f r) (f p)) xs)) by (rewrite E; now left).
    apply filter_In in H as [Y Test]. exfalso. apply Bool.diff_true_false. rewrite <- No.
    symmetry. apply existsb_exists. exists (f y). split; [now apply in_map|exact Test].
  - destruct (String.eqb (f r) (f x)) eqn:E; [|now apply IH].
    apply String.eqb_eq in E. exfalso. apply Bool.diff_true_false. rewrite <- No.
    symmetry. apply existsb_exists. exists (f r). split; [now apply in_map|now apply String.eqb_eq].
Qed.

Lemma at_spec T i s x : unique (map fst (names T i)) = true ->
  at_address T i s x = true -> symbol T i s = Some x.
Proof.
  intros U. unfold at_address. intro Eq. apply andb_true_iff in Eq as [_ Eq]. revert Eq.
  destruct (filter _ _) as [|[k y] [|p ps]] eqn:E; try discriminate.
  intro Eq. apply Z.eqb_eq in Eq. subst y.
  assert (In (k,x) (filter (fun p => String.eqb s (fst p)) (labels T i))) by (rewrite E; now left).
  apply filter_In in H as [Here Key]. apply String.eqb_eq in Key. subst s.
  unfold symbol. rewrite (single _ _ (k,x) U); [reflexivity|]. unfold names. apply in_or_app. now left.
Qed.

Theorem rows_lookup : lookup_claim.
Proof.
  intros T H i md ge rt r Cand R. unfold candidate in Cand.
  destruct (_ && _)%bool eqn:Checks in Cand; [|discriminate]. injection Cand as <- <-.
  rewrite !andb_true_iff in Checks. destruct Checks as [[[[[[_ Names] _] _] _] _] _].
  cbn. unfold globals. revert R Names. generalize (rows T i). intros rs.
  induction rs as [|x xs IH]; [contradiction|]. cbn. rewrite andb_true_iff,negb_true_iff.
  intros [->|InTail] [No Rest].
  - unfold name_eqb. now rewrite term_eqb_refl.
  - destruct (name_eqb (key r) (key x)) eqn:E; [|now apply IH].
    apply term_eqb_eq in E. exfalso. apply Bool.diff_true_false. rewrite <- No.
    symmetry. apply existsb_exists. exists (name_text (key r)). split; [apply in_map_iff; now exists r|].
    apply String.eqb_eq. now rewrite E.
Qed.

Lemma claim : constructor_claim.
Proof.
  intros T H i md ge rt Sound Cand. unfold candidate in Cand.
  destruct (_ && _)%bool eqn:Checks in Cand; [|discriminate]. injection Cand as <- <-.
  rewrite !andb_true_iff in Checks. destruct Checks as [[[[[[Labels Names] Req] _] Fits] Items] _].
  apply andb_true_iff in Req as [_ Bases]. apply andb_true_iff in Bases as [Bases _].
  rewrite forallb_forall in Bases.
  rewrite forallb_forall in Fits, Items.
  assert (Row : forall r, In r (rows T i) -> In r (inventory T) /\ visible i r = true).
  { intros r R. unfold rows in R. now apply filter_In in R. }
  constructor.
  - split; [reflexivity|]. split.
    + intros s p Mem. cbn in Mem. unfold globals in Mem. apply in_map_iff in Mem as (r & E & R).
      injection E as _ <-. specialize (Bases r (proj1 (Row r R))). unfold valid_base in Bases. rewrite !andb_true_iff in Bases.
      destruct Bases as [[[Lo Hi] _] _]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
      unfold LocatedMemory.pointer_bound. lia.
    + intros x m r t Canon Step. cbn in Step.
      destruct (free_res_frees x m r t Step) as [->|(_ & _ & _ & _ & _ & _ & Bytes & _)]; [exact Canon|].
      intro a. rewrite Bytes. apply Canon.
  - intros n lk align items linkage flags header Member Flags Symbol.
    specialize (Items _ Member). cbn in Items. rewrite Flags in Items.
    destruct (named (rows T i) n) as [r|] eqn:Named; [|discriminate].
    destruct (named_spec _ _ _ Named) as (Look & R & Key).
    rewrite !andb_true_iff in Items. destruct Items as [[[Own _] Kind] _].
    destruct (value r) as [g ro|b] eqn:Value; [|discriminate]. apply eqb_prop in Kind. subst ro.
    specialize (Fits r R). unfold fits in Fits. rewrite Value,Own in Fits. rewrite !andb_true_iff in Fits.
    destruct Fits as [NoRead Addr]. cbn in NoRead. apply negb_true_iff in NoRead. rewrite NoRead in Addr.
    cbn in Addr. apply andb_true_iff in Addr as [DO _]. apply at_spec in DO; [|exact Labels].
    cbn in Symbol. rewrite Key in DO. rewrite DO in Symbol. injection Symbol as <-.
    cbn. unfold globals. rewrite Look. unfold pointer. rewrite Value. cbn. now rewrite Z.sub_add.
  - intros n h (Copy & Target & g & Direct) Symbol.
    destruct Copy as (f & b & d & F & B & I). specialize (Items _ F). cbn in Items.
    rewrite forallb_forall in Items. specialize (Items _ B). rewrite forallb_forall in Items.
    specialize (Items _ I). cbn in Items. unfold copy_ok in Items.
    destruct (named (rows T i) n) as [r|] eqn:Named; [|discriminate].
    destruct (named_spec _ _ _ Named) as (Look & R & Key).
    rewrite Target,Direct in Items. destruct (find_alias n md); [discriminate|].
    destruct (value r) as [c ro|lower] eqn:Value; [discriminate|].
    specialize (Fits r R). unfold fits in Fits. rewrite Value in Fits. rewrite !andb_true_iff in Fits.
    destruct Fits as [_ FO]. unfold owns in Items. destruct (provider r); [|discriminate].
    apply at_spec in FO; [|exact Labels]. cbn in Symbol. rewrite Key in FO.
    unfold pointer in FO. rewrite Value in FO. cbn in FO. rewrite FO in Symbol. injection Symbol as <-.
    cbn. unfold globals. rewrite Look. unfold pointer. rewrite Value,Key. now rewrite Z.sub_add.
  - intros n b flag (Copy & Target & Direct & Alias & Data & Free & Calls) Getter.
    destruct Copy as (f & blk & d & F & B & I). specialize (Items _ F). cbn in Items.
    rewrite forallb_forall in Items. specialize (Items _ B). rewrite forallb_forall in Items.
    specialize (Items _ I). cbn in Items. unfold copy_ok in Items.
    destruct (named (rows T i) n) as [r|] eqn:Named; [|discriminate].
    destruct (named_spec _ _ _ Named) as (Look & R & Key).
    rewrite Target,Direct,Alias in Items. rewrite !andb_true_iff in Items. destruct Items as [[[Reads _] _] _].
    unfold reads in Reads. apply existsb_exists in Reads as (j & J & E). apply Nat.eqb_eq in E. subst j.
    pose proof (Sound r i b flag (proj1 (Row r R)) J) as S. rewrite Key in S. specialize (S Getter).
    cbn. unfold globals. rewrite Look. unfold pointer. destruct (value r) as [c ro|lower]; [|contradiction].
    destruct S as [-> ->]. reflexivity.
Qed.

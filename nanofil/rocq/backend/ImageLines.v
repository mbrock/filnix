(** Several labels can name the same instruction in a [[thunk]]. The table marks one
    line at each offset as the place where a return or an indirect call
    resumes. We check that the machine skips only labels on its way
    from that line to the instruction. *)
From Stdlib Require Import List String ZArith Bool Lia FMapPositive.
From Backend Require Import Asm Amd64Flow Amd64ProcedureLoop Amd64File Layout Amd64Word.
Import ListNotations.
Local Open Scope Z_scope.

(** Each line has a byte offset. A true bit selects the line where the
    machine resumes when it looks up that offset. *)
Definition rows := list (positive * bool).
Fixpoint index (xs : rows) (p : Z) := match xs with
  | [] => PositiveMap.empty Z
  | (a,keep)::rest => let next := index rest (p+1) in
      if keep then PositiveMap.add a p next else next
  end.
Definition offset (xs : rows) p := Z.pos (fst (nth p xs (1%positive,false))).
Definition lookup xs x := match x with
  | Z.pos a => option_map Z.to_nat (PositiveMap.find a (index xs 0))
  | _ => None end.

Lemma origin xs a i p : PositiveMap.find a (index xs p) = Some i ->
  exists n, (n < List.length xs)%nat /\ offset xs n = Z.pos a /\ i = p + Z.of_nat n.
Proof.
  revert p. induction xs as [|[x b] xs IH]; intro p; cbn [index].
  - rewrite PositiveMap.gempty. discriminate.
  - destruct b.
    + destruct (Pos.eq_dec a x) as [->|Ne].
      * rewrite PositiveMap.gss. intros [= <-]. exists O. split; [cbn; lia|].
        split; [reflexivity|lia].
      * rewrite PositiveMap.gso by exact Ne.
        intros Hit. destruct (IH _ Hit) as (n & B & E & I).
        exists (S n). split; [cbn; lia|]. split; [exact E|lia].
    + intros Hit. destruct (IH _ Hit) as (n & B & E & I).
      exists (S n). split; [cbn; lia|]. split; [exact E|lia].
Qed.

(** The lookup must select the exact line after a call or an entry label.
    Elsewhere it can select an earlier label in the same run of labels. *)
Definition anchor (l : line) (entry : string -> bool) := match l with
  | Ins "call" _ _ => true | Label (LSym n) => entry n | _ => false end.
Definition lower (l : line) lo p := match l with
  | Label (LSym _) => lo | _ => p+1 end.
Definition good (l : line) (xs : rows) a q lo p := match l with
  | Ins _ _ _ => (lo <=? q) && (q <=? p)
  | Label _ => Z.pos a =? offset xs O
  | _ => true end.
Fixpoint scan (entry : string -> bool) (ix : PositiveMap.t Z) (ls : list line)
    (xs : rows) (lo p : Z) (required : bool) :=
  match ls,xs with
  | [],[] => negb required
  | l::ls',(a,_)::xs' => match PositiveMap.find a ix with
    | Some q => (Z.pos a <? 2^48) && (negb required || (q =? p)) && good l xs' a q lo p &&
      scan entry ix ls' xs' (lower l lo p) (p+1) (anchor l entry)
    | None => false end
  | _,_ => false end.
Definition checked code xs :=
  let names := flat_map taken code in
  scan (fun n => existsb (String.eqb n) names) (index xs 0) code xs 0 0 false.

Lemma lengths e ix ls xs lo p r : scan e ix ls xs lo p r = true ->
  List.length ls = List.length xs.
Proof.
  revert xs lo p r. induction ls as [|l ls IH]; intros [|[a b] xs] lo p r; cbn [scan]; try discriminate; auto.
  destruct (PositiveMap.find a ix); [|discriminate]. rewrite andb_true_iff.
  intros [_ H]. cbn. f_equal. now apply (IH _ _ _ _ H).
Qed.

Section Table.
Variable code : list line.
Variable xs : rows.
Hypothesis Ok : checked code xs = true.
Local Abbreviation ix := (index xs 0).
Local Abbreviation entry := (entry_label code).

Lemma suffix n l : nth_error code n = Some l -> skipn n code = l :: skipn (S n) code.
Proof.
  clear Ok. revert code. induction n; intros [|h t] H; try discriminate.
  - now injection H as ->.
  - now apply IHn.
Qed.

Lemma at_line n : (n <= List.length code)%nat ->
  exists lo r, skips code lo n /\
    scan entry ix (skipn n code) (skipn n xs) (Z.of_nat lo) (Z.of_nat n) r = true /\
    (forall p l, n = S p -> nth_error code p = Some l -> r = anchor l entry).
Proof.
  induction n as [|n IH]; intro Bound.
  - exists O,false. split; [unfold skips; split; intros; lia|].
    split; [exact Ok|intros; discriminate].
  - destruct (IH ltac:(lia)) as (lo & r & [Le Run] & Test & _).
    destruct (nth_error code n) as [l|] eqn:Line; [|apply nth_error_None in Line; lia].
    rewrite (suffix _ _ Line) in Test. cbn [scan] in Test.
    destruct (skipn n xs) as [|[a b] ys] eqn:Y; [discriminate|].
    destruct (PositiveMap.find a ix); [|discriminate]. apply andb_true_iff in Test as [_ Next].
    replace (skipn (S n) xs) with ys by (change (ys = skipn (1+n) xs); rewrite <- skipn_skipn, Y; reflexivity).
    rewrite Nat2Z.inj_succ. change (Z.succ (Z.of_nat n)) with (Z.of_nat n + 1).
    enough (exists k, skips code k (S n) /\ Z.of_nat k = lower l (Z.of_nat lo) (Z.of_nat n)) as (k & K & Eq).
    { exists k,(anchor l entry). rewrite Eq. split; [exact K|]. split; [exact Next|].
      intros p t [= <-] H. rewrite Line in H. now injection H as <-. }
    destruct l as [[num|name]|x|op suf args|d];
      try (exists (S n); split; [unfold skips; split; intros; lia|cbn [lower]; lia]).
    exists lo. split; [|reflexivity]. split; [lia|]. intros k Range.
    destruct (Nat.eq_dec k n) as [->|Ne]; [eauto|apply Run; lia].
Qed.

Lemma head_at {A} (ls : list A) n d : nth n ls d = nth O (skipn n ls) d.
Proof. revert ls. induction n; intros [|x t]; try reflexivity. apply IHn. Qed.

Lemma landing n l : nth_error code n = Some l ->
    offset xs n < 2^48 /\ exists q, lookup xs (offset xs n) = Some q /\
    (executes code n -> skips code q n) /\
    (forall p t, n = S p -> nth_error code p = Some t -> anchor t entry = true -> q = n) /\
    (forall a, l = Label a -> offset xs n = offset xs (S n)).
Proof.
  intro Line. assert (B : (n < List.length code)%nat) by (apply nth_error_Some; congruence).
  destruct (at_line n ltac:(lia)) as (lo & r & [Le Run] & Test & Prev).
  rewrite (suffix _ _ Line) in Test. cbn [scan] in Test.
  unfold offset. rewrite (head_at xs n), (head_at xs (S n)).
  replace (skipn (S n) xs) with (skipn 1 (skipn n xs)) by (rewrite skipn_skipn; reflexivity).
  destruct (skipn n xs) as [|[a b] ys]; [discriminate|].
  destruct (PositiveMap.find a ix) as [q|] eqn:Found; [|discriminate].
  repeat rewrite andb_true_iff in Test. destruct Test as (((Bound & Pin) & Good) & _).
  split; [now apply Z.ltb_lt|]. exists (Z.to_nat q). split.
  - change (option_map Z.to_nat (PositiveMap.find a ix) = Some (Z.to_nat q)). now rewrite Found.
  - split.
    + intros (op & suf & args & E). rewrite Line in E. injection E as ->.
      apply andb_true_iff in Good as [Low High]. apply Z.leb_le in Low,High.
      split; [lia|]. intros k Range. apply Run. lia.
    + split.
      * intros p t Eq H Mark. rewrite (Prev p t Eq H),Mark in Pin.
        cbn in Pin. apply Z.eqb_eq in Pin. lia.
      * intros name ->. cbn [good] in Good. apply Z.eqb_eq in Good. exact Good.
Qed.

Lemma on_label name pc : label_pc code name = Some pc ->
  exists p, pc = S p /\ nth_error code p = Some (Label (LSym name)).
Proof.
  clear Ok. revert pc. induction code as [|l t IH]; intros pc H; [discriminate|].
  cbn [label_pc] in H. destruct (seek name l) eqn:E.
  - destruct (label_pc t name); [|discriminate]. injection H as <-.
    destruct (IH _ eq_refl) as (p & -> & P). now exists (S p).
  - destruct l as [[z|s]| | | ]; try discriminate. cbn [seek] in E.
    destruct (String.eqb s name) eqn:Eq; [|discriminate]. apply String.eqb_eq in Eq.
    subst s. injection H as <-. now exists O.
Qed.

Lemma pinned p l : nth_error code p = Some l -> anchor l entry = true ->
  (S p < List.length code)%nat -> lookup xs (offset xs (S p)) = Some (S p).
Proof.
  intros Line Pin B. apply nth_error_Some in B.
  destruct (nth_error code (S p)) eqn:Next; [|contradiction].
  destruct (landing _ _ Next) as (_ & q & Hit & _ & Mark & _).
  now rewrite (Mark _ _ eq_refl Line Pin) in Hit.
Qed.

Variable bias : Z.
Hypothesis Small : 0 <= bias < 2^48.
Variable rt : linkage.
Variable outside : Z -> option string.
Hypothesis External : forall a name, outside a = Some name ->
  symbol_address rt name = Some a /\ label_pc code name = None.
Hypothesis Linked : forall name pc, label_pc code name = Some pc ->
  symbol_address rt name = Some (bias + offset xs pc).

(** The loader adds the bias to each offset. Subtracting it before a
    lookup lets every load of the same file use the same index. *)
Definition build : addresses rt code.
Proof.
  refine (Build_addresses rt code (fun p => bias + offset xs p)
    (fun a => lookup xs (a-bias)) _ _ _ _ _ outside External Linked).
  - intros p B. apply nth_error_Some in B. destruct (nth_error code p) eqn:L; [|contradiction].
    pose proof (proj1 (landing _ _ L)) as Upper.
    change (0 <= bias + offset xs p < 2^64). unfold offset in *. lia.
  - intros a p. destruct (a-bias) as [|v|] eqn:E; try discriminate.
    unfold lookup. destruct (PositiveMap.find v ix) eqn:H; [|discriminate].
    intros [= <-]. destruct (origin _ _ _ _ H) as (n & B & A & ->).
    rewrite Z.add_0_l,Nat2Z.id,A. split; [rewrite (lengths _ _ _ _ _ _ _ Ok); exact B|lia].
  - intros p B. apply nth_error_Some in B. destruct (nth_error code p) eqn:L; [|contradiction].
    destruct (landing _ _ L) as (_ & q & Hit & Run & _). exists q.
    replace (bias + offset xs p - bias) with (offset xs p) by lia. now split.
  - intros p s args L B. replace (bias + offset xs (S p) - bias) with (offset xs (S p)) by lia.
    exact (pinned _ _ L eq_refl B).
  - intros name p Lab B Mark. destruct (on_label _ _ Lab) as (k & -> & L).
    replace (bias + offset xs (S k) - bias) with (offset xs (S k)) by lia. exact (pinned _ _ L Mark B).
Defined.

Lemma faithful : assembled build.
Proof.
  intros p a L. destruct (landing _ _ L) as (_ & q & _ & _ & _ & Equal).
  change (bias + offset xs p = bias + offset xs (S p)). now rewrite (Equal a eq_refl).
Qed.
End Table.

(** The linker can give several lines one offset, but the machine
    has only one way back from that offset. A call or an address-taken
    label fixes the next line. Otherwise we can choose the instruction
    itself, or any line if the offset contains no instruction. *)
From Stdlib Require Import List String Bool ZArith Lia FMapPositive.
From Backend Require Import Asm Amd64File ImageLines.
From Backend Require Amd64Labels Amd64Flow Amd64ProcedureLoop Amd64EncodeLabels Encode ImageBuild.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition pin code n := exists p l, n = S p /\ nth_error code p = Some l /\
  anchor l (entry_label code) = true.

(** The listing determines which successors must exist. Placement
    determines which of those successors share an offset. A label
    at the very end uses the table's default offset of one. *)
Record fits (code : list line) (xs : rows) : Prop := {
  size : List.length code = List.length xs;
  successor : forall p, pin code p -> (p < List.length code)%nat;
  small : forall p, (p < List.length code)%nat -> offset xs p < 2^48;
  labels : forall p a, nth_error code p = Some (Label a) -> offset xs p = offset xs (S p);
  pins : forall p q, pin code p -> pin code q -> offset xs p = offset xs q -> p = q;
  instructions : forall p q, executes code p -> executes code q -> offset xs p = offset xs q -> p = q;
  path : forall p q, pin code p -> executes code q -> offset xs p = offset xs q -> skips code p q
}.

Local Lemma first code p q r : executes code p -> skips code r p -> skips code r q -> (q <= p)%nat.
Proof.
  intros (op & s & args & I) [Low _] [_ Run]. destruct (Nat.le_gt_cases q p) as [Le|Gt]; [assumption|].
  destruct (Run p ltac:(lia)) as [n H]. congruence.
Qed.

Theorem necessary code xs : checked code xs = true -> fits code xs.
Proof.
  intro Ok. pose proof (lengths _ _ _ _ _ _ _ Ok) as Len.
  assert (Next : forall p, pin code p -> (p < List.length code)%nat).
  { intros p (k & l & -> & H & A). assert (B : (k < List.length code)%nat) by (apply nth_error_Some; congruence).
    destruct (Nat.eq_dec (S k) (List.length code)) as [E|E]; [|lia].
    destruct (at_line _ _ Ok (S k) ltac:(lia)) as (lo & r & _ & Test & Prev).
    rewrite (Prev k l eq_refl H),A,E,skipn_all,Len,skipn_all in Test. discriminate. }
  assert (Exact : forall p, pin code p -> lookup xs (offset xs p) = Some p).
  { intros p P. pose proof (Next p P) as B. destruct P as (k & l & -> & H & A).
    exact (pinned _ _ Ok _ _ H A B). }
  assert (Run : forall p, executes code p -> exists r, lookup xs (offset xs p) = Some r /\ skips code r p).
  { intros p Ex. destruct Ex as (op & s & args & H).
    destruct (landing _ _ Ok _ _ H) as (_ & r & Find & Steps & _).
    exists r. split; [exact Find|apply Steps; now exists op,s,args]. }
  constructor; [exact Len|exact Next| | | | |].
  - intros p B. apply nth_error_Some in B. destruct (nth_error code p) eqn:E; [exact (proj1 (landing _ _ Ok _ _ E))|contradiction].
  - intros p a H. destruct (landing _ _ Ok _ _ H) as (_ & r & _ & _ & _ & Eq). exact (Eq a eq_refl).
  - intros p q P Q E. specialize (Exact p P) as X. rewrite E,(Exact q Q) in X. congruence.
  - intros p q P Q E. destruct (Run p P) as (r & H & A), (Run q Q) as (t & I & B).
    rewrite E,I in H. injection H as ->. apply Nat.le_antisymm; eapply first; eassumption.
  - intros p q P Q E. destruct (Run q Q) as (r & H & A). rewrite <- E,(Exact p P) in H. now injection H as <-.
Qed.

Definition pinned_at code p := match p with
  | O => false
  | S k => match nth_error code k with Some l => anchor l (entry_label code) | None => false end end.
Definition instruction_at (code : list line) p := match nth_error code p with Some (Ins _ _ _) => true | _ => false end.

Local Lemma pin_spec code p : pinned_at code p = true <-> pin code p.
Proof.
  split.
  - destruct p as [|p]; [discriminate|]. cbn [pinned_at]. destruct (nth_error code p) as [l|] eqn:E; [|discriminate].
    intro A. exists p,l. exact (conj eq_refl (conj E A)).
  - intros (k & l & -> & H & A). cbn [pinned_at]. now rewrite H.
Qed.

Local Lemma instruction_spec code p : instruction_at code p = true <-> executes code p.
Proof.
  unfold instruction_at. split.
  - destruct (nth_error code p) as [[| |op s args|]|] eqn:E; try discriminate. intro. now exists op,s,args.
  - intros (op & s & args & I). now rewrite I.
Qed.

(** The observer first records required successors, then fills unused
    offsets from instructions, then from the remaining lines. We give
    the same priority rule as a search over the placed listing. *)
Definition choose code xs a :=
  let same := fun p => offset xs p =? a in
  let ps := seq O (List.length code) in
  match find (fun p => same p && pinned_at code p) ps with
  | Some p => p
  | None => match find (fun p => same p && instruction_at code p) ps with
    | Some p => p | None => match find same ps with Some p => p | None => O end end end.

Lemma choice code xs p : fits code xs -> (p < List.length code)%nat ->
  let q := choose code xs (offset xs p) in
  (q < List.length code)%nat /\ offset xs q = offset xs p /\
  (pin code p -> q = p) /\ (executes code p -> skips code q p).
Proof.
  intros Fit B. assert (I : In p (seq O (List.length code))) by (apply in_seq; lia).
  unfold choose. cbv zeta.
  destruct (find _ _) as [q|] eqn:P.
  - apply find_some in P as [J E]. apply in_seq in J. apply andb_true_iff in E as [E Mark].
    apply Z.eqb_eq in E. apply pin_spec in Mark. split; [tauto|]. split; [exact E|]. split.
    + intro H. exact (pins _ _ Fit _ _ Mark H E).
    + intro H. exact (path _ _ Fit _ _ Mark H E).
  - apply find_none with (x:=p) in P; [|exact I]. rewrite Z.eqb_refl in P. cbn [andb] in P.
    assert (N : ~ pin code p) by (intro H; apply pin_spec in H; congruence).
    destruct (find _ _) as [q|] eqn:X.
    + apply find_some in X as [J E]. apply in_seq in J. apply andb_true_iff in E as [E Ex].
      apply Z.eqb_eq in E. apply instruction_spec in Ex. split; [tauto|]. split; [exact E|]. split; [tauto|].
      intro H. rewrite (instructions _ _ Fit _ _ Ex H E). unfold skips. split; intros; lia.
    + apply find_none with (x:=p) in X; [|exact I]. rewrite Z.eqb_refl in X. cbn [andb] in X.
      assert (D : ~ executes code p) by (intro H; apply instruction_spec in H; congruence).
      destruct (find _ _) as [q|] eqn:F.
      * apply find_some in F as [J E]. apply in_seq in J. apply Z.eqb_eq in E. tauto.
      * apply find_none with (x:=p) in F; [|exact I]. now rewrite Z.eqb_refl in F.
Qed.

Fixpoint mark (pick : Z -> nat) (xs : rows) (p : nat) : rows := match xs with
  | [] => []
  | (a,_)::tail => (a,Nat.eqb p (pick (Z.pos a))) :: mark pick tail (S p) end.
Definition points code xs := mark (choose code xs) xs O.

Lemma positions pick xs p : List.length (mark pick xs p) = List.length xs /\
  forall n, offset (mark pick xs p) n = offset xs n.
Proof.
  revert p. induction xs as [|[a b] xs IH]; intro p; [now split|].
  destruct (IH (S p)) as [Len Eq]. split; [cbn [mark List.length]; now f_equal|].
  intros [|n]; [reflexivity|apply Eq].
Qed.

Local Lemma selected pick xs p a n : (n < List.length xs)%nat -> offset xs n = Z.pos a ->
  pick (Z.pos a) = (p+n)%nat ->
  PositiveMap.find a (index (mark pick xs p) (Z.of_nat p)) = Some (Z.of_nat (p+n)).
Proof.
  revert p n. induction xs as [|[x b] xs IH]; intros p [|n] B E Pick; try now inversion B.
  - change (Z.pos x = Z.pos a) in E. injection E as ->. cbn [mark index].
    rewrite Pick,Nat.add_0_r,Nat.eqb_refl,PositiveMap.gss. reflexivity.
  - cbn [mark index]. replace (Z.of_nat p + 1) with (Z.of_nat (S p)) by lia.
    replace (p + S n)%nat with (S p + n)%nat in * by lia.
    destruct (Nat.eqb_spec p (pick (Z.pos x))) as [Eq|Ne].
    + rewrite PositiveMap.gso by (intro H; subst x; lia). apply IH; [cbn in B; lia|exact E|exact Pick].
    + apply IH; [cbn in B; lia|exact E|exact Pick].
Qed.

Local Lemma tail_at {A} (ls : list A) p x tail : skipn p ls = x::tail ->
  nth_error ls p = Some x /\ skipn (S p) ls = tail.
Proof.
  revert ls. induction p; intros [|l ls] E; try discriminate.
  - injection E as -> ->. now split.
  - exact (IHp ls E).
Qed.

(** The scan remembers the first line in the current run of symbolic
    labels. Any valid path to the next instruction begins at or after
    that lower bound. *)
Local Lemma advance code p l lo : nth_error code p = Some l ->
  (forall q, skips code q p -> lo <= Z.of_nat q) ->
  forall q, skips code q (S p) -> lower l lo (Z.of_nat p) <= Z.of_nat q.
Proof.
  intros Line Low q [B Run]. destruct (Nat.eq_dec q (S p)) as [->|N].
  - assert (lo <= Z.of_nat p) by (apply Low; unfold skips; split; intros; lia).
    destruct l as [[|]| | |]; cbn [lower]; lia.
  - destruct (Run p ltac:(lia)) as [s H]. rewrite Line in H. injection H as ->.
    apply Low. split; [lia|]. intros k K. apply Run. lia.
Qed.

Theorem sufficient code xs : fits code xs -> checked code (points code xs) = true.
Proof.
  intro Fit. set (ys := points code xs). pose proof (positions (choose code xs) xs O) as [Length Eq].
  fold (points code xs) in Length,Eq. fold ys in Length,Eq. rewrite <- (size _ _ Fit) in Length.
  enough (forall ls zs p lo r, skipn p code = ls -> skipn p ys = zs ->
    (p <= List.length code)%nat -> (forall q, skips code q p -> lo <= Z.of_nat q) ->
    (r = true -> pin code p) ->
    scan (entry_label code) (index ys 0) ls zs lo (Z.of_nat p) r = true) as All.
  { apply (All code ys O); try reflexivity; [lia|intros; lia|discriminate]. }
  induction ls as [|l ls IH]; intros zs p lo r Lines Rows B Low Prev.
  - apply (f_equal (@List.length line)) in Lines. rewrite length_skipn in Lines. cbn in Lines.
    rewrite <- Rows,skipn_all2 by lia. destruct r; [pose proof (successor _ _ Fit _ (Prev eq_refl)); lia|reflexivity].
  - destruct (tail_at _ _ _ _ Lines) as [Line Tail].
    assert (Here : (p < List.length code)%nat) by (apply nth_error_Some; congruence).
    destruct zs as [|[a b] zs].
    { apply (f_equal (@List.length _)) in Rows. rewrite length_skipn in Rows. cbn in Rows. lia. }
    destruct (tail_at _ _ _ _ Rows) as [_ Rest].
    assert (At : offset xs p = Z.pos a) by (rewrite <- Eq; unfold offset; rewrite head_at,Rows; reflexivity).
    pose proof (small _ _ Fit p Here) as Small. rewrite At in Small.
    pose proof (choice _ _ p Fit Here) as Pick. cbv zeta in Pick. rewrite At in Pick.
    set (q := choose code xs (Z.pos a)) in *. destruct Pick as (Bound & Same & Pin & Route).
    assert (Hit : PositiveMap.find a (index ys 0) = Some (Z.of_nat q)).
    { exact (selected (choose code xs) xs O a q ltac:(rewrite <- (size _ _ Fit); exact Bound) Same eq_refl). }
    cbn [scan]. rewrite Hit,!andb_true_iff. split; [split; [split|]|].
    + now apply Z.ltb_lt.
    + destruct r; [rewrite (Pin (Prev eq_refl)),Z.eqb_refl|]; reflexivity.
    + destruct l as [sym| |op s args|]; try reflexivity.
      * apply Z.eqb_eq. rewrite <- At,(labels _ _ Fit _ _ Line),<- Eq. unfold offset. now rewrite head_at,Rest.
      * assert (Run : skips code q p) by (apply Route; now exists op,s,args).
        apply andb_true_iff. rewrite !Z.leb_le. split; [now apply Low|destruct Run; lia].
    + replace (Z.of_nat p + 1) with (Z.of_nat (S p)) by lia.
      apply (IH zs (S p)); [exact Tail|exact Rest|lia|exact (advance _ _ _ _ Line Low)|].
      intro A. exists p,l. exact (conj eq_refl (conj Line A)).
Qed.

(** Changing the resume bits cannot repair a conflict in the offsets.
    Conversely, when any choice works, the priority rule works. *)
Lemma same_offsets code xs ys : List.length ys = List.length xs ->
  (forall p, offset ys p = offset xs p) -> fits code ys -> fits code xs.
Proof.
  intros Len Eq Fit. constructor.
  - now rewrite <- Len,(size _ _ Fit).
  - exact (successor _ _ Fit).
  - intros p B. rewrite <- Eq. exact (small _ _ Fit p B).
  - intros p a E. rewrite <- !Eq. exact (labels _ _ Fit p a E).
  - intros p q P Q. rewrite <- !Eq. exact (pins _ _ Fit p q P Q).
  - intros p q P Q. rewrite <- !Eq. exact (instructions _ _ Fit p q P Q).
  - intros p q P Q. rewrite <- !Eq. exact (path _ _ Fit p q P Q).
Qed.

Theorem criterion code xs : checked code (points code xs) = true <-> fits code xs.
Proof.
  split; [|apply sufficient]. intro Ok. destruct (positions (choose code xs) xs O) as [Len Eq].
  exact (same_offsets _ _ _ Len Eq (necessary _ _ Ok)).
Qed.

(** A successful encoding rules out duplicate labels. Each address
    that the listing takes therefore pins the same successor in the
    machine model as in the loader's table. *)
Local Lemma forced {rt code} (a : addresses rt code) p :
  Amd64Labels.unique_labels code = true -> pin code p -> (p < List.length code)%nat ->
  line_at a (address_of a p) = Some p.
Proof.
  intros Unique (k & l & -> & At & Mark) B.
  destruct l as [[|s]| |op suf args|]; try discriminate.
  - destruct (nth_error_split _ _ At) as (pre & post & Code & Len).
    apply (enters_at _ _ a s); [rewrite <- Len; now apply (Amd64ProcedureLoop.label_pc_at _ _ _ post)|exact B|exact Mark].
  - cbn [anchor] in Mark.
    repeat match type of Mark with context [match ?v with _ => _ end] => destruct v; try discriminate end.
    exact (returns_to _ _ a k suf args At B).
Qed.

(** The machine model allows a call at the very end of a file to
    have no return line. The loader requires a successor and uses
    one small offset per line. Under these format restrictions, the
    table accepts exactly the layouts the machine model can use. *)
Theorem layout code xs pad obj base rt :
  Encode.encode_lines pad code = inl obj -> 0 <= base < 2^48 ->
  List.length code = List.length xs ->
  (forall p, pin code p -> (p < List.length code)%nat) ->
  (forall p, (p < List.length code)%nat -> offset xs p < 2^48) ->
  (forall s p, Amd64ProcedureLoop.label_pc code s = Some p ->
    Amd64Flow.symbol_address rt s = Some (base + offset xs p)) ->
  (checked code (points code xs) = true <->
   exists a : addresses rt code, assembled a /\ forall p, address_of a p = base + offset xs p).
Proof.
  intros Enc Base Len Next Small Linked. split.
  - intro Ok. pose proof (proj2 (positions (choose code xs) xs O)) as Eq. fold (points code xs) in Eq.
    assert (Link : forall s p, Amd64ProcedureLoop.label_pc code s = Some p ->
      Amd64Flow.symbol_address rt s = Some (base + offset (points code xs) p)).
    { intros s p At. rewrite Eq. now apply Linked. }
    exists (ImageLines.build _ _ Ok base Base rt (fun _ => None) (fun _ _ H => ltac:(discriminate)) Link).
    split; [apply ImageLines.faithful|]. intro p.
    change (base + offset (points code xs) p = base + offset xs p). now rewrite Eq.
  - intros (a & Real & At). apply sufficient.
    pose proof (Amd64EncodeLabels.encode_lines_unique _ _ _ Enc) as Unique.
    assert (Hit : forall p, pin code p -> line_at a (address_of a p) = Some p)
      by (intros p P; exact (forced a p Unique P (Next p P))).
    assert (Run : forall p, executes code p -> exists r, line_at a (address_of a p) = Some r /\ skips code r p).
    { intros p X. assert (B : (p < List.length code)%nat).
      { apply nth_error_Some. destruct X as (op & s & args & E). congruence. }
      destruct (covers _ _ a p B) as (r & H & S). exists r. split; [exact H|now apply S]. }
    constructor; [exact Len|exact Next|exact Small| | | |].
    + intros p l L. specialize (Real p l L). rewrite !At in Real. lia.
    + intros p q P Q E. apply (anchored_unique a _ _ (Hit p P) (Hit q Q)). now rewrite !At,E.
    + intros p q P Q E. destruct (Run p P) as (r & H & A), (Run q Q) as (t & I & B).
      rewrite !At in H,I. rewrite E,I in H. injection H as ->. apply Nat.le_antisymm; eapply first; eassumption.
    + intros p q P Q E. destruct (Run q Q) as (r & H & A). specialize (Hit p P).
      rewrite !At in H,Hit. rewrite <- E,Hit in H. now injection H as <-.
Qed.

(** The loader need not guess which lines to mark. If any marking of
    these offsets passes the first image check, our choice passes too.
    A symbol still names the same byte even when we change the line
    that the machine selects at that byte. *)
Theorem complete table base source listing offsets count :
  ImageBuild.check table base source listing (fun i => points (listing i) (offsets i)) count = true <->
  exists rows, ImageBuild.check table base source listing rows count = true /\
    forall i, (i < count)%nat -> List.length (rows i) = List.length (offsets i) /\
      forall n, offset (rows i) n = offset (offsets i) n.
Proof.
  split.
  - intro Pass. eexists. split; [exact Pass|]. intros i _. apply positions.
  - intros [rows [Pass Same]]. unfold ImageBuild.check in *.
    rewrite andb_true_iff,forallb_forall in Pass |- *. destruct Pass as [Base Files].
    split; [exact Base|]. intros i I. specialize (Files i I). apply in_seq in I as [_ I].
    destruct (Same i I) as [Len Eq]. unfold ImageBuild.check_file in Files |- *.
    rewrite !andb_true_iff in Files |- *. destruct Files as [[[Replay Lines] Symbols] Env].
    split; [split; [split; [exact Replay|]|]|exact Env].
    + apply sufficient. exact (same_offsets _ _ _ Len Eq (necessary _ _ Lines)).
    + rewrite forallb_forall in Symbols |- *. intros l InLine. specialize (Symbols l InLine).
      unfold ImageBuild.local in *. destruct l as [[|s]| | |]; try reflexivity.
      destruct (Amd64ProcedureLoop.label_pc (listing i) s), (ImageEnvironment.symbol table i s); try discriminate.
      unfold points. rewrite (proj2 (positions (choose (listing i) (offsets i)) (offsets i) O)), <- Eq. exact Symbols.
Qed.

(** A run of symbolic labels occupies no bytes. If two different
    resume lines in that run are mandatory, no placement can work. *)
Theorem conflict code p q : pin code p -> pin code q -> p <> q -> skips code p q ->
  forall xs, checked code xs = false.
Proof.
  intros P Q Ne [Le Run] xs. destruct (checked code xs) eqn:Ok; [|reflexivity].
  pose proof (necessary _ _ Ok) as Fit. exfalso. apply Ne. apply (pins _ _ Fit _ _ P Q).
  clear Q Ne Ok. induction q as [|q IH]; [assert (p = O) by lia; now subst p|].
  destruct (Nat.eq_dec p (S q)) as [->|N]; [reflexivity|].
  destruct (Run q ltac:(lia)) as [s At]. rewrite <- (labels _ _ Fit _ _ At).
  apply IH; [lia|intros k K; apply Run; lia].
Qed.

Local Definition aliases := [Dir (DGlobl (LSym "a")); Dir (DGlobl (LSym "b"));
  Label (LSym "a"); Label (LSym "b"); Ins "ret" None []].

Example encoded_aliases : Amd64Labels.unique_labels aliases = true /\
  (exists obj, Encode.encode_lines false aliases = inl obj /\
    In (Encode.mkosym "a" 1 0 0 (Some ".text") 0 0) (Encode.ob_syms obj) /\
    In (Encode.mkosym "b" 1 0 0 (Some ".text") 0 0) (Encode.ob_syms obj)) /\
  forall xs, checked aliases xs = false.
Proof.
  split; [reflexivity|]. split.
  - vm_compute. eexists. split; [reflexivity|]. intuition congruence.
  - apply (conflict aliases 3%nat 4%nat); try discriminate.
    + apply pin_spec. reflexivity.
    + apply pin_spec. reflexivity.
    + split; [lia|]. intros k K. replace k with 3%nat by lia. now exists "b".
Qed.

Example one_entry : let code := [Dir (DGlobl (LSym "a")); Label (LSym "a");
  Label (LSym "b"); Ins "ret" None []] in
  let xs := points code (repeat (16%positive,false) 4) in
  checked code xs = true /\ lookup xs 16 = Some 2%nat.
Proof. vm_compute. now split. Qed.

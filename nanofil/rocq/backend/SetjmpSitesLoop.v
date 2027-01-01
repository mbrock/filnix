(** SetjmpSites.v assumes that the runtime finds its buffers through the
    thread's list of frames. We ask two questions about this assumption. Can
    a runtime meet it together with the contract of SetjmpContract.v? And
    would the contract alone have been enough?

    We answer both with the small runtime of SetjmpLoop.v and two
    descriptions of its buffers. Both look for a buffer in the same hidden
    cells. The first, [chained], also asks that the frame is on the list. It
    meets the contract and the new law. The second, [sticky], forgets to ask.
    It meets the contract and every other law, and it still counts a buffer
    as registered after the function that owns it has returned. So the
    contract alone says nothing about a return. *)
From Stdlib Require Import List String ZArith Bool Lia Sorting.Sorted.
From Nanofil Require Import Term Syntax Values Memory Semantics Jumps.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine SetjmpContract SetjmpLoop SetjmpSites.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Changing only the registry

    The two worlds share everything with [loop_world] except the registry. We
    first show that the contract survives such a change, if the two
    registries agree at the machines before and after each buffer call. *)
Definition swap w Rg := World (base w) (lending w) Rg (building w) (protected w) (creating w) (capturing w)
  (transferring w) (thread_field w) (private_at w) (private_buffer w).

Section Swap.
Variables (w : world) (Rg : machine -> destination -> Prop).
Let w' := swap w Rg.
Definition same_at v := forall z, Rg v z <-> registered w v z.
Lemma swap_pinned v z : same_at v -> pinned w' v z <-> pinned w v z.
Proof. intro S. unfold pinned. change (registered w' v z) with (Rg v z). now rewrite (S z). Qed.
Lemma swap_grant v L m z : same_at v -> grant_at w v L m z -> grant_at w' v L m z.
Proof.
  intros S [(A & B & C & D)|(y & Y & Rest)]; [left|right; exists y; split; [exact (proj2 (S y) Y)|exact Rest]].
  split; [exact A|]. split; [exact B|]. split; [exact C|]. intros y Y. exact (D y (proj1 (S y) Y)).
Qed.
Lemma swap_create v t L m z : same_at v -> same_at t -> create_reply w v t L m z -> create_reply w' v t L m z.
Proof.
  intros Sv St ((G & Ax & Cv & Dr & Law & Others & Keep & Fr & Rest) & Kept & New). split; [|split; [exact Kept|]].
  - split; [exact (swap_grant _ _ _ _ Sv G)|]. split; [exact Ax|]. split; [exact Cv|]. split; [exact Dr|]. split; [exact Law|].
    split. { intros y N. change (Rg t y <-> Rg v y). rewrite (St y),(Sv y). exact (Others y N). }
    split. { intros y P N. exact (Keep y (proj1 (swap_pinned v y Sv) P) N). }
    split; [intros y Y; exact (Fr y (proj1 (St y) Y))|exact Rest].
  - intro E. destruct (New E) as [(A & B & C) D]. split; [|exact D]. split; [exact A|]. split; [|exact C].
    intros y x Y. exact (B y x (proj1 (Sv y) Y)).
Qed.
Lemma swap_capture v t z : same_at v -> same_at t -> capture_reply w v t z -> capture_reply w' v t z.
Proof.
  intros Sv St (A & B & C & P & Reg & Keep & Heap). split; [exact A|]. split; [exact B|]. split; [exact C|].
  split; [exact (proj2 (swap_pinned t z St) P)|].
  split. { intro y. change (Rg t y <-> y = z \/ (Rg v y /\ slot y <> slot z)). rewrite (St y),(Sv y). exact (Reg y). }
  split; [|exact Heap]. intros y Py N. exact (Keep y (proj1 (swap_pinned v y Sv) Py) N).
Qed.
Lemma swap_jump v t z n : same_at v -> same_at t -> jump_reply w v t z n -> jump_reply w' v t z n.
Proof.
  intros Sv St (P & A & B & C & D & E & F & G & Law & Trim & Keep & Heap). split; [exact (proj2 (swap_pinned t z St) P)|].
  do 7 (split; [assumption|]). split; [exact Law|].
  split. { intro y. change (Rg t y <-> Rg v y /\ saved_regs z RSP <= saved_regs y RSP). rewrite (St y),(Sv y). exact (Trim y). }
  split; [|exact Heap]. intros y Y. exact (Keep y (proj1 (St y) Y)).
Qed.
Lemma swap_resolve v b z : same_at v -> resolve w' v b z <-> resolve w v b z.
Proof. intro S. unfold resolve. change (registered w' v z) with (Rg v z). now rewrite (S z). Qed.
Lemma swap_bad v r : same_at v -> diagnosis w v r -> diagnosis w' v r.
Proof.
  intros S [A|(A & N & B)]; [now left|right]. split; [exact A|]. split; [|exact B]. intros z Z. exact (N z (proj1 (swap_resolve v _ z S) Z)).
Qed.
Lemma swap_shallow v : same_at v -> too_shallow w v -> too_shallow w' v.
Proof. intros S (A & z & Z & Low). split; [exact A|]. exists z. split; [exact (proj2 (swap_resolve v _ z S) Z)|exact Low]. Qed.
Lemma swap_transfer h v : same_at v -> (forall k t, resumes h jump v k t -> same_at t) -> transfer_reply w h v -> transfer_reply w' h v.
Proof.
  intros S After [B [(A & r & D)|[(A & L)|(A & z & t & Z & Deep & Go & J)]]]; (split; [exact B|]).
  - left. split; [exact A|]. exists r. exact (swap_bad _ _ S D).
  - right. left. split; [exact A|exact (swap_shallow _ S L)].
  - right. right. split; [exact A|]. exists z,t. split; [exact (proj2 (swap_resolve v _ z S) Z)|]. split; [exact Deep|]. split; [exact Go|].
    exact (swap_jump _ _ _ _ S (After _ _ Go) J).
Qed.
End Swap.

Lemma swap_capture_input w Rg v z : same_at w Rg v -> capture_input (swap w Rg) v z <-> capture_input w v z.
Proof.
  intro S. split; intros (A & B & C & D & E & F); (split; [exact A|]; split; [exact B|]; split; [exact C|]; split; [exact D|]; split; [exact E|]);
    intros y Y; exact (F y (proj1 (S y) Y)) || exact (F y (proj2 (S y) Y)).
Qed.
Lemma swap_create_input w Rg v z : same_at w Rg v -> create_input w v z -> create_input (swap w Rg) v z.
Proof.
  intros S (A & B & C & D & E).
  assert (Wr : forall x, create_writes (swap w Rg) v z x -> create_writes w v z x).
  { intros x [X|[X|(y & Y & Rest)]]; [now left|right; now left|right; right; exists y; split; [exact (proj1 (S y) Y)|exact Rest]]. }
  split; [exact A|]. split; [exact B|]. split.
  { destruct C as [C|(y & Y & Rest)]; [now left|right]. exists y. split; [exact (proj2 (S y) Y)|exact Rest]. }
  split; [intros x X W; exact (D x X (Wr x W))|]. intros y Y N x X W. exact (E y (proj1 (S y) Y) N x X (Wr x W)).
Qed.

(** ## Two ways to look for a buffer

    Both worlds check the words of the frame and of the buffer that the small
    runtime checks. They differ in what they ask about the list of frames.
    [spotted] asks nothing. [walked] asks that the owner is on the list, and
    that the list stays above address 16. The small allocator keeps a word at
    address 8, so a list down there would change under it. *)
Definition spot v i := ((rd v (block i+8) =? 896) && (rd v (home i) =? buf i) && (rd v (buf i) =? pc (dst i)) && holds v (decode v i))%bool.
Definition spotted v z := In z (map (decode v) (filter (spot v) indices)).
Definition walked v z := spotted v z /\ on_list v 128 (owner z) /\ grounded 16 v 128.
Definition sticky := swap loop_world spotted.
Definition chained := swap loop_world walked.

Lemma spotted_as v z : spotted v z <-> exists i, decode v i = z /\ spot v i = true.
Proof.
  unfold spotted. rewrite in_map_iff. split; intros (i & E & H); exists i; (split; [exact E|]).
  - now apply filter_In in H.
  - apply filter_In. split; [destruct i; cbn; tauto|exact H].
Qed.
Lemma member_as v z : registered loop_world v z <-> exists i, decode v i = z /\ spot v i = true /\ rd v 144 <= block i /\ 0 < rd v 144.
Proof.
  change (member v z <-> exists i, decode v i = z /\ spot v i = true /\ rd v 144 <= block i /\ 0 < rd v 144).
  unfold member,directory. rewrite in_map_iff. unfold spot. split.
  - intros (i & E & H). exists i. split; [exact E|]. apply filter_In in H as [_ H]. unfold live in H. rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt in H. rewrite !andb_true_iff. tauto.
  - intros (i & E & H & Lo & Up). exists i. split; [exact E|]. apply filter_In. split; [destruct i; cbn; tauto|].
    unfold live. rewrite !andb_true_iff in H. rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt. tauto.
Qed.
Lemma decoded_owner v i : owner (decode v i) = block i.
Proof. destruct i; cbn [decode]; try destruct (rd v (buf A+8) =? 96); reflexivity. Qed.

(** The words that matter lie above address 1000. *)
Lemma spotted_moves v t : (forall x, 1000 <= x -> rd t x = rd v x) -> forall z, spotted t z <-> spotted v z.
Proof.
  intros Same z.
  assert (Dec : forall i, decode t i = decode v i) by (intro i; destruct i; cbn [decode]; try reflexivity; now rewrite Same by (vm_compute; easy)).
  assert (Sp : forall i, spot t i = spot v i).
  { intro i. unfold spot. rewrite Dec. f_equal; [destruct i; repeat rewrite Same by (vm_compute; easy); reflexivity|].
    unfold holds. replace (map (fun n => rd t _) _) with (map (fun n => rd v (addr (ident (decode v i)) + 8 + 8*Z.of_nat n))
      (seq 0 (List.length (lowers (decode v i))))); [reflexivity|]. apply map_ext. intro n. symmetry. apply Same.
    assert (1000 <= addr (ident (decode v i))) by (destruct i; cbn [decode]; try destruct (rd v (buf A+8) =? 96); vm_compute; discriminate). lia. }
  rewrite !spotted_as. split; intros (i & E & H); exists i; [now rewrite <- Dec,<- Sp|now rewrite Dec,Sp].
Qed.
Lemma walked_moves v t : (forall x, 16 <= x -> rd t x = rd v x) -> forall z, walked v z -> walked t z.
Proof.
  intros Same z (S & L & G). split; [apply (spotted_moves v t); [intros; apply Same; lia|exact S]|].
  assert (M : forall q, on_list v 128 q <-> on_list t 128 q).
  { intro q. unfold on_list. rewrite (Same (top_word 128)) by (unfold top_word; lia). apply linked_moves. intros a A. specialize (G a A). split; apply Same; lia. }
  split; [now apply M|]. intros q Q. now apply G,M.
Qed.

(** The program in the fixture never leaves a frame. At each of its machines
    the two worlds therefore agree with [loop_world]. A single check
    establishes this by computation. *)
Definition tidy v := (((rd v 144 =? 3072) && (rd v 3072 =? 0)) || ((rd v 144 =? 2048) && (rd v 2048 =? 3072) && (rd v 3072 =? 0)))%bool.
Definition settled v := (tidy v && forallb (fun i => implb (spot v i) (rd v 144 <=? block i)) indices)%bool.
Lemma nowhere v q : ~ linked_from v 0 q.
Proof. intros [o C]. induction C; auto. Qed.
Lemma tidy_list v : tidy v = true -> 0 < rd v 144 /\ grounded 16 v 128 /\ forall i, on_list v 128 (block i) <-> rd v 144 <= block i.
Proof.
  unfold tidy. intro T. apply orb_prop in T as [T|T]; rewrite !andb_true_iff,!Z.eqb_eq in T.
  - destruct T as [Top End].
    assert (L : forall q, on_list v 128 q <-> q = 3072).
    { intro q. unfold on_list. change (top_word 128) with 144. rewrite Top,(linked_head v 3072) by lia. rewrite End. split; [intros [E|N]; [exact E|now apply nowhere in N]|now left]. }
    split; [lia|]. split; [intros q Q; apply L in Q; lia|]. intro i. rewrite L. destruct i; cbn [block]; lia.
  - destruct T as [[Top Mid] End].
    assert (L : forall q, on_list v 128 q <-> q = 2048 \/ q = 3072).
    { intro q. unfold on_list. change (top_word 128) with 144. rewrite Top,(linked_head v 2048) by lia. rewrite Mid,(linked_head v 3072) by lia. rewrite End.
      split; [intros [E|[E|N]]; [now left|now right|now apply nowhere in N]|tauto]. }
    split; [lia|]. split; [intros q Q; apply L in Q; lia|]. intro i. rewrite L. destruct i; cbn [block]; lia.
Qed.
Lemma settled_same v : settled v = true -> same_at loop_world spotted v /\ same_at loop_world walked v.
Proof.
  intro S. apply andb_prop in S as [T F]. destruct (tidy_list v T) as (Pos & High & List).
  assert (Top : forall i, spot v i = true -> rd v 144 <= block i).
  { intros i I. rewrite forallb_forall in F. specialize (F i ltac:(destruct i; cbn; tauto)). rewrite I in F. cbn [implb] in F. lia. }
  split; intro z; rewrite member_as; unfold walked; rewrite spotted_as; split.
  - intros (i & E & H). exists i. auto.
  - intros (i & E & H & _). now exists i.
  - intros ((i & E & H) & _). exists i. auto.
  - intros (i & E & H & Le & _). split; [now exists i|]. split; [|exact High]. rewrite <- E,decoded_owner. now apply List.
Qed.

Definition then_settled (o : option machine) := match o with Some t => settled t | None => true end.
Lemma makes_settled v L m z : makes v L m z -> settled v = true /\ then_settled (back strict remake v) = true.
Proof. intros [v' L' m' z' [i| | |]|]; [destruct i|..]; split; vm_compute; reflexivity. Qed.
Lemma captures_settled v z : captures v z -> settled v = true /\ then_settled (back strict native v) = true.
Proof. intros [i| |]; [destruct i|..]; split; vm_compute; reflexivity. Qed.
Lemma jumps_settled v : jumps v -> settled v = true /\ then_settled (option_map snd (F.helper_resume strict jump v)) = true.
Proof. intros [v' []|]; split; vm_compute; reflexivity. Qed.

(** ## Both worlds meet the contract *)
Lemma helper_bytes f v t : ~ buffer_call f -> back strict f v = Some t -> mapped t = mapped v /\ forall x, 16 <= x -> bytes t x = bytes v x.
Proof.
  intros No Call. rewrite (proj1 (strict_same f v No)) in Call. unfold back,R.arena_link,R.arena_runtime in Call. cbn [F.call_helper] in Call. unfold R.reserve in Call.
  repeat match type of Call with context [if ?b then _ else _] => destruct b eqn:? end; try discriminate; injection Call as <-;
    (split; [reflexivity|]); intros x X; try reflexivity; cbn [R.bump set_reg set_bytes bytes]; (destruct (Z.eqb_spec x 8); [lia|reflexivity]).
Qed.
Lemma spotted_candidate v z : spotted v z -> candidate v z.
Proof.
  intro S. apply spotted_as in S as (i & <- & I). unfold spot in I. rewrite !andb_true_iff in I. destruct I as [[[Origin _] _] _]. apply Z.eqb_eq in Origin.
  destruct i; cbn [decode]; try destruct (rd v (buf A+8) =? 96).
  all: split; [vm_compute; easy|exact Origin].
Qed.
Lemma swap_honest Rg : (forall v, settled v = true -> same_at loop_world Rg v) -> (forall v z, Rg v z -> candidate v z) ->
  (forall v t, (forall x, 16 <= x -> rd t x = rd v x) -> forall z, Rg v z -> Rg t z) -> honest (swap loop_world Rg) strict.
Proof.
  intros Same Cand Move. constructor.
  - exact loop_base.
  - intros f v t No V Call. destruct (helper_bytes f v t No Call) as [_ B].
    assert (Rd : forall x, 16 <= x -> rd t x = rd v x) by (intros x X; apply read_at_agree; intros; apply B; lia).
    destruct (keeps _ _ loop_honest f v t No V Call) as (_ & _ & Draft). split; [|split; [|exact Draft]].
    + intro z. split; apply Move; [intros x X; symmetry; now apply Rd|exact Rd].
    + intros z [Z Good]. exact (proj2 (Draft z (conj (Cand v z Z) Good))).
  - intros f v t No V Call z Reg x X. destruct (helper_bytes f v t No Call) as [_ B]. apply B.
    assert (C : candidate v z) by (destruct Reg as [H|[H _]]; [exact (Cand v z H)|exact H]). destruct C as [[_ [_ [Base _]]] _].
    change (buffer_area arena_words z x) in X. unfold buffer_area in X. lia.
  - intros v L m z C _. destruct (makes_settled v L m z C) as [Sv After]. destruct (remade v L m z C) as [[B [S|[S (y & Y & Out)]]]|(t & B & Reply)].
    + left. split; [exact B|now left].
    + left. split; [exact B|right]. split; [exact S|]. exists y. split; [exact (proj2 (Same v Sv y) Y)|exact Out].
    + right. exists t,z. split; [exact B|]. split; [apply same_refl|]. rewrite B in After.
      exact (swap_create _ _ _ _ _ _ _ (Same v Sv) (Same t After) Reply).
  - intros v z C I. destruct (captures_settled v z C) as [Sv After].
    destruct (initial _ _ loop_honest v z C (proj1 (swap_capture_input _ _ _ _ (Same v Sv)) I)) as (t & B & Reply).
    exists t. split; [exact B|]. rewrite B in After. exact (swap_capture _ _ _ _ _ (Same v Sv) (Same t After) Reply).
  - intros v T _. destruct (jumps_settled v T) as [Sv After]. apply swap_transfer; [exact (Same v Sv)| |exact (sent v T)].
    intros k t (_ & _ & Go). apply Same. rewrite Go in After. exact After.
Qed.
Theorem sticky_honest : honest sticky strict.
Proof.
  apply swap_honest; [intros v S; exact (proj1 (settled_same v S))|exact spotted_candidate|].
  intros v t Same z Z. apply (spotted_moves v t); [intros; apply Same; lia|exact Z].
Qed.
Theorem chained_honest : honest chained strict.
Proof.
  apply swap_honest; [intros v S; exact (proj2 (settled_same v S))|intros v z [S _]; now apply spotted_candidate|exact walked_moves].
Qed.

(** ## Both worlds meet the older laws *)
Lemma spotted_registry Rg : (forall v z, Rg v z -> spotted v z) -> registry_law (swap loop_world Rg).
Proof.
  intro Sub. constructor.
  - intros v y z Y Z Same. apply Sub,spotted_as in Y as (i & <- & _). apply Sub,spotted_as in Z as (j & <- & _).
    rewrite !decoded_slot in Same. now rewrite (home_one _ _ Same).
  - intros v z Z. apply Sub,spotted_as in Z as (i & <- & S). unfold spot in S. rewrite !andb_true_iff in S. rewrite decoded_slot,decoded_ident. lia.
  - intros v z Z. apply Sub,spotted_as in Z as (i & <- & S). apply andb_prop in S as [_ Held]. unfold holds in Held.
    destruct (list_eq_dec _ _ _) as [E|]; [exact E|discriminate Held].
Qed.
Theorem old_laws : registry_law sticky /\ grant_law sticky /\ footprint_law sticky /\
  registry_law chained /\ grant_law chained /\ footprint_law chained.
Proof.
  split; [apply spotted_registry; auto|]. split; [destruct loop_grants; constructor; assumption|]. split; [destruct loop_footprint; constructor; assumption|].
  split; [apply spotted_registry; intros v z [S _]; exact S|]. split; [destruct loop_grants; constructor; assumption|destruct loop_footprint; constructor; assumption].
Qed.
(** Only the second world meets the new law. *)
Theorem chained_lawful : chain_law chained 128 16.
Proof.
  constructor; [intros v z (_ & L & _); exact L|]. intros v t z Only Gv Gt Lv Lt.
  assert (S : spotted t z <-> spotted v z).
  { apply spotted_moves. intros x X. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Only. unfold top_word. lia. }
  change (walked v z <-> walked t z). unfold walked. tauto.
Qed.

(** ## Returning from the inner of two frames

    Two frames are active, and each has run two calls of [setjmp]. The four
    buffers stand in four hidden cells. The inner frame then returns. The only
    change to memory is the top word, which receives the outer frame's
    address. *)
Definition one := TAtom "one".
Definition two := TAtom "two".
Definition place_of i j := Place (block i) (block i - 64) (block i + 128) (fun d => if name_eqb d one then home i else home j)
  (fun d => if name_eqb d one then pc (dst i) else pc (dst j)) (fun d => d = one \/ d = two).
Definition outer := place_of A B.
Definition inner := place_of C D.
Definition entry i := Image (ident (dst i)) [] (Exec one [] JUnreachable).
Definition row_of i j : row := ([(one,entry i);(two,entry j)],place_of i j).
Definition full := complete D (complete C nested).
Definition left_inner := put64 full 144 3072.
Definition none (_ : destination) := False.

Lemma place_fits i j : (i,j) = (A,B) \/ (i,j) = (C,D) -> well_formed (place_of i j).
Proof.
  intros [E|E]; injection E as -> ->; (split; [vm_compute; discriminate|]; split; [vm_compute; reflexivity|]; split;
    [intros d [->| ->]; vm_compute; split; reflexivity|intros d e [->| ->] [->| ->] X; try reflexivity; vm_compute in X; discriminate]).
Qed.
Lemma row_fits i j : (i,j) = (A,B) \/ (i,j) = (C,D) -> good_row (row_of i j).
Proof.
  intro E. split; [exact (place_fits i j E)|]. intros d h [X|[X|[]]]; injection X as <- <-; (split; [cbn; tauto|]); [destruct i|destruct j]; vm_compute; reflexivity.
Qed.
(** The fixture has settled machines at both moments. *)
Lemma full_settled : settled full = true. Proof. vm_compute. reflexivity. Qed.
Lemma full_spots v : v = full \/ v = left_inner -> forall i, spot v i = true /\ decode v i = dst i.
Proof. intros [->| ->] i; destruct i; split; vm_compute; reflexivity. Qed.
Lemma entry_paired i j : (i,j) = (A,B) \/ (i,j) = (C,D) -> paired 128 (place_of i j) one (entry i) (dst i) /\ paired 128 (place_of i j) two (entry j) (dst j).
Proof. intros [E|E]; injection E as -> ->; split; repeat split; reflexivity. Qed.
Lemma dst_one i j : addr (ident (dst i)) = addr (ident (dst j)) -> dst i = dst j.
Proof. destruct i,j; intro E; try reflexivity; vm_compute in E; discriminate. Qed.

Lemma full_mirrors Rg : (forall z, Rg full z <-> exists i, dst i = z) -> mirrors (swap loop_world Rg) 128 none [row_of C D;row_of A B] full.
Proof.
  intro All. constructor.
  - repeat constructor. vm_compute. discriminate.
  - constructor; [apply row_fits; auto|constructor; [apply row_fits; auto|constructor]].
  - intros z r [].
  - intros z [].
  - intros a p d h R I. cbn [In] in R.
    destruct R as [R|[R|[]]]; injection R as <- <-; destruct I as [I|[I|[]]]; injection I as <- <-;
      [exists (dst C)|exists (dst D)|exists (dst A)|exists (dst B)]; (split; [apply All; eexists; reflexivity|]); first [apply entry_paired; auto|apply entry_paired; auto].
  - intros z Z. apply All in Z as [i <-]. right.
    destruct i; [exists [(one,entry A);(two,entry B)],(place_of A B),one,(entry A)|exists [(one,entry A);(two,entry B)],(place_of A B),two,(entry B)|
      exists [(one,entry C);(two,entry D)],(place_of C D),one,(entry C)|exists [(one,entry C);(two,entry D)],(place_of C D),two,(entry D)];
      (split; [cbn; tauto|]; split; [cbn; tauto|]); apply entry_paired; auto.
  - intros y z Y Z E. apply All in Y as [i <-], Z as [j <-]. now apply dst_one.
Qed.
Lemma spotted_full v : v = full \/ v = left_inner -> forall z, spotted v z <-> exists i, dst i = z.
Proof.
  intros V z. rewrite spotted_as. split; intros (i & E); exists i; destruct (full_spots v V i) as [S D0]; [rewrite <- D0; tauto|now rewrite D0].
Qed.
Lemma sticky_full : mirrors sticky 128 none [row_of C D;row_of A B] full.
Proof. apply full_mirrors. apply spotted_full. now left. Qed.
Lemma chained_full : mirrors chained 128 none [row_of C D;row_of A B] full.
Proof.
  apply full_mirrors. intro z. rewrite <- (spotted_full full (or_introl eq_refl)). destruct (settled_same _ full_settled) as [S W]. rewrite (S z),(W z). reflexivity.
Qed.

(** The general theorem applies. The two buffers of the outer frame stay and
    the match holds for the caller. *)
Theorem inner_returns : mirrors chained 128 none [row_of C D;row_of A B] full /\
  departed chained full left_inner inner /\ mirrors chained 128 none [row_of A B] left_inner /\
  registered chained left_inner (dst A) /\ registered chained left_inner (dst B) /\
  ~ registered chained left_inner (dst C) /\ ~ registered chained left_inner (dst D).
Proof.
  split; [exact chained_full|].
  assert (Gone : departed chained full left_inner inner).
  { eapply (unlinked_departs chained 128 16); [exact chained_lawful|vm_compute; discriminate|vm_compute; discriminate|vm_compute; reflexivity|vm_compute; reflexivity| |].
    - intros x X. apply write_bytes_outside. exact X.
    - intros q Q. change (linked_from full (rd full 2048) q) in Q. replace (rd full 2048) with 3072 in Q by (vm_compute; reflexivity).
      apply linked_head in Q; [|discriminate]. destruct Q as [->|Q]; [vm_compute; split; [reflexivity|right; discriminate]|].
      replace (rd full 3072) with 0 in Q by (vm_compute; reflexivity). contradiction (nowhere _ _ Q). }
  split; [exact Gone|]. pose proof (mirrors_return _ _ _ _ _ _ _ _ Gone chained_full) as M. split; [exact M|].
  destruct (entry_paired A B ltac:(auto)) as [PA PB].
  assert (At : forall i, registered chained full (dst i)).
  { intro i. destruct (settled_same _ full_settled) as [S W]. exact (proj2 (W (dst i)) (proj1 (S (dst i)) (proj2 (spotted_full full (or_introl eq_refl) (dst i)) (ex_intro _ i eq_refl)))). }
  assert (NA : owner (dst A) <> at_frame inner) by (vm_compute; discriminate).
  assert (NB : owner (dst B) <> at_frame inner) by (vm_compute; discriminate).
  pose proof (proj2 (Gone (dst A)) (conj (At A) NA)) as GA. pose proof (proj2 (Gone (dst B)) (conj (At B) NB)) as GB.
  split; [exact GA|]. split; [exact GB|].
  split; intro Z; [pose proof (proj2 (proj1 (Gone (dst C)) Z)) as Ne|pose proof (proj2 (proj1 (Gone (dst D)) Z)) as Ne]; apply Ne; reflexivity.
Qed.

(** ## The contract alone is not enough

    The second world meets the contract and the three older laws, and its
    records match before the return. After the return it still registers a
    buffer of the frame that is gone. So [departed] does not follow from the
    contract, and the promise about the list of frames is needed. *)
Theorem contract_forgets_returns : honest sticky strict /\ registry_law sticky /\ grant_law sticky /\ footprint_law sticky /\
  mirrors sticky 128 none [row_of C D;row_of A B] full /\
  registered sticky left_inner (dst C) /\ owner (dst C) = at_frame inner /\ ~ on_list left_inner 128 (at_frame inner) /\
  ~ departed sticky full left_inner inner /\ ~ mirrors sticky 128 none [row_of A B] left_inner /\
  forall ground, ~ chain_law sticky 128 ground.
Proof.
  destruct old_laws as (L1 & L2 & L3 & _). split; [exact sticky_honest|]. do 3 (split; [assumption|]). split; [exact sticky_full|].
  assert (Still : registered sticky left_inner (dst C)) by exact (proj2 (spotted_full left_inner (or_intror eq_refl) (dst C)) (ex_intro _ C eq_refl)).
  assert (Off : ~ on_list left_inner 128 (at_frame inner)).
  { intro Q. unfold on_list in Q. replace (rd left_inner (top_word 128)) with 3072 in Q by (vm_compute; reflexivity).
    apply linked_head in Q; [|discriminate]. destruct Q as [Q|Q]; [vm_compute in Q; discriminate|].
    replace (rd left_inner 3072) with 0 in Q by (vm_compute; reflexivity). contradiction (nowhere _ _ Q). }
  split; [exact Still|]. split; [reflexivity|]. split; [exact Off|].
  split; [intro G; apply (proj2 (proj1 (G (dst C)) Still)); reflexivity|]. split.
  - intro M. destruct (known _ _ _ _ _ M _ Still) as [[]|(a & p & d & h & [R|[]] & _ & Q)]. injection R as <- <-.
    destruct Q as (_ & _ & Ow & _). vm_compute in Ow. discriminate.
  - intros ground G. apply Off. exact (listed_owner _ _ _ G _ _ Still).
Qed.

(** ## The same call twice, and then the return

    We take the loop of SetjmpLoop.v. It reaches its [setjmp], calls two
    helpers, reaches the same [setjmp] again and returns. The registry has
    one buffer for the call at each moment, and none at the end. *)
Definition loop_done := put64 second 144 0.
Lemma chained_at v : settled v = true -> same_at loop_world walked v.
Proof. intro S. exact (proj2 (settled_same v S)). Qed.
Ltac on_loop := match goal with |- same_at _ _ _ => apply chained_at; vm_compute; reflexivity end.
Lemma move_same Rg v t : same_at loop_world Rg v -> same_at loop_world Rg t -> preserved loop_world v t -> preserved (swap loop_world Rg) v t.
Proof. intros Sv St P y. change (Rg t y <-> Rg v y). rewrite (St y),(Sv y). exact (P y). Qed.
Lemma one_visit v u pre t z L m c : same_at loop_world walked v -> same_at loop_world walked c ->
  same_at loop_world walked u -> same_at loop_world walked pre ->
  resaved loop_world (slot z) v c -> creating loop_world c L m z -> create_input loop_world c z -> back strict remake c = Some u ->
  (forall y, slot y <> slot z -> (registered loop_world pre y <-> registered loop_world u y)) ->
  capturing loop_world pre z -> capture_input loop_world pre z -> back strict native pre = Some t ->
  visit chained v pre t z L m.
Proof.
  intros Sv Sc Su Sp (Off & Back & On) Cr In1 B1 Mid Ca In2 B2. exists c,u. split; [|split; [|split]].
  - split; [|split].
    + intros y N. change (walked c y <-> walked v y). rewrite (Sc y),(Sv y). exact (Off y N).
    + intros y Y At. destruct (Back y (proj1 (Sc y) Y) At) as (o & O & Same). exists o. split; [exact (proj2 (Sv o) O)|exact Same].
    + intros o O At. destruct (On o (proj1 (Sv o) O) At) as (y & Y & Same). exists y. split; [exact (proj2 (Sc y) Y)|exact Same].
  - destruct (remade c L m z Cr) as [[No _]|(u' & B & Reply)]; [congruence|]. assert (u' = u) by congruence. subst u'.
    apply (created _ _ _ _ _ z z (same_refl z)); [exact (swap_create_input _ _ _ _ Sc In1)|exact (swap_create _ _ _ _ _ _ _ Sc Su Reply)].
  - intros y N. change (walked pre y <-> walked u y). rewrite (Sp y),(Su y). exact (Mid y N).
  - apply captured_by; [exact (proj2 (swap_capture_input _ _ _ _ Sp) In2)|].
    destruct (initial _ _ chained_honest pre z Ca (proj2 (swap_capture_input _ _ _ _ Sp) In2)) as (t' & B & Reply).
    assert (t' = t) by congruence. subst t'. exact Reply.
Qed.
Definition once := Place 3072 3008 3200 (fun _ => home A) (fun _ => pc (dst A)) (fun d => d = one).
Lemma first_visit : visit chained first_ask first_native loop_save (dst A) Examples.none first_store.
Proof.
  destruct first_create as [C1 I1], first_captures as [C2 I2].
  apply (one_visit first_ask first_made first_native loop_save (dst A) _ _ first_ask); try on_loop.
  - apply preserved_resaved. intro y. reflexivity.
  - exact (old_make _ _ _ _ C1).
  - exact (proj1 (kept_inputs _ _) I1).
  - apply makes_at; [vm_compute; reflexivity|reflexivity].
  - intros y _. change (registered atlas first_native y <-> registered atlas first_made y). unfold first_native,first_made,first_ask. listing. reflexivity.
  - exact C2.
  - exact (proj2 (kept_inputs _ _) I2).
  - reflexivity.
Qed.
Lemma second_visit : visit chained poll_input second_stage second newer Examples.none second_store.
Proof.
  destruct second_create as [C1 I1], second_capture as [C2 I2].
  apply (one_visit poll_input pending_save second_stage second newer _ _ revisit); try on_loop.
  - apply preserved_resaved. exact copy_keeps.
  - exact (old_make _ _ _ _ C1).
  - exact (proj1 (kept_inputs _ _) I1).
  - apply makes_at; [vm_compute; reflexivity|reflexivity].
  - intros y _. change (registered atlas second_stage y <-> registered atlas pending_save y). listing. reflexivity.
  - exact C2.
  - exact (proj2 (kept_inputs _ _) I2).
  - reflexivity.
Qed.
Lemma before_loop : mirrors chained 128 none [([],once)] first_ask.
Proof.
  assert (Empty : forall z, ~ registered chained first_ask z).
  { assert (S : same_at loop_world walked first_ask) by on_loop. intros z Z. exact (none_yet z (proj1 (S z) Z)). }
  constructor.
  - repeat constructor.
  - constructor; [|constructor]. split; [|intros d h []]. split; [vm_compute; discriminate|]. split; [vm_compute; reflexivity|].
    split; [intros d ->; vm_compute; split; reflexivity|intros d e -> -> _; reflexivity].
  - intros z r [].
  - intros z [].
  - intros a p d h [R|[]] I. injection R as <- <-. contradiction.
  - intros z Z. contradiction (Empty z Z).
  - intros y z Y. contradiction (Empty y Y).
Qed.
Theorem loop_returns : mirrors chained 128 none [([],once)] first_ask /\
  visit chained first_ask first_native loop_save (dst A) Examples.none first_store /\ preserved chained loop_save poll_input /\
  visit chained poll_input second_stage second newer Examples.none second_store /\ departed chained second loop_done once /\
  ident newer = ident (dst A) /\ payload newer <> payload (dst A) /\
  (forall y, registered chained second y /\ slot y = home A <-> y = newer) /\
  mirrors chained 128 none [] loop_done /\ forall y, ~ registered chained loop_done y.
Proof.
  assert (Quiet : preserved chained loop_save poll_input).
  { apply move_same; [on_loop..|]. change (preserved atlas loop_save poll_input). intro y. listing. reflexivity. }
  assert (Gone : departed chained second loop_done once).
  { eapply (unlinked_departs chained 128 16); [exact chained_lawful|vm_compute; discriminate|vm_compute; discriminate|vm_compute; reflexivity|vm_compute; reflexivity| |].
    - intros x X. apply write_bytes_outside. exact X.
    - intros q Q. change (linked_from second (rd second 3072) q) in Q. replace (rd second 3072) with 0 in Q by (vm_compute; reflexivity). contradiction (nowhere _ _ Q). }
  destruct old_laws as (_ & _ & _ & Law & _).
  destruct (twice_then_return chained 128 none [] once [] one _ _ _ _ _ _ _ _ _ _ _ _ loop_done Law before_loop eq_refl
    first_visit ltac:(repeat split; reflexivity) Quiet second_visit ltac:(repeat split; reflexivity) Gone) as (Id & Only & M & _).
  split; [exact before_loop|]. split; [exact first_visit|]. split; [exact Quiet|]. split; [exact second_visit|]. split; [exact Gone|].
  split; [exact Id|]. split; [discriminate|]. split; [exact Only|]. split; [exact M|].
  intros y Y. destruct (known _ _ _ _ _ M y Y) as [[]|(a & p & d & h & [] & _)].
Qed.

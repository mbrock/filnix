(** A pointer load can put a freed object's address back in a register.
    If the collector left the original [[lower]] in the [[aux]] array,
    the next check will read that object's header. We show that we can
    retain the header without claiming any space for a payload. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks
  Amd64Aux Amd64Published Amd64NativeHeap Amd64Procedure Located SelectHeap SelectRep
  SelectFootprint SelectRuntime SelectRetained SelectScalar Amd64PointerCheck.
Local Open Scope Z_scope.

Section Keep.
Context (w : world) (s : machine) (K : SelectFootprint.tracked) (m : mem) (ro : oid -> bool)
  (arrays : oid -> Z) (v : machine) (b : oid) (obj : region).
Hypothesis Heap : private_heap s K m ro arrays v.
Hypothesis Apart : protected_apart w s K m arrays v.
Hypothesis Rules : shadow_rules w s K m arrays v.
Hypothesis Found : object_region b (m_regions m) = Some obj.
Hypothesis End : r_end obj = addr b.
Hypothesis Ref : shadow_ref K m arrays v (addr b) (object_cap b (ro b)).
Hypothesis Header : header_at (set_reg S64 RCX (addr b) v) (addr b) obj (ro b).
Let More := grow K b.
Let arr := arrays_of v.
Let H := Heap v eq_refl (fun _ _ => conj eq_refl eq_refl).

Lemma header_separate x d other : addr b-16 <= x < addr b -> K d ->
  object_region d (m_regions m) = Some other ->
  (b <> d -> x < addr d-16 \/ Z.max (addr d) (r_end other) <= x) /\ ~ in_array arrays d other x.
Proof.
  intros Range D Region.
  pose proof (proj2 (proj1 Rules _ _ _ Ref) eq_refl) as (_ & _ & _ & _ & Unique & _).
  destruct Ref as (p & r & a & P & R & Pos & NZ & Read & Cap).
  assert (Outside : ~ K b -> (x < addr d-16 \/ Z.max (addr d) (r_end other) <= x) /\ ~ in_array arrays d other x).
  { intro Out. enough (W : protected_word w s K m arrays v x) by (specialize (Apart x W d other D Region); tauto).
    eapply (protect_shadow _ _ _ _ _ _ _ v p r a (addr b)); try eassumption; [intros; now split|symmetry; assumption|].
    intros (i & r2 & E & D2 & R2). apply Out. now rewrite <- (Unique i r2 D2 R2 E). }
  split.
  - intro Ne. assert (Sep : K b -> x < addr d-16 \/ Z.max (addr d) (r_end other) <= x).
    { intro B. pose proof (disjoint_on _ _ _ _ _ H _ _ _ _ B D Found Region Ne). lia. }
    destruct (Z_lt_ge_dec x (addr d-16)); [now left|]. destruct (Z_le_gt_dec (Z.max (addr d) (r_end other)) x); [now right|].
    assert (N : ~ K b) by (intro B; specialize (Sep B); lia). specialize (Outside N). lia.
  - intro In. enough (~ K b) as N by exact (proj2 (Outside N) In). intro B.
    destruct (space_on _ _ _ _ _ H _ _ D Region x In _ _ B Found). lia.
Qed.

Lemma grown_heap : r_life obj = Freed -> private_heap s More m ro arr v.
Proof.
  intros Dead t Map Change. pose proof (Heap _ Map Change) as T.
  pose proof (proj2 (proj1 Rules _ _ _ Ref) eq_refl) as (Access & Fixed & _).
  assert (Read : forall z x, addr b-16 <= x -> x + Z.of_nat (size_bytes z) <= addr b ->
    read_at z (bytes t) x = read_at z (bytes v) x).
  { intros z x Low High. apply read_at_agree. intros i R. apply Change. intro Bad.
    apply (Fixed (x+i) ltac:(lia)). apply protect_reserved. unfold reserved,cc,cc_at in *. lia. }
  assert (Old : forall d r, K d -> object_region d (m_regions m) = Some r -> arr d = arrays d).
  { intros d r D F. exact (proj2 (array_on _ _ _ _ _ H d r D F)). }
  constructor.
  - intros d r [D| ->] F; [exact (headers_on _ _ _ _ _ T d r D F)|].
    replace r with obj by congruence. destruct Header. constructor; try assumption;
      unfold accessible in *; cbn [bytes mapped set_reg] in *; rewrite ?Map,?Read by (cbn; lia); assumption.
  - assert (Sep : forall d r, K d -> object_region d (m_regions m) = Some r -> b <> d ->
      addr b <= addr d-16 \/ Z.max (addr d) (r_end r) <= addr b-16).
    { intros d r D F Ne. destruct (Z_le_gt_dec (addr b) (addr d-16)); [now left|].
      pose proof (proj1 (header_separate (Z.max (addr b-16) (addr d-16)) d r ltac:(lia) D F) Ne). lia. }
    intros d r e q [D| ->] [E| ->] F G Ne.
    + eapply disjoint_on; eassumption.
    + replace q with obj by congruence. specialize (Sep _ _ D F ltac:(congruence)). lia.
    + replace r with obj by congruence. specialize (Sep _ _ E G Ne). lia.
    + contradiction.
  - intros d r [D| ->] F x R; [eapply payload_on; eassumption|replace r with obj in R by congruence; lia].
  - intros d r [D| ->] F x R; [eapply mapped_on; eassumption|replace r with obj in R by congruence; lia].
  - intros d r [D| ->] F.
    + rewrite (Old _ _ D F). exact (array_on _ _ _ _ _ T d r D F).
    + split; [unfold accessible; now rewrite Map|]. unfold arr,aux_address. now rewrite Read by (cbn; lia).
  - intros d r [D| ->] F x In; [|replace r with obj in In by congruence; unfold in_array in In; lia].
    unfold in_array in In. rewrite (Old _ _ D F) in In. intros e q [E| ->] G.
    + destruct (space_on _ _ _ _ _ T _ _ D F x In _ _ E G) as [S N].
      split; [exact S|]. unfold in_array. rewrite (Old _ _ E G). exact N.
    + replace q with obj by congruence. split; [|unfold in_array; lia].
      destruct (Z_lt_ge_dec x (addr b-16)); [now left|]. destruct (Z_le_gt_dec (addr b) x); [right; lia|].
      exfalso. exact (proj2 (header_separate x d r ltac:(lia) D F) In).
  - intros d r [D| ->] F x Pos; [|replace r with obj in Pos by congruence; unfold pointer_position in Pos; lia].
    rewrite (Old _ _ D F). pose proof (shadows_on _ _ _ _ _ T d r D F x Pos) as Shadow.
    unfold shadow_on in *. destruct (arrays d =? 0); [exact Shadow|].
    destruct Shadow as (L & U & A & Pair & E & Root). split; [exact L|]. split; [exact U|].
    split; [exact A|]. split; [exact Pair|].
    split; [exact E|]. destruct Root as [[[N [Bad|(i & Eq & D2)]]|D3]|Fn]; [left; left; auto|left; left; split; [exact N|right; exists i; unfold More; cbn [grow members]; auto]|left; now right|now right].
  - intros d r [D| ->] F LiveObj; [exact (ends_aligned _ _ _ _ _ T d r D F LiveObj)|congruence].
  - assert (Prior : forall d a q, More d -> box_at m arr t d a q -> K d /\ box_at m arrays t d a q).
    { intros d a q [D| ->] (r & F & P & Rest).
      - rewrite (Old _ _ D F) in Rest. split; [assumption|exists r; auto].
      - replace r with obj in P by congruence. unfold pointer_position in P. lia. }
    intros d a q D Q. destruct (Prior _ _ _ D Q) as [Orig Box].
    destruct (boxes_on _ _ _ _ _ T d a q Orig Box) as [Space Unique]. split.
    + intros e r x [E| ->] F Range.
      * unfold in_array. rewrite (Old _ _ E F). exact (Space e r x E F Range).
      * replace r with obj by congruence. split; [|unfold in_array; lia].
        destruct (Z_lt_ge_dec x (addr b-16)), (Z_le_gt_dec (addr b) x); try lia.
        destruct Box as (o & FoundD & P & NZ & Tag).
        assert (V : box_at m arrays v d a q).
        { apply (same_box m m arrays v t d a q); [reflexivity| |exists o; auto]. intros r' F' y Y.
          eapply private_shadow; [exact Apart|exact Change|exact Orig|exact F'|now left]. }
        destruct Ref as (i & r' & p & I & R & Pos & N & Edge & Cap).
        pose proof (proj2 (proj2 (shadow_apart _ _ _ _ _ _ _ v i r' p (addr b) x d o Apart H
          ltac:(intros; now split) I R Pos N (eq_sym Edge) ltac:(lia) Orig FoundD)) a q V). lia.
    + intros e y r E R. destruct (Prior _ _ _ E R) as [B Y]. exact (Unique e y r B Y).
  - exact (special_headers _ _ _ _ _ T).
  - exact (special_unique _ _ _ _ _ T).
  - intros x Word d r [D| ->] F.
    + unfold in_array,box_at. rewrite (Old _ _ D F). exact (special_space _ _ _ _ _ T x Word d r D F).
    + replace r with obj by congruence.
      destruct (proj2 (proj1 Rules _ _ _ Ref) eq_refl) as (_ & _ & Away & _).
      assert (~ (addr b-16 <= x < addr b)) by (intro X; exact (Away x X Word)).
      split; [lia|]. split; [unfold in_array; lia|]. intros a q (o & R & P & _).
      replace o with obj in P by congruence. unfold pointer_position in P. lia.
Qed.

(** The collector need not follow any more pointers when we add the
    header. The freed object's bounds coincide, so no pointer fits
    between them. *)
Lemma old_shadow lw cap : shadow_ref More m arr v lw cap -> shadow_ref K m arrays v lw cap.
Proof.
  intros (d & r & a & [D| ->] & F & Pos & NZ & Read & Cap).
  - unfold arr,arrays_of in *. rewrite (proj2 (array_on _ _ _ _ _ H d r D F)) in NZ,Read.
    exists d,r,a. auto 8.
  - replace r with obj in Pos by congruence. unfold pointer_position in Pos. lia.
Qed.

Lemma grown_rules : shadow_rules w s More m arr v.
Proof.
  split; [|split; [intros; apply (proj1 (proj2 Rules)); now apply old_shadow|]].
  2: { destruct Rules as (_ & _ & Outside & Auth & Away). split; [intros; apply Outside; now apply old_shadow|]. split; [exact Auth|].
       intros x Word P. apply (Away x Word). destruct P; try contradiction;
         eauto using protect_reserved,protect_metadata,protect_frame,protect_data,protect_pending. }
  intros lw d flag Edge. destruct (proj1 Rules _ _ _ (old_shadow _ _ Edge)) as [Name Full].
  split; [exact Name|]. intro Eq. destruct (Full Eq) as (Access & Fixed & Handles & Other & Kept & Original).
  split; [exact Access|]. split.
  2: { split; [exact Handles|]. split; [intros; eapply Other; [apply old_shadow|]; eassumption|]. split.
       - intros i r [D| ->] F Same; [exact (Kept i r D F Same)|].
         apply (Original b (ro b)); [now rewrite <- Same|exact Same].
       - intros i flag' E. exact (Original i flag' (old_shadow _ _ E)). }
  intros x Range Word. apply (Fixed x Range).
  destruct Word; try contradiction; eauto using protect_reserved,protect_metadata,protect_frame,protect_data,protect_pending.
Qed.

(** The program can still read the headers of other freed objects.
    We show that none of those headers overlaps the one we just added,
    even if the caller has written to its stack in the meantime. *)
Lemma grown_apart : protected_apart w s More m arr v.
Proof.
  intros x Word.
  assert (Both : protected_word w s K m arrays v x /\ ~ (addr b-16 <= x < addr b)).
  { pose proof (proj2 (proj1 Rules _ _ _ Ref) eq_refl) as (_ & Fixed & _ & Other & _).
    destruct Word as [R|M|Frame|n g flag Entry Pos|g Pending Pos|u d r a lw Change D F Pos NZ Read Out Range].
    all: try solve [split; [eauto using protect_reserved,protect_metadata,protect_frame,protect_data,protect_pending|
      intro Bad; apply (Fixed _ Bad); eauto using protect_reserved,protect_metadata,protect_frame,protect_data,protect_pending]].
    destruct D as [D| ->]; [|replace r with obj in Pos by congruence; unfold pointer_position in Pos; lia].
    unfold arr,arrays_of in NZ,Read. rewrite (proj2 (array_on _ _ _ _ _ H d r D F)) in NZ,Read.
    split.
    - eapply (protect_shadow _ _ _ _ _ _ _ u d r a lw); try eassumption. intros (i & r2 & Eq & D2 & R2). apply Out. exists i,r2. unfold More. cbn [grow members]. auto.
    - assert (Ne : addr b <> lw) by (intro Eq; apply Out; exists b,obj; split; [exact Eq|split; [now right|exact Found]]).
      assert (E : shadow_ref K m arrays v lw (aux_at m a)).
      { exists d,r,a. split; [exact D|]. split; [exact F|]. split; [exact Pos|]. split; [exact NZ|].
        split; [|reflexivity]. rewrite Read. symmetry. eapply same_lower; [exact H|exact D|exact F|exact Pos|exact NZ|].
        exact (private_shadow _ _ _ _ _ _ _ Apart Change d r D F). }
      specialize (Other _ _ E Ne). lia. }
  destruct Both as [Old Outside]. intros d r [D| ->] F.
  - specialize (Apart _ Old _ _ D F). unfold box_at,in_array,arr,arrays_of. now rewrite (proj2 (array_on _ _ _ _ _ H d r D F)).
  - replace r with obj by congruence. split; [lia|]. split; [unfold in_array; lia|].
    intros a q (o & R & P & _). replace o with obj in P by congruence. unfold pointer_position in P. lia.
Qed.
End Keep.

(** A live target already belongs to the retained set. A freed target
    needs its header only if the array still names the original object.
    Otherwise the loader's singleton supplies the header. *)
Theorem retain_lower w md c l v K ro arrays lw cap :
  retained_on w md c l v K ro arrays -> lower_on K (lc_mem l) ro v lw cap ->
  (cap = CNone \/ shadow_ref K (lc_mem l) arrays v lw cap) ->
  exists (K' : SelectFootprint.tracked) arrays', (forall d, K d -> K' d) /\
    (forall k i, handles K k i -> handles K' k i) /\
    (forall d r, object_region d (m_regions (lc_mem l)) = Some r -> r_life r = Live -> K' d -> K d) /\
    retained_on w md c l v K' ro arrays' /\ home_lower w K' (lc_mem l) ro v lw cap.
Proof.
  intros State [[Root|(b & obj & Found & Dead & End & -> & Case)]|[(n & -> & Header)|[(d & -> & -> & Header)|Handle]]] Source.
  5: { exists K,arrays. split; [auto|]. split; [auto|]. split; [auto|]. split; [exact State|right; right; now right]. }
  4: { exists K,arrays. split; [auto|]. split; [auto|]. split; [auto|]. split; [exact State|]. right. right. left. exists d.
       split; [reflexivity|]. split; [reflexivity|]. split; [|exact Header]. destruct Source as [Bad|Edge]; [discriminate|].
       exact (proj2 (proj1 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ State))) _ _ Edge)). }
  3: { exists K,arrays. split; [auto|]. split; [auto|]. split; [auto|]. split; [exact State|]. right. left. exists n.
       split; [reflexivity|]. split; [|exact Header]. destruct Source as [Bad|Edge]; [discriminate|].
       exact (proj1 (proj2 (shadows_at _ _ _ _ _ _ _ _ State)) _ _ Edge). }
  - exists K,arrays. split; [auto|]. split; [auto|]. split; [auto|]. split; [exact State|left; now left].
  - destruct Source as [Bad|Edge]; [unfold object_cap in Bad; destruct (ro b); discriminate|].
    destruct Case as [[-> Header]|[Ne Singleton]].
    + exists (grow K b),(arrays_of v). split; [intros; now left|]. split; [intros; assumption|]. split.
      { intros d r At Alive [Known|Eq]; [exact Known|congruence]. }
      split.
      * pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Objects.
        destruct State as [Hist Locks Cache Heap Data Apart Rules Meta Held Hidden]. constructor; try assumption.
        -- eapply grown_heap; eassumption.
        -- intros n g flag Link. destruct (Data _ _ _ Link) as (A & B & Published).
           split; [exact A|]. split; [exact B|]. intros X Y. destruct (Published X Y) as (P & Q & Live & Rest).
           exact (conj P (conj Q (conj (or_introl Live) Rest))).
        -- eapply grown_apart; eassumption.
        -- eapply grown_rules; eassumption.
        -- destruct Held as [Same Slots Space Links Pins Rows]. constructor; try assumption.
           ++ intros p cap Root. eapply home_change; [exact (Slots _ _ Root)|reflexivity|intros; split; [now left|reflexivity]|intros; assumption|auto|intros; split; reflexivity].
           ++ intros x X. destruct (Space x X) as [Away Other]. split; [exact Away|]. intros d r [D|Eq] Region.
              ** specialize (Other d r D Region). unfold box_at,arrays_of,in_array in *.
                 now rewrite (proj2 (array_on _ _ _ _ _ Objects d r D Region)).
              ** subst d. rewrite Found in Region. injection Region as E. subst r.
                 split; [lia|]. split; [unfold in_array; lia|]. intros a q (o & R & P & _).
                 replace o with obj in P by congruence. unfold pointer_position in P. lia.
           ++ intros i Pin. destruct (Pins i Pin) as [Keep R]. split; [now left|exact R].
           ++ intros d D [Old|Eq]; [exact (Rows d D Old)|]. subst d.
              destruct (Hidden _ D) as [e F]. rewrite Found in F. injection F as E. rewrite E in Dead. discriminate.
      * left. left. split; [econstructor; exact Found|right; exists b; split; [reflexivity|now right]].
    + exists K,arrays. split; [auto|]. split; [auto|]. split; [auto|]. split; [exact State|].
      pose proof (proj1 (proj1 (shadows_at _ _ _ _ _ _ _ _ State) _ _ _ Edge) Ne) as Name.
      left. right. exists b,obj. auto 9.
Qed.

(** A program can load a pointer after freeing its target.
    We use the address of the load to find the word that
    tells us whether the collector still needs the target's header. *)
Lemma retain_read w md c l v K ro arrays base cap x lw :
  let m := lc_mem l in
  retained_on w md c l v K ro arrays -> lower_on K m ro v (addr base) cap ->
  cap = object_cap base (ro base) ->
  access_res m x cap 8 Read 8 = Some ok -> lower_on K m ro v lw (aux_at m x) ->
  (aux_at m x = CNone \/ arrays base <> 0 /\ resolved v (read_at S64 (bytes v) (arrays base + (x-addr base))) = lw) ->
  exists (more : SelectFootprint.tracked) arr, (forall d, K d -> more d) /\
    (forall k i, handles K k i -> handles more k i) /\
    (forall d r, object_region d (m_regions m) = Some r -> r_life r = Live -> more d -> K d) /\
    retained_on w md c l v more ro arr /\ home_lower w more m ro v lw (aux_at m x).
Proof.
  intros m State Root Identity Pass Lower Source. eapply retain_lower; [exact State|exact Lower|].
  destruct Source as [None|[Some Entry]]; [now left|]. right.
  destruct (retained_range _ _ _ _ _ _ _ _ 8 _ _ (retained_heap _ _ _ _ _ _ _ _ State) Root ltac:(lia) Pass)
    as (i & obj & Eq & Live & Found & Low & High & Cap).
  assert (i = base) by (unfold object_cap in Cap,Identity; destruct (ro i),(ro base); congruence). subst i.
  exists base,obj,x. split; [exact Live|]. split; [exact Found|]. split; [|auto].
  exact (conj Low (conj High (access_aligned _ _ _ _ _ _ Pass))).
Qed.

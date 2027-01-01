(** Storing a pointer replaces a reference in the collector's [[aux]]
    array. A later load may still find a freed object through another
    field. We show that the new reference leaves room for every header
    that a later load can read. *)

From Stdlib Require Import ZArith Lia Bool.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks Amd64Aux
  Amd64Published Amd64NativeHeap SelectHeap SelectFootprint SelectRep SelectRuntime SelectShadowWrite SelectScalar SelectRetained.
Local Open Scope Z_scope.

Section Clear.
Context (w : world) (s : machine) (K : SelectFootprint.tracked) (m : mem) (ro : oid -> bool)
  (arrays : oid -> Z) (v t : machine) (base : oid) (obj : region) (a addr src : Z) (tag : cap).
Let next := store_aux (store_bytes m a 8 addr) a tag.
Hypothesis Heap : heap_on K m ro arrays v.
Hypothesis Source : home_lower w K m ro v src tag.
Hypothesis Keep : K base.
Hypothesis Found : object_region base (m_regions m) = Some obj.
Hypothesis Pos : pointer_position (Values.addr base) obj a.
Hypothesis NZ : arrays base <> 0.
Hypothesis Store : forall x, bytes t x = write_at S64 (write_at S64 (bytes v) (arrays base + (a-Values.addr base)) src) a addr x.
Hypothesis Lock : lock_state w (bytes t) (tls s) = lock_state w (bytes v) (tls s).

Lemma source_word : wrap S64 src = src /\ src mod 2 = 0.
Proof.
  split.
  - apply wrap_small. change (0 <= src < 2^64).
    destruct (lower_range_on _ _ _ _ _ _ _ Heap (proj1 (home_evidence _ _ _ _ _ _ _ Source))); lia.
  - destruct Source as [[[Root B]|(b & r & F & _ & _ & _ & _ & _ & H & _)]|[(n & _ & _ & _ & Even & _)|[(d & _ & <- & _ & _ & Even & _)|(k & i & _ & -> & Held)]]].
    + destruct Root as [|b r F]; [reflexivity|]. destruct B as [Bad|B]; [destruct (ro b); discriminate|].
      destruct B as (i & E & B). assert (i = b) by (unfold object_cap in E; destruct (ro i),(ro b); congruence). subst i.
      exact (lower_even _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ B F)).
    + exact (lower_even _ _ _ _ H).
    + apply Z.mod_divide; [lia|]. exists (4 * (src / 8)). pose proof (Z.div_mod src 8 ltac:(lia)). lia.
    + apply Z.mod_divide; [lia|]. exists (4 * (src / 8)). pose proof (Z.div_mod src 8 ltac:(lia)). lia.
    + destruct (special_headers _ _ _ _ _ Heap _ _ Held) as (_ & Align & _).
      apply Z.mod_divide; [lia|]. exists (8 * (Values.addr i / 16)). pose proof (Z.div_mod (Values.addr i) 16 ltac:(lia)). lia.
Qed.

Lemma source_kind : src = 0 \/ (exists i r, src = Values.addr i /\ K i /\ object_region i (m_regions m) = Some r) \/
  forall x, src-16 <= x < src -> metadata w x \/ handle_word K x.
Proof.
  destruct Source as [[[Root B]|(b & r & F & _ & _ & _ & _ & -> & _)]|[(n & _ & Pin & _)|[(d & _ & <- & Pin & _)|(k & i & _ & -> & Held)]]].
  - destruct Root as [|b r F]; [now left|]. destruct B as [Bad|B]; [destruct (ro b); discriminate|].
    right. left. destruct B as (i & Eq & B). exists b,r. split; [reflexivity|]. split; [unfold object_cap in Eq; destruct (ro b),(ro i); congruence|exact F].
  - right. right. intros. left. now left.
  - right. right. intros. left. right. right. left. exists n,src. split; [exact Pin|now left].
  - right. right. intros. left. right. right. right. now exists src.
  - right. right. intros. right. now exists k,i.
Qed.

(** The old shadow word may name a freed object that the collector
    no longer retains. If its header overlapped a retained header,
    heap separation would exclude it from the retained set. The
    runtime then protects that header as an external reference. *)
Lemma shadow_distance d r lw c : protected_apart w s K m arrays v -> K d ->
  object_region d (m_regions m) = Some r -> shadow_ref K m arrays v lw c ->
  Values.addr d <> lw -> Values.addr d <= lw-16 \/ lw <= Values.addr d-16.
Proof.
  intros Apart D R (b & obj' & p & B & F & P & Array & Read & _) Diff.
  destruct (Z_le_gt_dec (Values.addr d) (lw-16)); [now left|]. right. destruct (Z_le_gt_dec lw (Values.addr d-16)); [assumption|].
  exfalso. assert (Out : ~ (exists i other, Values.addr i = lw /\ K i /\ object_region i (m_regions m) = Some other)).
  { intros (i & other & E & L & Found'). pose proof (disjoint_on _ _ _ _ _ Heap _ _ _ _ D L R Found' ltac:(congruence)). lia. }
  pose proof (Apart (Z.min (Values.addr d) lw-1) (protect_shadow w s K m arrays v (Z.min (Values.addr d) lw-1) v b obj' p lw
    ltac:(intros y _; split; reflexivity) B F P Array (eq_sym Read) Out ltac:(lia)) d r D R). lia.
Qed.

Lemma clear_apart : protected_apart w s K m arrays v -> heap_on K next ro arrays t -> protected_apart w s K next arrays t.
Proof.
  intros Apart After x Word d other D F.
  pose proof (box_before _ _ _ _ _ _ _ _ _ _ _ Heap Keep Found Pos NZ Store tag (proj1 source_word) (proj2 source_word)) as Old.
  assert (Prior : protected_word w s K m arrays v x ->
    (x < Values.addr d-16 \/ Z.max (Values.addr d) (r_end other) <= x) /\ ~ in_array arrays d other x /\
    forall p q, box_at next arrays t d p q -> x < q \/ q+16 <= x).
  { intro W. destruct (Apart x W d other D F) as (H & A & Q). split; [exact H|]. split; [exact A|].
    intros p q Box. exact (Q p q (Old d p q D Box)). }
  destruct Word as [R|M|Frame|n g flag Entry Range|g Pending Range|u b r p lw Change B R P Array Read Out Range].
  - apply Prior. now apply protect_reserved.
  - apply Prior. now apply protect_metadata.
  - apply Prior. now apply protect_frame.
  - apply Prior. eapply protect_data; eassumption.
  - rewrite Lock in Pending. apply Prior. eapply protect_pending; eassumption.
  - assert (Same : forall y, shadow_bytes next arrays t b r y -> bytes u y = bytes t y).
    { intros y In. apply Change. intro Private. assert (Reserved : reserved s y) by (unfold reserved,cc,cc_at in *; lia).
      destruct (Apart _ (protect_reserved _ _ _ _ _ _ _ Reserved) b r B R) as (_ & A & Q).
      destruct In as [I|(i & q & Box & Bounds)]; [contradiction|specialize (Q i q (Old _ _ _ B Box)); lia]. }
    rewrite (same_lower _ _ _ _ _ _ _ _ _ After B R P Array Same),
      (resolved_written _ _ _ _ _ _ _ _ _ _ _ Heap Keep Found Pos NZ Store b r p (proj1 source_word) (proj2 source_word) B R P Array) in Read.
    destruct (p =? a) eqn:Equal in Read.
    + subst lw. destruct source_kind as [Zero|[(i & r2 & E & D2 & R2)|Meta]]; [|exfalso; apply Out; exists i,r2; auto|].
      2: { destruct (Meta x Range) as [M|H]; [now apply Prior,protect_metadata|].
           exact (special_space _ _ _ _ _ After x H d other D F). }
      pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap d other D F)).
      split; [lia|]. split.
      2: { intros y q (o & O & Y & N & Align & Tag).
           pose proof (shadows_on _ _ _ _ _ After d o D O y Y) as S. unfold shadow_on in S.
           rewrite (proj2 (Z.eqb_neq _ _) N) in S. destruct S as (_ & _ & _ & Pair & _).
           unfold pair_entry in Pair. rewrite Tag in Pair. destruct (_ =? 0) eqn:E in Pair.
           - apply Z.eqb_eq in E. pose proof (Z.div_mod q 16 ltac:(lia)). pose proof (Z.div_mod (q+1) 2 ltac:(lia)). lia.
           - destruct Pair as (Positive & _). lia. }
      intros [_ Bounds]. rewrite <- (proj2 (array_on _ _ _ _ _ Heap _ _ D F)) in Bounds.
      unfold aux_address in Bounds. pose proof (Z.mod_pos_bound (read_at S64 (bytes v) (Values.addr d-8)) (2^48) ltac:(lia)). lia.
    + apply Prior. eapply protect_shadow with (u:=v) (b:=b) (obj:=r) (a:=p) (lw:=lw); try assumption.
      intros y _. split; reflexivity.
Qed.

Lemma clear_rules : protected_apart w s K m arrays v -> shadow_rules w s K m arrays v -> mapped t = mapped v -> shadow_rules w s K next arrays t.
Proof.
  intros Safe Rules Map.
  assert (Old : forall lw cap, shadow_ref K next arrays t lw cap ->
    (lw = src /\ cap = tag) \/ shadow_ref K m arrays v lw cap).
  { intros lw cap (b & r & p & B & R & P & Array & Read & Cap).
    rewrite (resolved_written _ _ _ _ _ _ _ _ _ _ _ Heap Keep Found Pos NZ Store b r p (proj1 source_word) (proj2 source_word) B R P Array) in Read.
    unfold next,aux_at in Cap. cbn [store_aux store_bytes m_aux] in Cap. destruct (p =? a) in Read,Cap.
    - left. split; symmetry; assumption.
    - right. exists b,r,p. auto 8. }
  assert (Fixed : forall x J, protected_word w s (SelectFootprint.plain (fun _ => False)) next arrays t x -> protected_word w s J m arrays v x).
  { intros x J Word.
    destruct Word as [R|M|Frame|n g flag' Entry Pos'|g Pending Pos'|u d r p word Change Bad].
    + now apply protect_reserved.
    + now apply protect_metadata.
    + now apply protect_frame.
    + eapply protect_data; eassumption.
    + rewrite Lock in Pending. eapply protect_pending; eassumption.
    + contradiction. }
  assert (DirectSource : forall d flag, object_cap d flag = tag -> Values.addr d = src ->
      K d /\ exists r, object_region d (m_regions m) = Some r).
  { intros d flag Eq Lower. destruct Source as [[[Root D]|(i & r & R & _ & _ & E & Diff & _)]|[(f & E & _)|[(x & E & _)|(k & j & E & _)]]].
    - revert Eq Lower. destruct Root as [|i r R]; [destruct flag; discriminate|].
      intros Eq _. destruct D as [Bad|(j & E & D)]; unfold object_cap in *; destruct flag,(ro i); try discriminate.
      all: destruct (ro j); split; [congruence|exists r; congruence|congruence|exists r; congruence].
    - unfold object_cap in Eq,E. destruct flag,(ro i); congruence.
    - unfold object_cap in Eq. destruct flag; congruence.
    - unfold object_cap in Eq. destruct flag; congruence.
    - unfold object_cap in Eq. destruct flag; congruence. }
  destruct Rules as (Rules & Pin & Outside & Auth & Away). split.
  2: { split; [|split; [|split; [exact Auth|intros x H Word; apply (Away x H); now apply Fixed]]].
       2: { intros lw d Ref. destruct (Old _ _ Ref) as [[-> Eq]|Before]; [|now apply Outside].
            destruct Source as [[[Root _]|(b & obj' & _ & _ & _ & E & _)]|[(f & E & _)|[(x & E & L & Reg & _)|(k & i & E & _)]]].
            - exfalso. revert Eq. destruct Root as [|q r R]; [discriminate|]. destruct (ro q); discriminate.
            - unfold object_cap in E. destruct (ro b); congruence.
            - congruence.
            - split; congruence.
            - congruence. }
       intros lw n Ref. destruct (Old _ _ Ref) as [[-> Eq]|Before]; [|now apply Pin].
       destruct Source as [[[Root _]|(b & obj' & _ & _ & _ & E & _)]|[(f & E & Link & _)|[(x & E & _)|(k & i & E & _)]]].
       - exfalso. revert Eq. destruct Root as [|d r R]; [discriminate|]. destruct (ro d); discriminate.
       - unfold object_cap in E. destruct (ro b); congruence.
       - congruence.
       - congruence.
       - congruence. }
  intros lw b flag Ref. destruct (Old _ _ Ref) as [[-> Eq]|Before].
  - destruct Source as [[[Root D]|(d & r & R & _ & _ & E & Diff & Link & _)]|[(f & E & _)|[(x & E & _)|(k & j & E & _)]]].
    + assert (Direct : Values.addr b = src /\ exists r, object_region b (m_regions m) = Some r).
      { revert Eq. destruct Root as [|d r R]; [destruct flag; discriminate|].
        intro Eq. assert (b = d) by (unfold object_cap in Eq; destruct flag,(ro d); congruence). subst d. split; [reflexivity|now exists r]. }
      destruct Direct as [<- [r R]]. destruct D as [Bad|D]; [unfold object_cap in Eq; destruct flag; congruence|].
      destruct D as (i & E & D). assert (i = b) by (unfold object_cap in Eq,E; destruct flag,(ro i); congruence). subst i.
      split; [congruence|]. intro. split.
      * unfold accessible. rewrite Map. exact (aux_mapped _ _ _ _ (headers_on _ _ _ _ _ Heap b r D R)).
      * split.
        -- intros x Range Word. specialize (Safe x (Fixed _ K Word) b r D R). lia.
        -- split; [intros x Range Word; pose proof (special_space _ _ _ _ _ Heap x Word b r D R); lia|]. split.
           ++ intros other cap New Diff. destruct (Old _ _ New) as [[Eq2 _]|Prev]; [congruence|eapply shadow_distance; eassumption].
           ++ split.
              ** intros d obj' L F Equal. destruct (oid_eqb d b) eqn:n; [now apply oid_eqb_eq|apply oid_eqb_neq in n].
                 pose proof (disjoint_on _ _ _ _ _ Heap _ _ _ _ L D F R n). lia.
              ** intros d f New Equal. destruct (Old _ _ New) as [[_ Tag]|Prev].
                 --- unfold object_cap in Tag,Eq. destruct f,flag; congruence.
                 --- destruct (proj2 (Rules _ _ _ Prev) (eq_sym Equal)) as (_ & _ & _ & _ & Unique & _).
                     symmetry. exact (Unique b r D R eq_refl).
    + assert (b = d) by (unfold object_cap in Eq,E; destruct flag,(ro d); congruence).
      split; [now intros|congruence].
    + unfold object_cap in Eq. destruct flag; congruence.
    + unfold object_cap in Eq. destruct flag; congruence.
    + unfold object_cap in Eq. destruct flag; congruence.
  - destruct (Rules _ _ _ Before) as [Name Full]. split; [exact Name|]. intros Eq. subst lw.
    destruct (Full eq_refl) as (Access & Apart & Handles & Other & Unique & SameRef). split; [unfold accessible; now rewrite Map|]. split.
    + intros x Range Word. apply (Apart x Range). now apply Fixed.
    + split; [exact Handles|]. split.
      2: { split; [exact Unique|]. intros d f New Equal. destruct (Old _ _ New) as [[E Cap]|Prev]; [|now apply (SameRef d f)].
           destruct (DirectSource d f Cap ltac:(congruence)) as [D [r R]]. exact (Unique d r D R Equal). }
      intros d cap New Diff. destruct (Old _ _ New) as [[-> _]|Previous]; [|eapply Other; eassumption].
      destruct source_kind as [Zero|[(i & r & -> & D & R)|Meta]].
      * destruct Before as (b' & r & p & B & R & P & Array & Read & Cap).
        pose proof (shadows_on _ _ _ _ _ Heap _ _ B R p P) as Shadow. unfold shadow_on in Shadow.
        destruct (Z.eqb_spec (arrays b') 0); [contradiction|]. destruct Shadow as (_ & _ & _ & _ & _ & Root).
        rewrite Read,Cap in Root. destruct (lower_range_on _ _ _ _ _ _ _ Heap Root) as [[_ Bad]|[Range _]]; [destruct flag; discriminate|lia].
      * pose proof (shadow_distance _ _ _ _ Safe D R Before (not_eq_sym Diff)). lia.
      * destruct (Z_le_gt_dec (Values.addr b) (src-16)); [now left|]. right. destruct (Z_le_gt_dec src (Values.addr b-16)); [assumption|].
        exfalso. destruct (Meta (Z.min (Values.addr b) src-1) ltac:(lia)) as [M|H].
        -- apply (Apart (Z.min (Values.addr b) src-1) ltac:(lia)). now apply protect_metadata.
        -- exact (Handles (Z.min (Values.addr b) src-1) ltac:(lia) H).
Qed.

(** To account for a later spill, restore both old words while keeping
    the spill. Neither word lies on the stack, so repeating the pointer
    store in that machine gives the final bytes. *)
Lemma clear_private : (forall x, metadata w x -> ~ reserved s x) ->
  private_heap s K m ro arrays v -> protected_apart w s K m arrays v ->
  mapped t = mapped v -> private_heap s K next ro arrays t.
Proof.
  intros Meta Private Apart Map last M Change.
  set (slot := arrays base + (a-Values.addr base)).
  set (inside := fun y x => (y <=? x) && (x <? y+8)).
  set (u := set_bytes (fun x => if inside a x || inside slot x then bytes v x else bytes last x) last).
  assert (Same : mapped u = mapped v) by (unfold u; cbn [mapped set_bytes]; congruence).
  assert (Old : private_change s v u).
  { intros x Out. rewrite Same. split; [|reflexivity]. unfold u. cbn [set_bytes bytes].
    destruct (inside a x || inside slot x) eqn:In; [reflexivity|].
    rewrite (proj1 (Change x Out)),Store. apply orb_false_iff in In as [A B].
    unfold write_at,write_bytes. change (Z.of_nat (size_bytes S64)) with 8. fold slot. unfold inside in *. now rewrite A,B. }
  refine (paired_heap _ _ _ _ u last _ _ a src addr (Private _ Same Old) Keep Found Pos NZ _ tag
    eq_refl (proj1 source_word) (proj2 source_word) _ _).
  - intros x. unfold u,write_at,write_bytes. cbn [bytes set_bytes]. change (Z.of_nat (size_bytes S64)) with 8.
    fold slot. fold (inside a x) (inside slot x).
    destruct (inside a x || inside slot x) eqn:In.
    + assert (Out : ~ reserved s x).
      { intro R. destruct (Apart _ (protect_reserved _ _ _ _ _ _ _ R) _ _ Keep Found) as (Away & Outside & _).
        unfold inside in In. rewrite orb_true_iff,!andb_true_iff,!Z.leb_le,!Z.ltb_lt in In.
        destruct In; [unfold pointer_position in Pos; lia|]. apply Outside. unfold slot in *. split; [exact NZ|].
        unfold pointer_position in Pos. lia. }
      rewrite (proj1 (Change x ltac:(unfold reserved,cc,cc_at in *; lia))),Store. reflexivity.
    + apply orb_false_iff in In as [A B]. now rewrite A,B.
  - refine (proj1 (home_evidence w K m ro last src tag _)).
    eapply home_change; [exact Source|reflexivity|auto|auto|auto|]. intros x X.
    specialize (Meta x X). unfold reserved in Meta. rewrite M,Map. split; [|reflexivity].
    rewrite (proj1 (Change x ltac:(unfold cc,cc_at in *; lia))). destruct (Apart _ (protect_metadata _ _ _ _ _ _ _ X) _ _ Keep Found) as (Away & Outside & _).
    apply (outside_pair _ _ _ _ _ _ _ _ Pos NZ Store x); [unfold pointer_position in Pos; lia|exact Outside].
  - intros b r B R p P Array lw x Range.
    pose proof (shadow_apart _ _ _ _ _ _ _ _ _ _ _ lw _ _ _ Apart Heap Old B R P Array eq_refl Range Keep Found). tauto.
Qed.
End Clear.

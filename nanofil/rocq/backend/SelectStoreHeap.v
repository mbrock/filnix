(** A scalar write changes payload bytes but leaves the [[aux]] array
    alone. A shadow word can still name a freed object, so we must
    protect its header even when that object no longer has a payload. *)

From Stdlib Require Import ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks
  Amd64NativeHeap Amd64Aux Amd64Published SelectHeap SelectFootprint SelectRep.
Local Open Scope Z_scope.

Lemma header_same v t b obj flag : mapped t = mapped v ->
  (forall x, b-16 <= x < b -> bytes t x = bytes v x) ->
  header_at (set_reg S64 RCX b v) b obj flag -> header_at (set_reg S64 RCX b t) b obj flag.
Proof. apply header_unchanged. Qed.

Lemma lower_same K m ro v t m' lw c : m_regions m' = m_regions m -> mapped t = mapped v ->
  (forall x, lw-16 <= x < lw -> bytes t x = bytes v x) ->
  lower_on K m ro v lw c -> lower_on K m' ro t lw c.
Proof.
  intros Regions Map Keep [Data|[(n & -> & R & E & A & U & B & W)|[(n & -> & <- & R & E & A & U & B & W)|Handle]]].
  4: { right. right. now right. }
  3: { right. right. left. exists lw. split; [reflexivity|]. split; [reflexivity|]. unfold function_header, accessible in *. rewrite Map.
       split; [exact R|]. split; [exact E|]. split; [exact A|]. split; [|split; [exact B|]].
       - rewrite <- U at 2. apply read_at_agree. intros i I. cbn in I. apply Keep. lia.
       - rewrite <- W. apply read_at_agree. intros i I. cbn in I. apply Keep. lia. }
  2: { right. left. exists n. split; [reflexivity|]. unfold function_header, accessible in *. rewrite Map.
       split; [exact R|]. split; [exact E|]. split; [exact A|]. split; [|split; [exact B|]].
       - rewrite <- U at 2. apply read_at_agree. intros i I. cbn in I. apply Keep. lia.
       - rewrite <- W. apply read_at_agree. intros i I. cbn in I. apply Keep. lia. }
  left. destruct Data as [[Root Live]|(b & obj & Found & Dead & End & Cap & Header)].
  - left. split; [eapply same_region_root; eassumption|exact Live].
  - right. exists b,obj. rewrite Regions. split; [exact Found|]. split; [exact Dead|].
    split; [exact End|]. split; [exact Cap|]. destruct Header as [[-> H]|[Ne [H [Access Flags]]]].
    + left. split; [reflexivity|eapply header_same; eassumption].
    + right. split; [exact Ne|]. split; [eapply header_same; eassumption|].
      split; [unfold accessible; now rewrite Map|]. rewrite <- Flags. apply read_at_agree.
      intros i R. apply Keep. cbn in R. lia.
Qed.

(** A write into one retained object misses all the other objects
    and all arrays. For a redirection we also need the sixteen bytes
    before the lower that the collector put into the array. *)
Theorem payload_update K m ro arrays v t base obj a z val :
  heap_on K m ro arrays v -> K base -> object_region base (m_regions m) = Some obj ->
  addr base <= a -> a + Z.of_nat (size_bytes z) <= r_end obj ->
  mapped t = mapped v -> (forall x, bytes t x = write_at z (bytes v) a val x) ->
  (forall b other, K b -> object_region b (m_regions m) = Some other -> arrays b <> 0 ->
    forall p, pointer_position (addr b) other p -> let lw := resolved v (read_at S64 (bytes v) (arrays b + (p-addr b))) in
    forall x, lw-16 <= x < lw -> x < addr base \/ r_end obj <= x) ->
  heap_on K (store_bytes m a (Z.of_nat (size_bytes z)) val) ro arrays t.
Proof.
  intros H Live Found Lo Hi Map Store Shadows.
  assert (Heads : forall b other, K b -> object_region b (m_regions m) = Some other ->
    forall x, addr b-16 <= x < addr b -> bytes t x = bytes v x).
  { intros b other B Region x Range. rewrite Store. apply write_bytes_outside.
    destruct (oid_eqb base b) eqn:n; [apply oid_eqb_eq in n; subst; lia|apply oid_eqb_neq in n].
    pose proof (disjoint_on _ _ _ _ _ H _ _ _ _ Live B Found Region n). lia. }
  assert (Keep : forall b other, K b -> object_region b (m_regions m) = Some other ->
    forall x, shadow_bytes m arrays v b other x -> bytes t x = bytes v x).
  { intros b other B F x In. rewrite Store. apply write_bytes_outside.
    destruct In as [A|(y & q & Q & Span)].
    - pose proof (space_on _ _ _ _ _ H b other B F x A base obj Live Found). lia.
    - pose proof (proj1 (boxes_on _ _ _ _ _ H b y q B Q) base obj x Live Found Span). lia. }
  constructor; cbn [store_bytes m_regions].
  - intros b other B Region. apply (header_same v _ _ _ _ Map (Heads _ _ B Region)).
    exact (headers_on _ _ _ _ _ H _ _ B Region).
  - exact (disjoint_on _ _ _ _ _ H).
  - intros b other B Region x Range. rewrite Store, <- write_at_store_bytes.
    unfold write_at,write_bytes. destruct (_ && _)%bool; [split; [reflexivity|]|].
    + unfold byte_of. apply Z.mod_pos_bound. lia.
    + exact (payload_on _ _ _ _ _ H _ _ B Region _ Range).
  - rewrite Map. exact (mapped_on _ _ _ _ _ H).
  - intros b other B Region. destruct (array_on _ _ _ _ _ H _ _ B Region) as [M A].
    split; [unfold accessible; now rewrite Map|]. unfold aux_address in *. rewrite <- A. f_equal.
    apply read_at_agree. intros i R. cbn in R. apply (Heads _ _ B Region). lia.
  - exact (space_on _ _ _ _ _ H).
  - intros b other B Region p Pos. pose proof (shadows_on _ _ _ _ _ H _ _ B Region _ Pos) as Old.
    unfold shadow_on in *. destruct (arrays b =? 0) eqn:E; [exact Old|]. apply Z.eqb_neq in E.
    specialize (Keep b other B Region). cbn zeta in Old |- *.
    rewrite (same_lower _ _ _ _ _ t _ _ _ H B Region Pos E Keep),
      (same_tag arrays v t b other p Pos E (fun x A => Keep x (or_introl A))).
    destruct Old as (L & U & M & Pair & Even & Root).
    split; [exact L|]. split; [exact U|]. split; [unfold accessible; now rewrite Map|]. split.
    { unfold pair_entry in *. destruct (_ =? 0); [exact Pair|]. cbn zeta in Pair |- *.
      destruct Pair as (Low & Align & High & First & Second & Addr).
      unfold accessible. rewrite Map. split; [exact Low|]. split; [exact Align|]. split; [exact High|].
      split; [exact First|]. split; [exact Second|].
      transitivity (atomic_address m p); [reflexivity|]. rewrite Addr. f_equal. symmetry.
      apply read_at_agree. intros i R. change (0 <= i < 8) in R. apply Keep. right.
      exists p,(read_at S64 (bytes v) (arrays b + (p-addr b))-1).
      split; [exists other; repeat split; try tauto; unfold pointer_position in *; lia|lia]. }
    split; [exact Even|].
    eapply (lower_same _ m _ v t _ _ _); [reflexivity|exact Map| |exact Root].
    intros x R. rewrite Store. apply write_bytes_outside. specialize (Shadows _ _ B Region E _ Pos x R). lia.
  - exact (ends_aligned _ _ _ _ _ H).
  - intros b p q B Box. assert (Old : forall d y r, K d ->
      box_at (store_bytes m a (Z.of_nat (size_bytes z)) val) arrays t d y r -> box_at m arrays v d y r).
    { intros d y r D. apply same_box; [reflexivity|]. intros other F x A. apply (Keep d other D F). now left. }
    destruct (boxes_on _ _ _ _ _ H b p q B (Old b p q B Box)) as [Space Unique].
    split; [exact Space|]. intros d y r D Q. exact (Unique d y r D (Old d y r D Q)).
  - intros k i Handle. destruct (special_headers _ _ _ _ _ H k i Handle) as (Head & Align & Target & Tag).
    assert (KeepWord : forall d, d = 8 \/ d = 16 ->
      read_at S64 (bytes t) (addr i-d) = read_at S64 (bytes v) (addr i-d)).
    { intros d D. apply read_at_agree. intros j J. cbn in J. rewrite Store. apply write_bytes_outside.
      assert (Word : handle_word K (addr i-d+j)) by (exists k,i; split; [exact Handle|lia]).
      pose proof (proj1 (special_space _ _ _ _ _ H _ Word base obj Live Found)). lia. }
    unfold handle_header, header_target, accessible in *. rewrite Map, !KeepWord by auto. auto.
  - exact (special_unique _ _ _ _ _ H).
  - intros x Word b other B Region. destruct (special_space _ _ _ _ _ H x Word b other B Region)
      as (Out & Array & Boxes). split; [exact Out|]. split; [exact Array|].
    intros y q Box. apply (Boxes y q). eapply same_box; [reflexivity| |exact Box].
    intros r F y' A. apply (Keep b r B F). now left.
Qed.

(** To account for a later spill, restore the old payload in the
    final machine. The old heap permits the spill in that machine.
    Replaying the scalar write then gives exactly the final bytes. *)
Theorem private_payload_update s K m ro arrays v t base obj a z val :
  private_heap s K m ro arrays v -> K base -> object_region base (m_regions m) = Some obj ->
  addr base <= a -> a + Z.of_nat (size_bytes z) <= r_end obj ->
  mapped t = mapped v -> (forall x, bytes t x = write_at z (bytes v) a val x) ->
  (forall x, reserved s x -> x < addr base \/ r_end obj <= x) ->
  (forall u, private_change s v u -> forall b other, K b -> object_region b (m_regions m) = Some other ->
    arrays b <> 0 -> forall p, pointer_position (addr b) other p -> let lw := resolved u (read_at S64 (bytes u) (arrays b + (p-addr b))) in
    forall x, lw-16 <= x < lw -> x < addr base \/ r_end obj <= x) ->
  private_heap s K (store_bytes m a (Z.of_nat (size_bytes z)) val) ro arrays t.
Proof.
  intros H Live Found Lo Hi Map Store Apart Shadows last M Private.
  set (inside := fun x => (a <=? x) && (x <? a + Z.of_nat (size_bytes z))).
  set (u := set_bytes (fun x => if inside x then bytes v x else bytes last x) last).
  assert (Same : mapped u = mapped v) by (unfold u; cbn [mapped set_bytes]; congruence).
  assert (Change : private_change s v u).
  { intros x Out. rewrite Same. split; [|reflexivity]. unfold u. cbn [set_bytes bytes].
    destruct (inside x) eqn:In; [reflexivity|]. rewrite (proj1 (Private x Out)), Store.
    unfold write_at,write_bytes. unfold inside in In. now rewrite In. }
  refine (payload_update _ _ _ _ u last _ _ a z val (H _ Same Change) Live Found Lo Hi eq_refl _ (Shadows _ Change)).
  intro x. unfold write_at,write_bytes. fold (inside x). unfold u. cbn [bytes set_bytes].
  destruct (inside x) eqn:In; [|reflexivity].
  assert (Out : ~ reserved s x).
  { intro R. specialize (Apart _ R). unfold inside in In. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in In. lia. }
  rewrite (proj1 (Private x ltac:(unfold reserved,cc,cc_at in *; lia))), Store. unfold write_at,write_bytes.
  unfold inside in In. now rewrite In.
Qed.

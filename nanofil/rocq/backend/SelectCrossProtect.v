(** A callee can use the stack below its return address. Its caller
    can also use the space above that address once the call returns.
    We show that the heap survives writes in this larger interval. *)

From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64NativeHeap Amd64Checks
  SelectTerms SelectRep SelectStack SelectHeap SelectFootprint SelectStoreHeap SelectRuntime SelectRetained
  SelectMap SelectMapKeep SelectMapChain SelectContext SelectCrossMap SelectRebind Amd64Published Amd64Aux.
Import ListNotations.
Local Open Scope Z_scope.

Definition between s a x := stack s <= x < stack a+8.

(** The caller's last stack argument may lie above its own return
    address. The runtime keeps these pages mapped throughout the call. *)
Definition stack_end o := stack (call_machine o) + 8 + 8 * Z.max 0
  (snd (fst (Layout.typed_locations (Abi.fast_params (fn_params (call_function o))) Plan.Registers))).
Definition slots_at o v := let a := call_machine o in
  forall x, stack a+8 <= x < stack_end o -> mapped v x = mapped a x.
Definition overflow_backed w o := forall v m, represents_memory w v m -> slots_at o v.

(** A callee can allocate objects while the caller waits. The runtime
    keeps their headers, contents and [[shadow]] arrays off the stack
    in every memory that it can present on return. The runtime allocates
    each [[box]] on the heap, so neither word can overlap the stack. *)
Definition stack_space w o := forall v m, represents_memory w v m ->
  forall K ro arr, heap_on K m ro arr v -> authorized w K -> forall x, limit (call_machine o) - stack_slack <= x < stack_end o ->
    (forall b obj, K b -> object_region b (m_regions m) = Some obj ->
       (x < addr b-16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ in_array arr b obj x /\
       forall a q, box_at m arr v b a q -> x < q \/ q+16 <= x) /\
    (forall lw cap, shadow_ref K m arr v lw cap -> ~ (lw-16 <= x < lw)) /\
    ~ handle_word K x.


Section Return.
Context (w : world) (o c : function_call) (F : context).
Let a := call_machine o.
Let s := call_machine c.
Hypothesis Roots : exists K, caller_roots w K a (call_memory o).
Hypothesis Base : outer F = a.
Hypothesis Entry : entered F w c.
Hypothesis Links : surviving a s.
Hypothesis Space : stack_space w o.

Lemma inherited x : outer_word a x -> outer_word s x.
Proof.
  intros (p & org & Path & Floor & At).
  pose proof Entry as (_ & _ & _ & _ & _ & _ & T & High & State & _ & Chain & _).
  rewrite Base in T,High,State,Chain. fold s in T,High,State,Chain. change (linked_prefix s (top a) (top_link a s) (links F)) in Chain.
  replace (top_link a s) with (top s) in Chain by (change (top_link s s = top_link a s); unfold top_link; now rewrite T).
  exists p,org. split.
  { destruct (links F) as [|h tail].
    - change (top s = top a) in Chain. clear -Path Chain Links. induction Path as [NZ|p r Path IH NZ].
      + unfold linked_frame,saved_origin. rewrite Chain,(proj1 (proj2 (Links _ _ (current _ _ _ NZ)))).
        rewrite (proj2 (Z.eqb_neq _ _) NZ). now constructor.
      + pose proof (proj1 (Links _ _ Path)) as Eq.
        pose proof (SelectRuntime.parent _ _ _ _ _ IH ltac:(congruence)) as Next.
        rewrite Eq,(proj1 (proj2 (Links _ _ (SelectRuntime.parent _ _ _ _ _ Path NZ)))) in Next. exact Next.
    - destruct Chain as [Eq [NZ Tail]]. subst h. exact (surviving_chain _ _ _ _ _ Links NZ Tail _ _ Path). }
  split; [lia|].
  destruct Roots as (K0 & _ & Rows & _).
  destruct (Rows _ _ Path) as (_ & _ & _ & _ & List & _).
  destruct At as [[R|(i & I & R)]|(q & Cell & X)]; [left; now left| |].
  2: { right. exists q. split; [|exact X]. eapply surviving_storage;
       [exact Links|exact (metadata_intact _ _ _ _ _ _ _ State)|exact Path|exact List|lia|exact Cell]. }
  left. right. exists i. split; [|exact R].
  destruct (counts_kept _ _ _ _ (metadata_intact _ _ _ _ _ _ _ State) List) as (Eq & _ & Counts).
  unfold ordinary. now rewrite Eq,(proj1 (Counts 16 ltac:(auto))),(proj1 (Counts 36 ltac:(auto))),(proj1 (Counts 40 ltac:(auto))).
Qed.

Context (v : machine) (m : mem) (K : SelectFootprint.tracked) (ro : oid -> bool) (arr : oid -> Z).
Hypothesis State : retained w s m v K ro arr.
Let Heap := storage _ _ _ _ _ _ _ State v eq_refl (fun _ _ => conj eq_refl eq_refl).
Lemma bounds x : between s a x -> limit a - stack_slack <= x < stack_end o.
Proof.
  destruct Entry as (_ & Low & _ & _ & _ & E & _). rewrite Base in E. fold s in Low,E.
  unfold stack_end,between. fold a. lia.
Qed.
Let Layout := fun x X => Space v m (history _ _ _ _ _ _ _ State) K ro arr Heap (proj1 (proj2 (proj2 (proj2 (shadows _ _ _ _ _ _ _ State))))) x (bounds x X).

Lemma above x : reserved a x -> between s a x \/ reserved s x.
Proof.
  destruct Entry as (_ & _ & _ & _ & _ & Limit & T & _). rewrite Base in Limit,T. fold s in Limit,T.
  unfold reserved,between,cc,cc_at. rewrite T,Limit. lia.
Qed.

Lemma shadow_safe u b obj : private_change a v u -> K b -> object_region b (m_regions m) = Some obj ->
  forall x, shadow_bytes m arr v b obj x -> bytes u x = bytes v x.
Proof.
  intros Change B O x In. apply Change. intro Bad.
  destruct (above x ltac:(unfold reserved,cc,cc_at in *; lia)) as [X|X].
  - destruct (proj1 (Layout x X) b obj B O) as (_ & Array & Box).
    destruct In as [I|(p & q & Q & R)]; [contradiction|specialize (Box p q Q); lia].
  - destruct (apart _ _ _ _ _ _ _ State x (protect_reserved _ _ _ _ _ _ _ X) b obj B O) as (_ & Array & Box).
    destruct In as [I|(p & q & Q & R)]; [contradiction|specialize (Box p q Q); lia].
Qed.

Lemma bigger (L : tracked) x : (forall b, L b -> K b) -> protected_word w a L m arr v x ->
  between s a x \/ protected_word w s L m arr v x.
Proof.
  intros Sub [R|M|Old|n g flag Row R|g Pending R|u b obj p lw Change B O P NZ Read Missing Range].
  - destruct (above x R); auto using protect_reserved.
  - right. now apply protect_metadata.
  - right. now apply protect_frame,inherited.
  - right. eapply protect_data; eassumption.
  - right. destruct Entry as (_ & _ & _ & _ & _ & _ & T & _). rewrite Base in T. fold s in T.
    apply protect_pending with (g:=g); [now rewrite T|exact R].
  - right. rewrite (same_lower _ _ _ _ _ _ _ _ _ Heap (Sub _ B) O P NZ (shadow_safe _ _ _ Change (Sub _ B) O)) in Read.
    eapply (protect_shadow _ _ _ _ _ _ _ v b obj p lw); try eassumption. intros; now split.
Qed.

Lemma wide_apart : protected_apart w a K m arr v.
Proof.
  intros x X. destruct (bigger K x (fun _ H => H) X) as [R|R];
    [exact (proj1 (Layout x R))|exact (apart _ _ _ _ _ _ _ State x R)].
Qed.

Lemma wide_rules : shadow_rules w a K m arr v.
Proof.
  pose proof (shadows _ _ _ _ _ _ _ State) as (Rule & Fn & Opaque & Auth & Away). split.
  2: { split; [exact Fn|]. split; [exact Opaque|]. split; [exact Auth|]. intros x Word Bad.
       destruct (bigger (plain (fun _ => False)) x ltac:(intros; contradiction) Bad) as [R|R].
       - exact (proj2 (proj2 (Layout x R)) Word).
       - exact (Away _ Word R). }
  intros lw b flag Ref. destruct (Rule _ _ _ Ref) as [Redirect Direct]. split; [exact Redirect|].
  intros Eq. destruct (Direct Eq) as (A & Avoid & Sep). split; [exact A|]. split; [|exact Sep].
  intros x Range Word. destruct (bigger (SelectFootprint.plain (fun _ => False)) x ltac:(intros; contradiction) Word) as [R|R].
  - exact (proj1 (proj2 (Layout x R)) _ _ Ref ltac:(lia)).
  - exact (Avoid _ Range R).
Qed.
Lemma wide_storage : private_heap a K m ro arr v.
Proof.
  intros t Map Change.
  set (inside := fun x => (stack s <=? x) && (x <? stack a)).
  set (u := set_bytes (fun x => if inside x then bytes v x else bytes t x) t).
  assert (Small : private_change s v u).
  { destruct Entry as (_ & _ & _ & _ & _ & Limit & T & _). rewrite Base in Limit,T. fold s in Limit,T.
    intros x Out. unfold u. cbn [set_bytes mapped bytes]. rewrite Map. split; [|reflexivity].
    destruct (inside x) eqn:I; [reflexivity|]. apply Change. unfold inside in I.
    rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in I. unfold cc,cc_at in *. lia. }
  pose proof (storage _ _ _ _ _ _ _ State u Map Small) as H.
  pose proof (private_shadow _ _ _ _ _ _ _ (apart _ _ _ _ _ _ _ State) Small) as Initial.
  assert (Agree : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    forall x, shadow_bytes m arr v b obj x -> bytes t x = bytes u x).
  { intros b obj B O x X. now rewrite (shadow_safe _ _ _ Change B O x X),(Initial _ _ B O x X). }
  assert (Same : forall x, ~ between s a x -> bytes t x = bytes u x).
  { intros x Out. unfold u. cbn [set_bytes bytes]. destruct (inside x) eqn:I; [|reflexivity].
    unfold inside in I. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in I. unfold between in Out. lia. }
  assert (Heads : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    forall x, addr b-16 <= x < Z.max (addr b) (r_end obj) -> bytes t x = bytes u x).
  { intros b obj B O x X. apply Same. intro R. destruct (proj1 (Layout x R) b obj B O). lia. }
  constructor.
  - intros b obj B O. apply (header_same u t _ _ _ eq_refl); [intros; apply (Heads _ _ B O); lia|].
    exact (headers_on _ _ _ _ _ H _ _ B O).
  - exact (disjoint_on _ _ _ _ _ H).
  - intros b obj B O x X. rewrite (Heads _ _ B O x ltac:(lia)). exact (payload_on _ _ _ _ _ H _ _ B O x X).
  - exact (mapped_on _ _ _ _ _ H).
  - intros b obj B O. destruct (array_on _ _ _ _ _ H _ _ B O) as [M A]. split; [exact M|].
    unfold aux_address in *. rewrite <- A. f_equal. apply read_at_agree. intros i I. cbn in I. apply (Heads _ _ B O). lia.
  - exact (space_on _ _ _ _ _ H).
  - intros b obj B O p P. pose proof (shadows_on _ _ _ _ _ H _ _ B O _ P) as Old.
    unfold shadow_on in *. destruct (arr b =? 0) eqn:E; [exact Old|]. apply Z.eqb_neq in E.
    cbn zeta. rewrite (same_lower _ _ _ _ _ _ _ _ _ Heap B O P E (shadow_safe _ _ _ Change B O)),
      (same_tag arr v t b obj p P E (fun x A => shadow_safe _ _ _ Change B O x (or_introl A))).
    destruct Old as (L & U & M & Pair & Even & Root).
    rewrite (same_lower _ _ _ _ _ _ _ _ _ Heap B O P E (Initial _ _ B O)) in Even,Root.
    rewrite (same_tag arr v u b obj p P E (fun x A => Initial _ _ B O x (or_introl A))) in Pair.
    split; [exact L|]. split; [exact U|]. split; [exact M|]. split.
    { unfold pair_entry in *. destruct (_ =? 0) in Pair |- *; [exact Pair|].
      cbn zeta in Pair |- *. destruct Pair as (Lo & Align & Hi & First & Second & Addr).
      split; [exact Lo|]. split; [exact Align|]. split; [exact Hi|]. split; [exact First|]. split; [exact Second|].
      rewrite Addr. f_equal. symmetry. apply read_at_agree. intros i I. change (0 <= i < 8) in I.
      apply (Agree _ _ B O). right. exists p,(read_at S64 (bytes v) (arr b+(p-addr b))-1).
      split; [exists obj; repeat split; try tauto; unfold pointer_position in *; lia|lia]. }
    split; [exact Even|].
    eapply (lower_same _ m _ u t _ _ _); [reflexivity|reflexivity| |exact Root].
    intros x X. apply Same. intro R. refine (proj1 (proj2 (Layout _ R)) _ (aux_at m p) _ X).
    exists b,obj,p. split; [exact B|]. split; [exact O|]. split; [exact P|]. split; [exact E|].
    now split.
  - exact (ends_aligned _ _ _ _ _ H).
  - intros b p q B Q. assert (Old : forall d y r, K d -> box_at m arr t d y r -> box_at m arr v d y r).
    { intros d y r D. apply same_box; [reflexivity|]. intros obj O x A. apply (shadow_safe _ _ _ Change D O). now left. }
    destruct (boxes_on _ _ _ _ _ Heap b p q B (Old _ _ _ B Q)) as [Outside Unique].
    split; [exact Outside|]. intros d y r D Y. exact (Unique d y r D (Old _ _ _ D Y)).
  - intros k i Handle. destruct (special_headers _ _ _ _ _ H k i Handle) as (Head & Align & Target & Tag).
    assert (Keep : forall d, d = 8 \/ d = 16 ->
      read_at S64 (bytes t) (addr i-d) = read_at S64 (bytes u) (addr i-d)).
    { intros d D. apply read_at_agree. intros j J. cbn in J. apply Same. intro R.
      apply (proj2 (proj2 (Layout _ R))). exists k,i. split; [exact Handle|lia]. }
    unfold handle_header, header_target, accessible in *. rewrite !Keep by auto. exact (conj Head (conj Align (conj Target Tag))).
  - exact (special_unique _ _ _ _ _ H).
  - intros x Word b obj B O. destruct (special_space _ _ _ _ _ Heap x Word b obj B O)
      as (Out & Array & Boxes). split; [exact Out|]. split; [exact Array|].
    intros p q Box. apply (Boxes p q). eapply same_box; [reflexivity| |exact Box].
    intros r Found y Y. apply (shadow_safe _ _ _ Change B Found). now left.
Qed.

Theorem wide_retained_by : lock_state w (bytes v) (tls s) = released -> retained w a m v K ro arr.
Proof.
  intro Lock. pose proof Entry as (_ & _ & _ & _ & _ & _ & T & _ & Prior & _).
  rewrite Base in T,Prior. fold s in T,Prior. constructor.
  - exact (history _ _ _ _ _ _ _ State).
  - rewrite <- T. exact (locks _ _ _ _ _ _ _ State).
  - rewrite <- T,Lock. intros g Bad. contradiction.
  - exact wide_storage.
  - exact (published _ _ _ _ _ _ _ State).
  - exact wide_apart.
  - exact wide_rules.
  - intros x X. destruct (metadata_intact _ _ _ _ _ _ _ State x X) as [B M].
    rewrite B,M. exact (metadata_intact _ _ _ _ _ _ _ Prior x X).
Qed.
Theorem wide_backed D : slots_at o v -> loan F = lent o -> backed c v ->
  (forall x, stack s + 8 <= x < stack a + 8 -> ~ lent c x -> private D x) ->
  frame_unchanged D s v -> backed o v.
Proof.
  intros Overflow Loan Back Complete Held x X.
  destruct Entry as (_ & _ & _ & Init & _ & Limit & T & _). rewrite Base in Init,Limit,T.
  fold s in Init,Limit,T. rewrite Loan in Init. specialize (Init x X). fold a. rewrite <- Init.
  assert (Dec : lent c x \/ ~ lent c x).
  { unfold lent,cc,cc_at. cbn zeta. lia. }
  destruct Dec as [L|L]; [now apply Back|]. destruct (Z_lt_ge_dec x (stack a+8)) as [Below|Above].
  - apply Held. apply Complete; [|exact L]. split; [|exact Below].
    destruct (Z_lt_ge_dec x (stack s+8)); [|lia]. exfalso. apply L.
    destruct X as [R|R].
    + apply lent_stack. fold s. fold a in R. lia.
    + right. unfold cc,cc_at in *. fold s. now rewrite T.
  - rewrite Init. apply (Overflow x).
    unfold lent,cc,cc_at in X,L. cbn zeta in X,L. fold s in L. fold a in X. unfold stack_end. fold a. lia.
Qed.
End Return.

(** A fixed caller supplies the same [[root]]s through its entry check. *)
Theorem wide_retained w md o c F :
  let a := call_machine o in let s := call_machine c in
  ready w md o -> outer F = a -> entered F w c -> surviving a s -> stack_space w o ->
  forall v m K ro arr, retained w s m v K ro arr ->
  lock_state w (bytes v) (tls s) = released -> retained w a m v K ro arr.
Proof.
  intros a s Ready. exact (wide_retained_by w o c F (entry_frames _ _ _ (fixed_preservation _ _ _ Ready))).
Qed.

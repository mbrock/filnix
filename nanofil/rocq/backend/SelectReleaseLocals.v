(** Returning from a function ends the lifetime of each local object.
    We show that this change leaves the caller's [[capability]] bounds
    and every pointer in its stack map intact. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks Amd64NativeHeap
  Amd64Procedure SelectTerms SelectHeap SelectFootprint SelectRep SelectRuntime SelectRetained SelectContext
  SelectMap SelectMapKeep SelectFramed SelectLocalSpace SelectLifetime.
Import ListNotations.
Local Open Scope Z_scope.

Definition spares_hidden w m t := forall b, hidden (registered_frame w) b ->
  object_region b (m_regions t) = object_region b (m_regions m).

Record released_locals (K : SelectFootprint.tracked) m t : Prop := {
  payload : m_bytes t = m_bytes m;
  aux : m_aux t = m_aux m;
  atomic : atomic_address t = atomic_address m;
  kept_region : forall b, K b -> object_region b (m_regions t) = object_region b (m_regions m);
  dead_region : forall b obj, object_region b (m_regions m) = Some obj -> r_life obj = Freed ->
    object_region b (m_regions t) = Some obj;
  fit_after : objects_fit (m_regions m) -> objects_fit (m_regions t)
}.

Lemma release_all w v (K : SelectFootprint.tracked) ls m : represents_memory w v m ->
  (forall a b, represents_memory w v a -> local_change (local_space w) a b -> represents_memory w v b) ->
  distinct ls (m_regions m) ->
  (forall x b, In (x,Some b) ls -> ~ K b /\ fst (local_space w) <= addr b < snd (local_space w) /\
    exists e, addr b <= e <= snd (local_space w) /\ object_region b (m_regions m) = Some (mkRegion b e Stack Live)) ->
  exists t, invalidate_locals ls m = Some t /\ represents_memory w v t /\ released_locals K m t.
Proof.
  intros Hist Stable. revert m Hist. induction ls as [|[x [b|]] ls IH]; intros m Hist All Known.
  - exists m. split; [reflexivity|]. split; [assumption|]. constructor; auto.
  - destruct All as (_ & New & Rest).
    destruct (Known x b (or_introl eq_refl)) as (Out & [Lo Hi] & e & [Start End] & Found).
    set (dead := mkRegion b (addr b) Stack Freed). set (rs := dead :: remove_region b (m_regions m)).
    assert (Repl : replace_region b dead (m_regions m) = Some rs) by (unfold replace_region; now rewrite Found).
    set (next := mkMem (m_bytes m) rs (m_aux m) (atomic_address m)).
    assert (Other : forall d, d <> b -> object_region d (m_regions next) = object_region d (m_regions m)).
    { intros d Ne. unfold next. cbn [m_regions]. rewrite (object_region_replace _ _ _ _ d Repl eq_refl).
      destruct (oid_eqb d b) eqn:E; [apply oid_eqb_eq in E|]; congruence. }
    assert (Tail : distinct ls (m_regions next)).
    { eapply transport; [exact Rest|]. intros d D (r & R & P). exists r. now rewrite Other by (intro Eq; subst; contradiction). }
    destruct (IH next (Stable _ _ Hist (local_end _ _ _ _ _ Lo Hi Start End Found Repl)) Tail) as (t & Done & Rep & After).
    { intros y d D. rewrite Other; [exact (Known y d (or_intror D))|]. intros ->. apply New.
      exact (in_map snd ls (y,Some b) D). }
    exists t. split.
    + unfold invalidate_locals. cbn [fold_left snd]. rewrite Found. cbn [r_kind r_life]. unfold dead in Repl. rewrite Repl. exact Done.
    + split; [exact Rep|]. destruct After as [Bytes Aux Atomic Keep Dead Fit]. constructor; try assumption.
      * intros d D. rewrite Keep by assumption. apply Other. congruence.
      * intros d obj O Life. apply Dead; [rewrite Other; [exact O|]|exact Life].
        intros ->. rewrite Found in O. injection O as <-. discriminate.
      * intro Before. apply Fit. intros d r At. destruct (oid_eqb d b) eqn:Ne; [apply oid_eqb_eq in Ne; subst d|apply oid_eqb_neq in Ne].
        -- change (object_region b rs = Some r) in At. rewrite (object_region_replace _ _ _ _ b Repl eq_refl), oid_eqb_refl in At.
           injection At as <-. destruct (Before _ _ Found) as [Low High]. cbn [dead r_end] in *. lia.
        -- rewrite Other in At by assumption. now apply Before.
  - apply (IH m Hist All). intros. apply Known with (x:=x0). now right.
Qed.

Section After.
Context {K : tracked} {m t : mem} (Gone : released_locals K m t).
Let Keep := kept_region _ _ _ Gone.
Let Dead := dead_region _ _ _ Gone.

Lemma root ro lw cap : native_root m ro lw cap -> cap = CNone \/ (exists i, cap = object_cap i (ro i) /\ K i) -> native_root t ro lw cap.
Proof.
  intros [|b obj Found] LiveRoot; [constructor|]. econstructor. rewrite Keep; [exact Found|].
  destruct LiveRoot as [Bad|H]; [unfold object_cap in Bad; destruct (ro b); discriminate|destruct H as (i & E & H); unfold object_cap in E; destruct (ro b),(ro i); congruence].
Qed.

Lemma lower ro v lw cap : lower_on K m ro v lw cap -> lower_on K t ro v lw cap.
Proof.
  intros [[[N H]|(b & obj & O & Life & Rest)]|Fn]; [left; left; split; [now apply root|assumption]| |now right].
  left. right. exists b,obj. split; [now apply Dead|now split].
Qed.

Lemma home w ro v lw cap : home_lower w K m ro v lw cap -> home_lower w K t ro v lw cap.
Proof.
  intros [[[N H]|(b & obj & O & Life & Rest)]|Fn]; [left; left; split; [now apply root|assumption]| |now right].
  left. right. exists b,obj. split; [now apply Dead|now split].
Qed.

Lemma heap ro arr v : heap_on K m ro arr v -> heap_on K t ro arr v.
Proof.
  intros [Header Separate Data Map Array Space Shadow Aligned Plain Heads UniqueHandles Away]. constructor.
  10: exact Heads.
  10: exact UniqueHandles.
  10: { intros x Word b obj B At. rewrite Keep in At by assumption.
        destruct (Away x Word b obj B At) as (Out & Arr & Boxes).
        split; [exact Out|]. split; [exact Arr|]. intros a q. unfold box_at. setoid_rewrite (Keep b B). apply Boxes. }
  2: { intros b obj d other B D. rewrite !Keep by assumption. now apply Separate. }
  8: { intros b a q B. unfold box_at. setoid_rewrite (Keep b B). intro Box.
       destruct (Plain b a q B Box) as [Outside Unique]. split.
       - intros d obj x D. rewrite Keep by assumption. apply Outside; assumption.
       - intros d y r D. setoid_rewrite (Keep d D). apply Unique; assumption. }
  all: intros b obj B At; rewrite Keep in At by assumption.
  - now apply Header.
  - rewrite (payload _ _ _ Gone). now apply Data.
  - now apply Map.
  - exact (Array _ _ B At).
  - intros x X d other D. rewrite Keep by assumption. exact (Space _ _ B At x X _ _ D).
  - intros p P. specialize (Shadow _ _ B At p P). unfold shadow_on,aux_at in *. rewrite (aux _ _ _ Gone).
    unfold pair_entry. rewrite (atomic _ _ _ Gone). destruct (arr b =? 0); [exact Shadow|].
    destruct Shadow as (L & U & A & Pair & E & Root).
    split; [exact L|]. split; [exact U|]. split; [exact A|]. split; [exact Pair|]. split; [exact E|now apply lower].
  - exact (Aligned _ _ B At).
Qed.

Lemma earlier arr v lw cap : shadow_ref K t arr v lw cap -> shadow_ref K m arr v lw cap.
Proof.
  intros (b & obj & p & B & O & P & NZ & Read & Eq). exists b,obj,p.
  unfold aux_at in Eq. rewrite (aux _ _ _ Gone) in Eq. rewrite Keep in O by assumption. auto 8.
Qed.

Lemma retained_after w s v ro arr : represents_memory w v t -> retained w s m v K ro arr -> retained w s t v K ro arr.
Proof.
  intros Rep [_ Lock Caches Storage Cache Apart (Rule & Fn & Outside & Auth & Away) Meta]. constructor; try assumption.
  - intros u Map Change. apply heap,Storage; assumption.
  - intros n g flag Row. destruct (Cache _ _ _ Row) as (A & B & Hit). split; [exact A|]. split; [exact B|].
    intros X Y. destruct (Hit X Y) as (Addr & Low & H & Flag & Rest). split; [exact Addr|]. split; [exact Low|].
    split; [exact H|]. split; [exact Flag|]. setoid_rewrite (Keep _ H). exact Rest.
  - intros x X b obj B O. rewrite Keep in O by assumption. unfold box_at. setoid_rewrite (Keep b B). refine (Apart x _ b obj B O).
    destruct X as [R|M|F|id g flag Data Range|g Pending Range|u d r a lw Change D Found Pos NZ Read Out Range];
      [constructor|apply protect_metadata|apply protect_frame|eapply protect_data|eapply protect_pending|]; eauto.
    rewrite Keep in Found by assumption. eapply protect_shadow with (u:=u) (b:=d) (obj:=r) (a:=a) (lw:=lw); try eassumption.
    intros (i & other & Eq & H & Old). apply Out. exists i,other. split; [exact Eq|]. split; [exact H|now rewrite Keep].
  - split.
    2: { split; [intros; apply Fn; now apply earlier|]. split; [intros; apply Outside; now apply earlier|]. split; [exact Auth|].
         intros x Held Word. apply (Away x Held). destruct Word;
           [constructor|apply protect_metadata|apply protect_frame|eapply protect_data|eapply protect_pending|contradiction]; eauto. }
    intros lw b flag Ref.
    destruct (Rule _ _ _ (earlier _ _ _ _ Ref)) as [Redirect Direct]. split; [exact Redirect|].
    intro Eq. destruct (Direct Eq) as (Access & Avoid & Others). split; [exact Access|]. split.
    + intros x Range Word. apply (Avoid x Range). destruct Word;
        [constructor|apply protect_metadata|apply protect_frame|eapply protect_data|eapply protect_pending|contradiction]; eauto.
    + destruct Others as (Handles & Sep & Unique & SameRef). split; [exact Handles|]. split; [intros d cap Other; apply (Sep d cap); now apply earlier|].
      split.
      * intros d obj D R. rewrite Keep in R by assumption. exact (Unique d obj D R).
      * intros d f H. apply (SameRef d f). now apply earlier.
Qed.
Lemma held_after D w c v ro arr : holds D w c m v K ro arr -> holds D w c t v K ro arr.
Proof.
  intros [Same Slots Sep Links Pins Rows]. constructor; try assumption.
  - intros p cap At. apply home. now apply Slots.
  - intros x X. split; [exact (proj1 (Sep x X))|]. intros b obj B O. rewrite Keep in O by assumption. unfold box_at. setoid_rewrite (Keep b B). exact (proj2 (Sep x X) b obj B O).
  - intros i Pin. destruct (Pins i Pin) as [I [r F]]. split; [exact I|]. exists r. now rewrite Keep.
Qed.

Lemma slots_after w v thread floor h origin : all_slots w K m v thread floor h origin ->
  all_slots w K t v thread floor h origin.
Proof.
  intros [Map Words]. split; [exact Map|]. intros p o Link i I.
  eapply classified_more with (K:=K) (v:=v) (m:=m); [intros; now split| |auto|exact (Words _ _ Link i I)].
  intros b obj B O. split; [exact B|]. exists obj. now rewrite Keep.
Qed.

Lemma words_after w ro c pc v o : words_on w K m ro c pc v o -> words_on w K t ro c pc v o.
Proof.
  intros [Regs Pin]. split.
  - assert (Simple : exit_registers K ro m (Returned pc) v o -> exit_registers K ro t (Returned pc) v o).
    { destruct o; try exact (fun H => H). destruct x; try exact (fun H => H).
      intros (A & D & C). split; [exact A|]. split; [exact D|now apply lower]. }
    unfold FileCall.returned_words in Regs |- *. destruct (fn_ret (call_function c));
      try solve [destruct o; try contradiction; destruct Regs as (Flag & Count & Size & Words);
        split; [exact Flag|]; split; [exact Count|]; split; [exact Size|]; intros i x N;
        specialize (Words i x N); destruct x; try exact Words; split; [exact (proj1 Words)|now apply lower, (proj2 Words)]].
    all: unfold FileCall.registers in *. all: repeat match goal with |- context [match ?x with _ => _ end] =>
      destruct x end; try exact Regs; try now apply Simple.
    all: destruct Regs as (Kind & Flag & Addr & Low & Lane); split; [exact Kind|];
      split; [exact Flag|]; split; [exact Addr|]; split; [now apply lower|exact Lane].
  - destruct (FileCall.returned_pointer o); [now apply home|exact I].
Qed.
End After.

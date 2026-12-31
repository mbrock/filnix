(** The adapter calls free without polling. The stack map therefore
    describes the same slots on return. A slot can still name the
    object that free just invalidated. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics ExternalMachine Runtime.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  SelectTerms SelectRep SelectRuntime SelectRetained SelectInv SelectFramed SelectContext SelectFramedSafety
  SelectImport SelectIndirectLink SelectFree SelectFreeHeap SelectFreeExit SelectMap SelectMapKeep SelectMapStack.
From Backend Require Import Regs SelectStack Amd64AuditRegisters SelectIndirectExit SelectFlow SelectAdapterStep.
From Backend Require SelectRebind SelectGenericSend.
Import ListNotations.
Local Open Scope Z_scope.

Lemma no_publication w : may_publish w implementation = false /\
  may_publish w "pizlonated2ET1065"%string = false.
Proof. now split. Qed.

(** The file records the callee's stack after the push. The helper
    convention compares the caller's registers before the push and
    after the return. Both conventions preserve the same stack words. *)
Lemma adapter_convention inner pc u v k : call_machine inner = push_address u k ->
  8 <= stack u -> top (call_machine inner) = top u -> restored inner pc v ->
  (forall a, stack_word u 0 None a -> same_word u v a) -> thread_call 0 None u v.
Proof.
  intros Entry Low Top (_ & Stack & BP & Saved & Link) Words.
  rewrite Entry in Top,Stack,BP,Saved,Link. rewrite pushed_stack in Stack by exact Low.
  replace (stack u - 8 + 8) with (stack u) in Stack by lia.
  rewrite wrap_small in Stack by apply get_reg_range.
  split; [constructor; [|exact Words]|].
  - intros r Keep. destruct r; try solve [exfalso; apply Keep; cbn; tauto].
    all: first [exact Stack | exact BP | exact (Saved HRbx ltac:(cbn; tauto)) |
      exact (Saved HR12 ltac:(cbn; tauto)) | exact (Saved HR13 ltac:(cbn; tauto)) |
      exact (Saved HR14 ltac:(cbn; tauto)) | exact (Saved HR15 ltac:(cbn; tauto))].
  - exact (eq_trans Link Top).
Qed.

Theorem delivered w o F D inner u p v m' args thread :
  let s := call_machine inner in let base := outer F in let W := rebind w D in
  let K := kept F in let ro := readonly F in let arr := arrays F in
  base = call_machine o -> mapped s = mapped u -> top s <> 0 ->
  valid_context w F inner -> entered_generic F w inner args -> registered_generic w thread inner F D ->
  adapter_return w o F D inner u p v m' ->
  lock_state w (bytes v) (tls base) = released /\ callers_linked W base s v /\ retained W base m' v K ro arr /\
  (forall x, loan F x -> mapped v x = mapped base x) /\ word_at v (tls base) = limit base /\
  returned_slots W F inner v K m' /\
  holds D W inner m' v K ro arr.
Proof.
  intros s base W K ro arr Base Map NZ (Old & _ & _ & Shape & Words & Rows)
    (_ & _ & _ & Back & Limit & TLS & High & Heap & Released & _)
    ((_ & Number & _ & Typed & Space & Hide & _) & _ & _ & _ & Pins & HPins)
    (Free & _ & Mapped & (_ & Stack & _ & _ & Top) & _ & _ & _ & _ & Lock & History &
     (_ & _ & _ & Shadow & Protect & Sep & Storage) & Same & Meta & Frames & Bound & Cache).
  fold s base K ro arr in Old,Shape,Words,Rows,Back,Limit,TLS,High,Heap,Stack,Top,Lock,Frames,Bound,Typed.
  rewrite <- Map in Mapped.
  fold s in Released. rewrite Released in Lock. split; [now rewrite <- TLS|].
  assert (Link : top_link base s = top s) by (unfold top_link; rewrite <- TLS; reflexivity).
  rewrite Link in Shape,Words,Rows.
  destruct (free_callers w o s s v K _ _ _ ltac:(now rewrite <- Base) ltac:(lia) eq_refl
    ltac:(now rewrite <- Base) Frames Meta Free ltac:(rewrite <- Base; lia) ltac:(rewrite <- Base; now split)) as [New Slots].
  rewrite <- Base in New.
  destruct Frames as [Frames Arrays].
  assert (Preserve : forall a b, frame_chain s (top s) (word_at s (top s+8)) a b ->
    same_word s v a /\ same_word s v (a+8) /\
      (listed w b (word_at s b) -> forall i, ordinary s (word_at s b) i -> same_word s v (a+16+8*i))).
  { intros a b Path. specialize (Frames (word_at s (top s+8)) a b). rewrite <- Base,<- TLS in Frames.
    destruct (Frames Path ltac:(pose proof (proj1 (Old _ _ Path)); lia)) as [A [B C]].
    split; [exact A|]. split; [apply B; right; rewrite no_hole; discriminate|exact C]. }
  split; [exact New|]. split.
  { destruct Heap as [_ _ _ Private Data Apart Rules Info]. constructor.
    - exact History.
    - change (coherent v (lock_state w (bytes v) (tls base))). rewrite <- TLS,Lock. repeat split; try constructor; easy.
    - change (caches_apart base (lock_state w (bytes v) (tls base))). rewrite <- TLS,Lock. intros a Bad. contradiction.
    - rewrite Base in Private |- *. exact (Storage o eq_refl Private).
    - exact (cache_effect_after _ _ _ _ _ _ _ _ _ Free Cache Data).
    - rewrite Base in Apart |- *. apply (Protect o eq_refl). now apply SelectRebind.apart_same.
    - rewrite Base in Rules |- *. apply (Shadow o eq_refl). now apply SelectRebind.rules_same.
    - exact (keep_metadata _ _ _ _ Info Meta). }
  split; [intros x X; rewrite Mapped; now apply Back|]. split; [rewrite <- TLS,Bound; exact Limit|].
  split.
  - split.
    2: { split; [|intros k i _ H; exact H]. intros b _ id obj EqId Live Found. split; [exact Live|].
         destruct (region_after _ _ _ _ _ Free Found) as [R|(_ & _ & R)]; eauto 7. }
    assert (Head : top_link base v = top s) by (unfold top_link; rewrite <- TLS; exact Top).
    fold base. rewrite Head. split; [|exact (proj1 Slots)].
    pose proof (helper_map w o s v K K (call_memory inner) m' (word_at s (top s+8))) as Keep.
    cbn zeta in Keep. rewrite <- Base,Link in Keep.
    destruct Keep as [[End Map'] _].
    + split; [eapply lower_floor; [|exact Shape]; lia|exact Words].
    + exact Meta.
    + intros a b Path. destruct (Preserve _ _ Path) as [A [B C]]. auto.
    + intro H. rewrite (proj2 (proj1 (proj2 (Preserve _ _ (current _ _ _ H))))).
      exact (proj1 (proj2 (proj2 (proj2 Shape _ _ (current _ _ _ H))))).
    + intros x obj Live Found. split; [exact Live|]. destruct (region_after _ _ _ _ _ Free Found) as [R|(_ & _ & R)]; eauto.
    + auto.
    + pose proof (proj1 (proj2 (Preserve _ _ (current _ _ _ NZ)))) as Origin.
      rewrite (proj1 Origin). split; [exact End|]. intros a b Path. split.
      * rewrite Stack. eapply Z.le_trans; [apply Z.mod_le; [pose proof (get_reg_range S64 RSP s); unfold stack; lia|easy]|].
        rewrite <- (proj1 Origin) in Path. exact (proj1 (New _ _ Path)).
      * exact (proj2 (Map' _ _ Path)).
  - constructor; [exact Same| |exact (Sep o eq_refl Space)| | |exact Hide| ].
    + intros x cap At. replace (word_at v x) with (word_at s x).
      * exact (lower_after w _ _ _ _ _ _ _ _ _ Free Meta (Typed _ _ At)).
      * symmetry. apply read_at_agree. intros i I. cbn in I. apply Same, (proj1 (Number _ _ At)). lia.
    + intros a b Path. fold s in Path. unfold linked_frame,saved_origin in Path. rewrite (proj2 (Z.eqb_neq _ _) NZ) in Path.
      destruct (Preserve _ _ Path) as [[A _] [[B _] _]]. split; [exact A|]. split; [exact B|].
      intros q (i & I & Valid & Loc). rewrite <- Base,<- TLS in Arrays.
      apply (Arrays a b Path ltac:(pose proof (proj1 (Old _ _ Path)); lia) (proj1 (proj2 (proj2 (Old _ _ Path))))).
      * exists i. split; [exact I|]. split; [eapply SelectAuxKeep.lower_floor; [|exact Valid]; fold s; lia|exact Loc].
      * rewrite TLS. exact (proj1 (proj2 (proj2 (proj1 Rows _ _ Path) i I)) q Loc).
    + intros i Pin. destruct (proj1 (Pins i) Pin) as [_ [Live [obj Found]]]. split; [exact Live|].
      destruct (region_after _ _ _ _ _ Free Found) as [R|(_ & _ & R)]; eauto.
    + intros k i Pin. exact (proj2 (proj1 (HPins k i) Pin)).
Qed.

(** An integer argument supplies a null lower. A pointer argument
    supplies its own lower, even if it names a freed object. *)
Lemma first_lower F w inner args r p words :
  entered_generic F w inner args ->
  indirect_call_conv (free_signature free_name) r args (call_arguments inner) = Some (Converted [WPtr p] words) ->
  exists lw, home_lower w (kept F) (call_memory inner) (readonly F) (call_machine inner) lw (ptr_cap p).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Packet) Convert.
  destruct args as [|[k src] args]; [discriminate|]. destruct (call_arguments inner) as [|x xs]; [contradiction|].
  destruct Packet as [(data & aux & _ & Desc) _]. destruct k,x; cbn [SelectGenericSend.describes] in Desc; try contradiction;
    injection Convert as <- _; exists aux; cbn [ptr_cap]; [apply null_home|apply null_home|]; tauto.
Qed.

Theorem adapter_exit w o F D inner u p v m args thread site words :
  let s := call_machine inner in let W := rebind w D in
  outer F = call_machine o -> mapped s = mapped u -> top s <> 0 ->
  valid_context w F inner -> entered_generic F w inner args -> registered_generic w thread inner F D ->
  fn_ret (call_function inner) = RVoid -> (forall ds, site_result site <> CTuple ds) ->
  indirect_call_conv (free_signature free_name) (site_result site) args (call_arguments inner) = Some (Converted [WPtr p] words) ->
  adapter_return w o F D inner u p v m ->
  (objects_fit (m_regions m) /\ freed_empty (m_regions m)) /\
  exists result, returned_at F W inner (continuation F) v site result m false.
Proof.
  intros s W Base Map NZ Ctx Entry Reg Void Scalar Convert Return.
  destruct (delivered w o F D inner u p v m args thread Base Map NZ Ctx Entry Reg Return)
    as (Lock & Links & Heap & Back & Limit & Slots & Held).
  destruct Return as (Free & _ & _ & Rest & _ & Clear & Size & Cell & _).
  split.
  - destruct (first_lower _ _ _ _ _ _ _ Entry Convert) as [lw Root].
    destruct Entry as (_ & _ & _ & _ & _ & _ & _ & Old & _ & _ & _ & _ & _ & Fit & Empty & _).
    refine (bounds_after _ _ _ _ _ (arrays F) _ _ _ Root _ Free Fit Empty).
    apply (storage _ _ _ _ _ _ _ Old); [reflexivity|intros; now split].
  - exists (match site_result site with CVoid => RetVoid | CResult _ k => Ret (receive k 0 CNone) | _ => RetVoid end).
    exists (kept F),(readonly F),(arrays F). split; [exact Rest|]. split; [exact Links|].
    pose proof (SelectBank.freeing W _ _ (free_res_lifetime _ _ _ _ Free)) as Reserve.
    split; [|exact (conj Heap (conj Lock (conj Back (conj Limit (conj Slots (conj Held Reserve))))))].
    exists RetVoid. split; [exact Clear|]. split; [exact Size|]. exists 0,0,CNone.
    split; [exact Cell|]. split; [apply null_home; reflexivity|]. rewrite Void. split; [now repeat split|].
    destruct (site_result site) as [|d k|ds]; try reflexivity. exfalso. now apply (Scalar ds).
Qed.

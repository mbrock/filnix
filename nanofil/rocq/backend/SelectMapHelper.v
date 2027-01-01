(** A helper can collect the heap using an [[origin]] passed in a
    register. The caller can resume with a different origin in its
    frame. Both records describe the same ordinary slots. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64StaticUsesLines Amd64File Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectRuntime
  SelectStack SelectReturn SelectRetained SelectInv SelectMap SelectMapChain SelectMapOuter SelectMapOrigin
  SelectMapKeep SelectMapActive SelectAuxOrigin.
From Backend Require SelectAuxKeep SelectLocalTrace SelectLocalHomes SelectLocalState SelectAuxRow.
Import ListNotations.
Local Open Scope Z_scope.

Lemma scan_argument w K m u v thread floor h origin :
  top v = h -> bytes v = bytes u -> mapped v = mapped u ->
  all_slots w K m u thread floor h origin ->
  all_slots w (scanned w K v origin m) m u thread floor h origin.
Proof.
  intros Top B M [Shape Words]. split; [exact Shape|]. intros p o Link i I.
  enough (Slot : traced_slot w v origin (word_at u (p+16+8*i))).
  { destruct (Words p o Link i I) as [Zero|[(id & obj & Eq & Keep & Obj)|[Fn|[Marker|[Opaque|(k & id & Keep & Eq)]]]]].
    - now left.
    - right. left. exists id,obj. split; [exact Eq|]. split; [split; [exact Keep|]|exact Obj].
      apply SelectRuntime.direct. now rewrite Eq.
    - right. right. now left.
    - right. right. right. now left.
    - right. right. right. right. now left.
    - right. right. right. right. right. exists k,id. split; [split; [exact Keep|]|exact Eq]. left. now rewrite Eq. }
  destruct (proj2 Shape p o Link) as (_ & _ & _ & _ & NZ & _ & Listed & _ & _ & _ & _ & Slots).
  exists p,o. split.
  - clear I NZ Listed Slots. unfold linked_frame. rewrite Top. induction Link as [N|q r Path IH N]; [now constructor|].
    pose proof (parent _ _ _ _ _ IH ltac:(unfold word_at; rewrite B; exact N)) as Next.
    unfold word_at in Next. now rewrite B in Next.
  - unfold ordinary,accessible,word_at in *. rewrite B. split; [exact NZ|]. split; [exact Listed|].
    exists i. rewrite M. split; [exact I|split; [now apply Slots|reflexivity]].
Qed.

(** The public call supplies the collector's map. The active [[frame]]
    may belong to a private body that shares the public thread. *)
Theorem collect_map_by w md os rt (a : addresses rt (output_lines os)) c inner s l u v K ro arrays pl rc which origin :
  let base := call_machine c in let h := top_link base u in let f := lf_fn (lc_frame l) in
  validated md -> preservation w md c -> origin_links w rt -> tls (call_machine inner) = tls base ->
  scan_shape w u (tls base) (stack u) h (word_at u (h+8)) -> In (IFunc f) md ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> active_frame w md os a inner s l u -> retained_on w md c l u K ro arrays ->
  mapped_slots w base K (lc_mem l) u -> top v = h -> bytes v = bytes u -> mapped v = mapped u ->
  In which ["n"%string;"c"%string] -> symbol_address rt (origin_label (name_text (fn_name f)) which) = Some origin ->
  mapped_slots w base (scanned w K v origin (lc_mem l)) (lc_mem l) u /\
  ((forall b, lf_at (lc_frame l) <> Enter b None) -> SelectLocalState.live w md c l u ->
    local_roots w md c l u K ro -> local_roots w md c l u (scanned w K v origin (lc_mem l)) ro).
Proof.
  intros base h f Valid Ready Origins Thread Shape Fn Plan Ctx Framed State Heap (Outer & Words & Arrays) Top B M Kind Addr.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS).
  unfold base in Thread. rewrite Thread in TLS.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & r & P & C & Body).
  unfold f in *. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  destruct (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed) as (old & Which & Symbol).
  assert (Link : h = frame_link rc s).
  { unfold h,base,top_link. rewrite <- TLS. fold (top_link s u). now rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed. }
  rewrite <- Link in Symbol. pose proof (metadata_at _ _ _ _ _ _ _ _ Heap) as Meta.
  pose proof (loaded_origin_by _ _ _ _ _ _ _ _ _ Ready Origins Meta Fn Plan Which Symbol) as Old.
  pose proof (loaded_origin_by _ _ _ _ _ _ _ _ _ Ready Origins Meta Fn Plan Kind Addr) as New.
  pose proof (switch_origin _ _ _ _ _ _ _ _ _ _ Old New (conj Shape Words)) as Passed.
  split.
  2: { intros At Live [Exclude Homes]. split; [intros x n b X Y Z; exact (Exclude x n b X Y (proj1 Z))|].
       refine (SelectLocalTrace.trace_homes w md c l u v K ro arrays origin origin pl rc s (proj1 (body_frame _ _ _ _ _ Body)) Valid Fn Plan Ctx At Live Homes
         (retained_heap _ _ _ _ _ _ _ _ Heap) B M _).
       intros Any F.
       pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
       assert (Pos : 0 < h).
       { rewrite Link. pose proof (proj1 (exit_link _ _ _ Area F)). pose proof (exit_low _ _ _ Area).
         unfold frame_link,at_slot. lia. }
       fold base in Link |- *. rewrite <- Link. split; [unfold linked_frame; rewrite Top; constructor; lia|].
       split; [exact New|]. split.
       - apply (proj1 (SelectAuxRow.mapped_rows _ _ _ _ _ _ _ ) (switch_aux _ _ _ _ _ _ _ _ _ Old New Arrays)). constructor; lia.
       - pose proof (get_reg_range S64 RSP s). unfold stack. lia. }
  split; [exact Outer|]. split.
  - exact (proj2 (switch_origin _ _ _ _ _ _ _ _ _ _ New Old (scan_argument _ _ _ _ _ _ _ _ _ Top B M Passed))).
  - destruct (switch_aux _ _ _ _ _ _ _ _ _ Old New Arrays) as [Rows Cover].
    eapply switch_aux; [exact New|exact Old|]. split; [|exact Cover].
    eapply scan_aux; [|exact Top|exact B|exact M|exact (proj1 Passed)|exact Rows].
    pose proof (get_reg_range S64 RSP base). unfold stack. lia.
Qed.

(** A helper can add objects to the retained set. Its caller still
    needs every older slot, including the ones above the stack loan. *)
Theorem resume_map_by w md os rt (a : addresses rt (output_lines os)) c inner s l u t K ro arrays pl rc next (K' : SelectFootprint.tracked) :
  let base := call_machine c in let h := top_link base u in let f := lf_fn (lc_frame l) in
  preservation w md c -> origin_links w rt -> tls (call_machine inner) = tls base ->
  scan_shape w u (tls base) (stack u) h (word_at u (h+8)) -> In (IFunc f) md ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> active_frame w md os a inner s l u -> retained_on w md c l u K ro arrays ->
  mapped_slots w base K (lc_mem l) u -> helper_prefix c u -> metadata_kept w u t ->
  row_storage w u t h (word_at u (h+8)) -> accessible S64 (h+8) t = true ->
  (forall p o, frame_chain u h (word_at u (h+8)) p o -> stack u <= p -> listed w o (word_at u o) ->
    forall q, aux_storage u (stack base+8) p o q -> aux_apart (tls base) q -> same_word u t q) ->
  lf_fn (lc_frame next) = f -> active_frame w md os a inner s next t ->
  (forall b, K b -> K' b) -> (forall k i, handles K k i -> handles K' k i) -> mapped_slots w base K' (lc_mem l) t.
Proof.
  intros base h f Ready Origins Thread Shape Fn Plan Ctx Framed State Heap (Outer & Words & Arrays)
    (Range & NZ & Low & ls & Prefix) Meta Keep Read Kept Same After Grow Handles.
  pose proof (metadata_at _ _ _ _ _ _ _ _ Heap) as Start.
  destruct (entry_frames _ _ _ Ready) as [first Roots].
  split.
  - eapply helper_outer; [exact (proj1 (proj1 (proj1 (import_map _ _ _ _) Roots)))|exact (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap))|
      exact Outer|exact Start|exact Range|exact NZ|exact Low|exact Prefix|exact Keep].
  - assert (Later : all_slots w K' (lc_mem l) t (tls base) (stack u) h (word_at u (h+8))).
    { eapply helper_map; [exact (conj Shape Words)|exact Meta|exact Keep|auto| |exact Handles].
      intros b obj Member At. split; [now apply Grow|now exists obj]. }
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (links & Chain & _).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS).
    unfold base in Thread. rewrite Thread in TLS.
    assert (Link : forall q v, lf_fn (lc_frame q) = f -> active_frame w md os a inner s q v ->
      top_link base v = frame_link rc s /\ exists which, In which ["n"%string;"c"%string] /\
        symbol_address rt (origin_label (name_text (fn_name f)) which) = Some (word_at v (frame_link rc s+8))).
    { intros q v Eq Active. rewrite <- Eq in Plan,Ctx |- *. split.
      - destruct (here _ _ _ _ _ _ _ _ Active) as (p & r & P & C & Body).
        rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
        unfold base,top_link. rewrite <- TLS. fold (top_link s v). now rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed.
      - exact (current_origin _ _ _ _ _ _ _ _ Active _ _ Plan Ctx Framed). }
    destruct (Link _ _ eq_refl State) as [Head (old & X & Before)].
    destruct (Link _ _ Same After) as [End (new & Y & Now)].
    rewrite End,<- Head. rewrite <- Head in Before,Now.
    assert (Last : metadata_kept w base t).
    { intros x M. destruct (Start x M), (Meta x M). unfold base. split; congruence. }
    pose proof (loaded_origin_by _ _ _ _ _ _ _ _ _ Ready Origins Last Fn Plan X Before) as Old.
    pose proof (loaded_origin_by _ _ _ _ _ _ _ _ _ Ready Origins Last Fn Plan Y Now) as New.
    split; [exact (proj2 (switch_origin _ _ _ _ _ _ _ _ _ _ Old New Later))|].
    eapply switch_aux; [exact Old|exact New|].
    eapply SelectAuxKeep.keep_rows; [exact Shape|exact Arrays|exact Meta|exact Keep|exact Kept| |exact Handles].
    intros b obj Kept' At. split; [now apply Grow|now exists obj].
Qed.

Theorem collect_map w md os rt (a : addresses rt (output_lines os)) c s l u v K ro arrays pl rc which origin :
  let base := call_machine c in let h := top_link base u in let f := lf_fn (lc_frame l) in
  validated md -> ready w md c -> origin_links w rt -> backed c u -> In (IFunc f) md ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> active_frame w md os a c s l u -> retained_on w md c l u K ro arrays ->
  mapped_slots w base K (lc_mem l) u -> top v = h -> bytes v = bytes u -> mapped v = mapped u ->
  In which ["n"%string;"c"%string] -> symbol_address rt (origin_label (name_text (fn_name f)) which) = Some origin ->
  mapped_slots w base (scanned w K v origin (lc_mem l)) (lc_mem l) u /\
  ((forall b, lf_at (lc_frame l) <> Enter b None) -> SelectLocalState.live w md c l u ->
    local_roots w md c l u K ro -> local_roots w md c l u (scanned w K v origin (lc_mem l)) ro).
Proof.
  intros base h f Valid Ready Origins Back Fn Plan Ctx Framed State Heap Slots.
  exact (collect_map_by w md os rt a c c s l u v K ro arrays pl rc which origin Valid
    (fixed_preservation _ _ _ Ready) Origins eq_refl
    (proj1 (active_shape _ _ _ _ _ _ _ _ _ _ _ _ Valid Ready Origins Back Fn State Heap (proj1 Slots)))
    Fn Plan Ctx Framed State Heap Slots).
Qed.

(** A fixed call supplies both the active frame and the public map. *)
Theorem resume_map w md os rt (a : addresses rt (output_lines os)) c s l u t K ro arrays pl rc next (K' : SelectFootprint.tracked) :
  let base := call_machine c in let h := top_link base u in let f := lf_fn (lc_frame l) in
  validated md -> ready w md c -> origin_links w rt -> backed c u -> In (IFunc f) md ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> active_frame w md os a c s l u -> retained_on w md c l u K ro arrays ->
  mapped_slots w base K (lc_mem l) u -> helper_prefix c u -> metadata_kept w u t ->
  row_storage w u t h (word_at u (h+8)) -> accessible S64 (h+8) t = true ->
  (forall p o, frame_chain u h (word_at u (h+8)) p o -> stack u <= p -> listed w o (word_at u o) ->
    forall q, aux_storage u (stack base+8) p o q -> aux_apart (tls base) q -> same_word u t q) ->
  lf_fn (lc_frame next) = f -> active_frame w md os a c s next t ->
  (forall b, K b -> K' b) -> (forall k i, handles K k i -> handles K' k i) -> mapped_slots w base K' (lc_mem l) t.
Proof.
  intros base h f Valid Ready Origins Back Fn Plan Ctx Framed State Heap Slots.
  exact (resume_map_by w md os rt a c c s l u t K ro arrays pl rc next K'
    (fixed_preservation _ _ _ Ready) Origins eq_refl
    (proj1 (active_shape _ _ _ _ _ _ _ _ _ _ _ _ Valid Ready Origins Back Fn State Heap (proj1 Slots)))
    Fn Plan Ctx Framed State Heap Slots).
Qed.

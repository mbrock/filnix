(** A caller sees both results of a call at the same IR step. The
    machine writes them one at a time. We first describe the store
    after both writes, so neither intermediate state needs to expose
    a partially updated IR environment. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64AllocatedHome Amd64AuditDecode Amd64File Located LocatedAllocation Gimso SelectRep SelectStack SelectCall
  SelectInv SelectFragment SelectMoves SelectSpill SelectImportLane SelectDriver SelectFile SelectRelease.
From Backend Require SelectRuntime SelectRetained SelectForwardWindow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma bind_two ge sy f st b src arg caller cs m fuel d e k j x y v out :
  let lo := allocated_layout sy in let pm := lo_place lo (lf_fn caller) in
  fn_ret f = RTuple [k;j] ->
  value_x ge (view (lo_place lo f) st) k src = Some x ->
  value_x ge (view (lo_place lo f) st) j arg = Some y ->
  word_at_class k x = Some x -> word_at_class j y = Some y ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  In (e,j) (pm_temps pm) -> (forall t, In (e,t) (pm_temps pm) -> t = j) ->
  read_temp pm out d k = Some x -> read_temp pm out e j = Some y ->
  (forall h, h <> pm_home pm d -> h <> pm_home pm e -> out h = refresh (lf_store caller) v h) ->
  lstep ge lo (mkLConfig (mkLFrame f st [] None (Exec b [] (JRets [src;arg])))
    ((caller,mkPending (CTuple [(d,k);(e,j)]) None)::cs) m fuel)
    (mkLConfig (with_store caller out) cs m fuel).
Proof.
  intros lo pm Sig X Y CastX CastY D OnlyD E OnlyE ReadD ReadE Other.
  set (old := view pm (lf_store caller)).
  eapply lstep_return with (s1:=refresh (lf_store caller) v)
    (c':=mkConfig (Semantics.mkFrame (lf_fn caller) (put e y (put d x old))
      (lf_locals caller) (lf_doomed caller) (lf_at caller)) (callers_of lo cs) m fuel);
    [apply step_next|reflexivity|apply refresh_loses|].
  - cbn -[value_x view word_at_class]. rewrite Sig.
    cbn -[value_x view word_at_class] in X,Y |- *. rewrite X,Y.
    unfold return_step. cbn -[view word_at_class]. unfold returned_env.
    cbn -[view word_at_class]. rewrite CastX. cbn -[view word_at_class]. now rewrite CastY.
  - change (writes pm [d;e] old (put e y (put d x old)) (refresh (lf_store caller) v) out).
    split.
    + intros n t InT Write. rewrite !lookup_put_name in *.
      destruct (name_eqb n e) eqn:B.
      * apply name_eqb_true in B. subst n. now rewrite (OnlyE t InT).
      * destruct (name_eqb n d) eqn:A.
        -- apply name_eqb_true in A. subst n. now rewrite (OnlyD t InT).
        -- apply name_eqb_false in A,B. destruct Write as [[->|[->|[]]]|Changed]; congruence.
    + intros h Free. apply Other; intro Eq.
      * exact (Free d k D (or_introl (or_introl eq_refl)) (or_introl Eq)).
      * exact (Free e j E (or_introl (or_intror (or_introl eq_refl))) (or_introl Eq)).
Qed.

Lemma result_registers_excluded r : home_register r <> RCX /\ home_register r <> RDX.
Proof. destruct r; split; discriminate. Qed.

(** If the allocator could choose RCX for the first result, a caller
    receiving two different words would lose the second one. *)
Lemma first_clobbers_second t : get_reg S64 RDX t <> get_reg S64 RCX t ->
  get_reg S64 RCX (set_reg S64 RCX (get_reg S64 RDX t) t) <> get_reg S64 RCX t.
Proof. rewrite get_set_reg_same by reflexivity. rewrite wrap_small by apply get_reg_range. auto. Qed.

Section Save.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)).
Let lo := layout_of md.

(** The IR has already assigned both results. Each machine store must
    preserve the bounds the caller needs in that final state. Neither
    a stack slot nor an allocated register can overwrite RCX. *)
Lemma save_long c lf cs m fuel s rc pl st after out t d reg :
  let pm := lo_place lo (lf_fn lf) in let next := mkLConfig (with_store lf out) cs m fuel in
  let at_store := fun xs => mkLConfig (with_store lf xs) cs m fuel in
  SelectRuntime.ready w md c ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some rc ->
  active_frame w md os a c s (at_store st) t -> long_home pm rc d ->
  changes st after (pm_home pm d) -> after (pm_home pm d) = CWord (WInt (get_reg S64 reg t)) ->
  out (pm_home pm d) = after (pm_home pm d) -> reg = RDX \/ reg = RCX ->
  exists v, moves a c lo next t (rstore_key rc (match reg with RDX => "rdx" | _ => "rcx" end) (KTmp d)) v /\
    active_frame w md os a c s (at_store after) v /\ get_reg S64 RCX v = get_reg S64 RCX t /\
    mapped v = mapped t /\ local_bytes s t v /\ keeps_bounds rc s out t v /\ (forall i, i mod 8 = 0 -> (forall n k, In (n,k) (pm_temps pm) -> ~ occupies pm n k (HSlot i)) -> contents s v i = contents s t i).
Proof.
  intros pm next at_store Ready Plan Ctx State (Wide & Class & _ & Home) Other Cell Final Which.
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
  cbn [at_store lc_frame with_store lf_fn lf_store] in A,B,Body.
  rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  unfold rstore_key. destruct (nm_find d (rc_reg rc)) as [r|] eqn:Dest.
  - destruct Home as (Home & Saved). rewrite Home in Other,Cell. rewrite Wide. eexists. split.
    + eapply decoded_move with (i:=IMov S64 (SReg reg) (home_register r));
        [auto|destruct Which as [->| ->]; destruct r; reflexivity|intros; discriminate|reflexivity].
    + split.
      * eapply keep_frame_local; [exact Ready|exact State| |reflexivity|reflexivity|reflexivity|intros x Away; reflexivity].
        exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
        refine (register_write pm rc s _ _ after r _ Body Other _ Saved).
        rewrite Cell,wrap_small by apply get_reg_range. reflexivity.
      * split; [destruct r; reflexivity|]. repeat split; intros; reflexivity.
  - destruct Home as (e & At & Home). rewrite Home in Other,Cell,Final.
    assert (Good : slot_ok rc s t e).
    { assert (Eq : pm = allocated_placement (lf_fn lf) pl rc).
      { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
      rewrite Eq in Class,Home. exact (slots _ _ _ _ _ _ _ _ State pl rc d _ e Plan Ctx Class (or_introl (eq_sym Home))). }
    unfold slot_store,with_slot. rewrite At. eexists. split.
    + exact (save_slot a c lo next s (bounds_at _ _ _ _ _ _ _ _ State) rc t e (match reg with RDX => "rdx" | _ => "rcx" end) reg
        ltac:(destruct Which as [->| ->]; reflexivity) Good (proj1 Frame)).
    + split.
      * eapply keep_frame_local; [exact Ready|exact State| |reflexivity|reflexivity|reflexivity|exact (private_slot _ _ _ _ _ Good Frame)].
        exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
        refine (spill pm rc s _ _ after e _ Body Other _ (slot_range _ _ _ _ Good)
          (slot_align _ _ _ _ Good) (slot_clear _ _ _ _ Good)).
        rewrite Cell,wrap_small by apply get_reg_range. reflexivity.
      * split; [reflexivity|]. split; [reflexivity|]. split; [exact (private_slot _ _ _ _ _ Good Frame)|].
        split.
        -- intros i Al Away. apply spill_other; [|exact Al|exact (slot_align _ _ _ _ Good)].
          intros ->. destruct Away as [Free|[k Eq]]; [exact (Free d At)|congruence].
        -- intros i Al Free. apply spill_other; [|exact Al|exact (slot_align _ _ _ _ Good)].
           intro Eq. subst i. apply (Free d L Class). left. auto.
Qed.

Lemma save_both ge c lf cs m fuel s rc pl v t x y first out :
  let pm := lo_place lo (lf_fn lf) in let next := mkLConfig (with_store lf out) cs m fuel in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) t)) cs m fuel in
  SelectLocalState.live w md c next v -> program_ok md ge -> SelectRuntime.ready w md c -> SelectRuntime.origin_links w rt ->
  In (IFunc (lf_fn lf)) md -> frame_ready next -> SelectForwardWindow.vacant (lf_fn lf) (lf_at lf) ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl -> allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some rc ->
  active_frame w md os a c s fresh t -> backed c t -> SelectRetained.resident w md c next v ->
  bytes t = bytes v -> mapped t = mapped v -> get_reg S64 RBP t = get_reg S64 RBP v ->
  long_home pm rc x -> long_home pm rc y -> pm_home pm x <> pm_home pm y ->
  changes (refresh (lf_store lf) t) first (pm_home pm x) -> first (pm_home pm x) = CWord (WInt (get_reg S64 RDX t)) ->
  changes first out (pm_home pm y) -> out (pm_home pm y) = CWord (WInt (get_reg S64 RCX t)) ->
  forall g, exists mid u, moves a c lo next (tested g t) (rstore_key rc "rdx" (KTmp x)) mid /\
    get_reg S64 RCX mid = get_reg S64 RCX t /\ moves a c lo next mid (rstore_key rc "rcx" (KTmp y)) u /\
    backed c u /\ (exists parent, active_frame w md os a c parent next u) /\ SelectRetained.resident w md c next u /\ SelectLocalState.live w md c next u.
Proof.
  intros pm next fresh Alive Program Ready Origins Member Control Empty Plan Ctx State Back Roots Bytes Map BP X Y Ne DX CX DY CY g.
  assert (Frame : forall st z, active_frame w md os a c s (mkLConfig (with_store lf st) cs m fuel) z -> frame rc s z).
  { intros st z Active. destruct (here _ _ _ _ _ _ _ _ Active) as (q & r & A & B & Body).
    cbn [lc_frame with_store lf_fn] in A,B. rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
    exact (body_frame _ _ _ _ _ Body). }
  assert (Flags : active_frame w md os a c s fresh (tested g t)).
  { eapply keep_frame_local; [exact Ready|exact State| |reflexivity|reflexivity|reflexivity|intros i Away; reflexivity].
    destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body). exists q,r. split; [exact A|]. split; [exact B|].
    eapply preserve_body; [|exact Body]. split; [reflexivity|]. split; [reflexivity|]. intros rr _ _. reflexivity. }
  destruct (save_long c lf cs m fuel s rc pl _ first out _ x RDX Ready Plan Ctx Flags X DX CX (DY _ Ne) (or_introl eq_refl))
    as (mid & First & Active & Second & Map1 & Local1 & Kept1 & Words1).
  change (get_reg S64 RCX mid = get_reg S64 RCX t) in Second. rewrite <- Second in CY.
  destruct (save_long c lf cs m fuel s rc pl first out out mid y RCX Ready Plan Ctx Active Y DY CY eq_refl (or_intror eq_refl))
    as (u & Last & Done & _ & Map2 & Local2 & Kept2 & Words2).
  exists mid,u. split; [exact First|]. split; [exact Second|]. split; [exact Last|].
  split; [unfold backed; rewrite Map2,Map1; exact Back|]. split; [now exists s|].
  refine (numeric_roots w md os a ge c next v s pl rc t u Alive _ Ready Control Empty Roots Plan Ctx Done (Frame _ _ State)
    _ Bytes _ BP Origins Program Member _).
  - intros i Safe Free Aux. unfold contents. rewrite <- Bytes.
    change (read_at S64 (bytes t) (at_slot s i)) with (contents s (tested g t) i).
    fold (contents s u i). assert (Eq : pm = allocated_placement (lf_fn lf) pl rc) by
      (unfold pm,lo,layout_of; cbn [allocated_layout lo_place]; unfold function_placement; now rewrite Plan,Ctx).
    change (forall n k, In (n,k) (pm_temps (allocated_placement (lf_fn lf) pl rc)) -> ~ occupies (allocated_placement (lf_fn lf) pl rc) n k (HSlot i)) in Free.
    rewrite <- Eq in Free. rewrite (Words2 i (slot_align _ _ _ _ Safe) Free). exact (Words1 i (slot_align _ _ _ _ Safe) Free).
  - intros i Away. assert (Top : top_link s mid = top_link s t) by
      (rewrite (frame_top _ _ _ (Frame _ _ Active)),(frame_top _ _ _ (Frame _ _ State)); reflexivity).
    assert (Eq : top_link s t = top_link s v) by (unfold top_link; now rewrite Bytes).
    rewrite Local2,Local1; [exact (f_equal (fun b => b i) Bytes)| |]; change (top_link s (tested g t)) with (top_link s t) in *;
      now rewrite ?Top,Eq.
  - rewrite Map2,Map1. exact Map.
  - intros i Al Away. rewrite (Kept2 i Al Away),(Kept1 i Al Away). unfold contents. change (bytes (tested g t)) with (bytes t). now rewrite Bytes.
Qed.
End Save.

(** When a function calls a library, the thunk saves the arguments below
    the caller's frame. The caller leaves its local objects in place.
    We show how the collector can find their [[lower]] words there.
    In recursive mode the collector must also find the locals of older
    callers. In ordinary mode those callers have no local objects. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps ExternalMachine.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep
  SelectStack SelectRuntime SelectRetained SelectInv SelectProjection SelectImportRoots
  SelectImportResult SelectStubRoots SelectLocalInit SelectLocalKeep SelectMoves.
From Backend Require SelectLocalState SelectLocalHomes.
Import ListNotations.
Local Open Scope Z_scope.

Lemma auxiliary_at w md K m ro v cs ls : waiting_all w md K m ro v cs ls ->
  forall k lf pd link pl rc x n b obj root j,
  let f := lf_fn lf in let bp := link + cx_base (rc_cx rc) in
  nth_error cs k = Some (lf,pd) -> nth_error ls k = Some link ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  In (x,n) (local_objects f) -> lookup x (lf_locals lf) = Some (Some b) ->
  SelectLocalInit.storage rc x = Some (obj,root) -> 0 <= j < ls_padded obj / 8 ->
  SelectLocalInit.layout_ok f pl rc x n = true /\ (exists space, SelectLocalState.installed_at space rc bp v m x n b) /\
  home_lower w K m ro v (word_at v (bp-(ls_aux obj-8-8*j))) (SelectLocalHomes.local_cap m b n j).
Proof.
  revert ls. induction cs as [|[fr next] cs IH]; intros [|p ls] All [|k] lf pd link pl rc x n b obj root j f bp At Pos;
    try contradiction; try discriminate.
  - injection At as <- <-. injection Pos as <-. intros Plan Context Member Bound Storage Range.
    destruct All as [(_ & _ & Cases) _]. cbn [fst] in Cases. unfold f in Member.
    destruct (Cases ltac:(intro Nil; rewrite Nil in Member; contradiction)) as (_ & _ & _ & _ & _ & Layout).
    destruct (Layout pl rc Plan Context x n Member) as [Test Case].
    destruct (existsb _ _) in Case; [destruct Case; congruence|].
    destruct Case as (base & o & r & B & Installed & S & Homes).
    rewrite Bound in B. injection B as <-. rewrite Storage in S. injection S as <- <-.
    split; [exact Test|]. split; [eexists; exact Installed|apply Homes; exact Range].
  - exact (IH ls (proj2 All) k lf pd link pl rc x n b obj root j At Pos).
Qed.
Lemma older_rows w md K m ro v cs ls base s u :
  chain md base cs s u ls -> waiting_all w md K m ro v cs ls ->
  local_rows md cs ls m K base s.
Proof.
  intro Chain. induction Chain as [u|lf pd cs parent before t addr u ls pl rc sy f Chain IH Plan Ctx Body Range Order].
  { intros _. split; [intros b ([|k] & fr & next & x & n & At & _)|intros q cap ([|k] & fr & next & p & g & r & x & n & b & o & d & j & At & _)]; discriminate. }
  intro All. destruct (rc_framed rc) eqn:Framed.
  2: { assert (Size : (length ls <= length cs)%nat).
       { clear -Chain. induction Chain; [reflexivity|]. destruct (rc_framed rc); simpl; lia. }
       pose proof (Forall2_length (waiting_all_temps _ _ _ _ _ _ _ _ All)). simpl in *. lia. }
  destruct All as [(_ & _ & Cases) More]. destruct (IH More) as [Rows Bounds].
  split.
  - intros b ([|k] & fr & next & x & n & At & Decl & Get).
    2: { apply Rows. exists k,fr,next,x,n. auto. }
    injection At as <- <-. cbn [fst] in Cases.
    destruct (Cases ltac:(intro Nil; rewrite Nil in Decl; contradiction)) as (_ & _ & Out & _ & _ & Layout).
    split; [exact (Out _ _ _ Decl Get)|].
    destruct (Layout pl rc Plan Ctx _ _ Decl) as [_ Case].
    destruct (existsb _ _) in Case; [destruct Case; congruence|].
    destruct Case as (i & obj & root & Find & (_ & _ & _ & Row & _) & _).
    rewrite Get in Find. injection Find as <-. eexists. exact Row.
  - intros q cap ([|k] & fr & next & p & g & r & x & n & b & obj & root & j & At & Pos & Lower & Context & Decl & Get & Store & J & Eq & Value);
      rewrite pushed_stack by lia.
    2: { assert (stack parent+8 <= q <= stack base) by (apply (Bounds q cap); exists k,fr,next,p,g,r,x,n,b,obj,root,j; auto 12). lia. }
    injection At as <- <-. injection Pos as <-. unfold sy,f in *. rewrite Plan in Lower. injection Lower as <-.
    rewrite Ctx in Context. injection Context as <-. cbn [fst] in Cases.
    destruct (Cases ltac:(intro Nil; rewrite Nil in Decl; contradiction)) as (_ & _ & _ & _ & _ & Layout).
    destruct (Layout _ _ Plan Ctx x n Decl) as [Test _]. unfold layout_ok in Test. rewrite Store in Test.
    rewrite !andb_true_iff in Test. destruct Test as [[_ Words] _].
    apply forallb_forall with (x:=Z.to_nat j) in Words; [|apply in_seq; lia].
    rewrite Z2Nat.id in Words by lia. apply andb_true_iff in Words as [_ Slot].
    pose proof (SelectRetained.slot_range _ _ _ Slot). pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)).
    pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))). unfold frame_link,at_slot in *. lia.
Qed.

(** Both modes preserve the frame links and the runtime metadata across
    the call. In recursive mode each older frame also keeps the bytes
    and shadow slots of its local objects. *)
Definition prior_frames w md c l s u ls K ro :=
  chain md (call_machine c) (lc_callers l) s u ls /\ waiting_all w md K (lc_mem l) ro u (lc_callers l) ls /\
  metadata_kept w (call_machine c) u.

Lemma save_locals w md os rt (a : addresses rt (output_lines os)) c l site s u entry child ls pl rc K ro :
  let f := lf_fn (lc_frame l) in let m := lc_mem l in let base := call_machine c in
  let cs := waiting_calls l site in let nodes := frame_link rc s :: ls in
  active_frame w md os a c s l u ->
  (lf_locals (lc_frame l) <> [] -> invocation_at l site /\ SelectLocalState.live w md c l u /\ local_roots w md c l u K ro) ->
  prior_frames w md c l s u ls K ro ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  stack entry+8 <= stack u -> metadata_kept w u child ->
  (forall p, stack u <= p < stack base+8 -> bytes child p = bytes u p) ->
  waiting_arrays w md K m ro child cs nodes /\ local_rows md cs nodes m K base entry.
Proof.
  intros f m base cs nodes State Current (Chain & All & _) Plan Ctx Framed Floor Meta Same.
  fold base in Chain. fold m in All.
  assert (Saved : forall x b, lookup x (lf_locals (lc_frame l)) = Some (Some b) ->
      invocation_at l site /\ SelectLocalState.live w md c l u /\ local_roots w md c l u K ro).
  { intros x b At. apply Current. intro E. rewrite E in At. discriminate. }
  pose proof (SelectInv.area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & P0 & C0 & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some q) in C0. rewrite Ctx in C0. injection C0 as <-.
  destruct (body_frame _ _ _ _ _ Body) as (BP & SP & _).
  pose proof (SelectReturn.exit_nonneg _ _ _ Area) as Depth. unfold at_slot in SP.
  pose proof (waiting_change _ _ _ _ _ _ _ _ _ _ _ m Chain All eq_refl (same_rows _ _) Meta
    ltac:(intros; apply Same; lia)) as Older.
  destruct (older_rows _ _ _ _ _ _ _ _ _ _ _ Chain Older) as [Rows Span].
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High. fold base in High.
  assert (Bounds : forall d, slot_ok rc s u d -> stack u <= at_slot s d <= stack base).
  { intros d [Range]. unfold at_slot in *. lia. }
  assert (Words : forall d, slot_ok rc s u d -> contents s child d = contents s u d).
  { intros d Good. specialize (Bounds d Good). apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. lia. }
  assert (Installed : forall x n b, In (x,n) (local_objects f) -> lookup x (lf_locals (lc_frame l)) = Some (Some b) ->
    layout_ok f pl rc x n = true /\ SelectLocalState.installed
      (SelectLocalState.local_cursor (fst (local_space w)) (lc_callers l),SelectLocalState.used_to w l) rc s child m x n b).
  { intros x n b Decl Get. destruct (Saved x b Get) as (Site & Live & _).
    specialize (Live ltac:(fold f; intro E; rewrite E in Decl; contradiction)).
    destruct Site as (i & At & _). cbn zeta in Live. rewrite At in Live.
    destruct Live as (_ & _ & _ & _ & _ & _ & _ & _ & Layout). destruct (Layout _ _ Plan Ctx _ _ Decl) as [Test Case].
    destruct (existsb _ _) in Case.
    - rewrite Get in Case. discriminate (proj1 Case).
    - destruct Case as (b' & Find & Obj). rewrite Get in Find. injection Find as <-. rewrite BP in Obj.
      split; [exact Test|]. eapply kept_local; [exact Test|exact Area|intros d D _ _; exact (Words d D)|exact Obj]. }
  assert (Base : frame_link rc s + cx_base (rc_cx rc) = stack s - 8) by (unfold frame_link,at_slot; lia).
  split.
  - intros [|k] fr pd link plan ctx x n b obj root j fn bp At Pos Lower Context Decl Get Store J.
    2: { exact (auxiliary_at _ _ _ _ _ _ _ _ Older k fr pd link plan ctx x n b obj root j At Pos Lower Context Decl Get Store J). }
    injection At as <- <-. injection Pos as <-. unfold bp,fn in *.
    change (Abi.lower_function (Abi.module_symbols md) f = Some plan) in Lower. rewrite Plan in Lower. injection Lower as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some ctx) in Context. rewrite Ctx in Context. injection Context as <-.
    destruct (Installed _ _ _ Decl Get) as [Test Obj]. rewrite Base. split; [exact Test|]. split; [eexists; exact Obj|].
    destruct (Saved x b Get) as (_ & _ & _ & Homes).
    pose proof (Homes _ _ Plan Ctx Framed _ _ _ _ _ Decl Get Test Store j J) as Home. rewrite BP in Home.
    pose proof (proj2 (proj2 (proj2 (checked_slots _ _ _ _ _ _ _ _ _ Test Store Area)) j J)) as Cell.
    unfold word_at. specialize (Words _ Cell). unfold contents,at_slot in Words. rewrite Words.
    eapply home_change; [exact Home|reflexivity|auto|auto|auto|exact Meta].
  - split.
    + intros b ([|k] & fr & pd & x & n & At & Decl & Get).
      2: { apply Rows. exists k,fr,pd,x,n. auto. }
      injection At as <- <-. destruct (Saved x b Get) as (_ & _ & Exclude & _). split; [exact (Exclude _ _ _ Decl Get)|].
      destruct (Installed _ _ _ Decl Get) as (_ & _ & _ & _ & Row & _). eexists. exact Row.
    + intros x cap ([|k] & fr & pd & link & plan & ctx & name & n & b & obj & root & j & At & Pos & Lower & Context & Decl & Get & Store & J & -> & _).
      2: { specialize (Span (link + cx_base (rc_cx ctx) - (ls_aux obj-8-8*j)) (SelectLocalHomes.local_cap m b n j)
             ltac:(exists k,fr,pd,link,plan,ctx,name,n,b,obj,root,j; auto 12)). lia. }
      injection At as <- <-. injection Pos as <-.
      change (Abi.lower_function (Abi.module_symbols md) f = Some plan) in Lower. rewrite Plan in Lower. injection Lower as <-.
      change (allocated_context (Abi.module_symbols md) f pl = Some ctx) in Context. rewrite Ctx in Context. injection Context as <-.
      destruct (Installed _ _ _ Decl Get) as [Test _].
      specialize (Bounds _ (proj2 (proj2 (proj2 (checked_slots _ _ _ _ _ _ _ _ _ Test Store Area)) j J))).
      unfold at_slot in Bounds. lia.
Qed.

From Nanofil Require Import Runtime Identity ExternalCalls.
From Backend Require Import SelectLocalSpace SelectLocalPrefix SelectLocalState OpenIR InitialCaps LocalEffect.
From Backend Require SelectLibraryRoom.

(** Ordinary mode rules out local objects in the caller and older frames.
    Recursive mode checks where the arguments came from and what an
    outside answer may change. A caller that will allocate more locals
    also needs a bound on the space available for them. *)
Definition library_step (allow : bool) (E : effect) md ge l site xs :=
  (forall b, saved_row (lc_callers l) b -> allow = true) /\
  (local_objects (lf_fn (lc_frame l)) <> [] -> allow = true /\ site_name site <> free_name /\
    (declarations (site_rest site) <> [] -> SelectLibraryRoom.nesting md = true)) /\
  (allow = true -> external_site ge (config_of (SelectDriver.layout_of md) l) site ->
  sources_ok ge xs (lc_mem l) /\
  (forall o m, E ge site xs (lc_mem l) o m -> E_safe ge site xs (lc_mem l) o m)).

(** A callee may write to other objects. To restore the suspended
    [[frame]]s, we need only the bytes and complete pointer slots of
    their saved locals. The last partial word has no capability. *)
Definition scoped cs m t := forall b n, saved_row cs b ->
  object_region b (m_regions m) = Some (mkRegion b (addr b+n) Stack Memory.Live) ->
  (forall i, 0 <= i < n -> SelectLocalFrame.exclusive m b (addr b+i)) ->
  object_region b (m_regions t) = Some (mkRegion b (addr b+n) Stack Memory.Live) /\
  (forall i, 0 <= i < n -> SelectLocalFrame.exclusive t b (addr b+i) /\
    m_bytes t (addr b+i) mod 256 = m_bytes m (addr b+i) mod 256) /\
  forall j, 0 <= j -> SelectLocalHomes.local_cap t b n j = SelectLocalHomes.local_cap m b n j.

Lemma scope_rows cs (K : tracked) m t : (forall b, saved_row cs b -> ~ K b) ->
  (forall b, saved_row cs b -> keeps_rows K m t) -> scoped cs m t.
Proof.
  intros Hidden Rows b n Saved Row Own.
  destruct (Rows b Saved b n (Hidden b Saved) Row Own) as [After Same].
  split; [exact After|]. split.
  - intros i I. destruct (Same i I) as [Here [Bytes _]]. now rewrite Bytes.
  - intros j J. unfold SelectLocalHomes.local_cap. destruct (8*j+8 <=? n) eqn:E; [|reflexivity].
    apply Z.leb_le in E. exact (proj2 (proj2 (Same (8*j) ltac:(lia)))).
Qed.

(** The collector returns the lower words for the old auxiliary array.
    We check that each one still describes the new IR memory. *)
Lemma restore_locals_scoped w md os rt (a : addresses rt (output_lines os)) c l site s u t m st pl rc ls entry K ro :
  let f := lf_fn (lc_frame l) in let next := resume_at l site m st in
  let D := local_projection md (waiting_calls l site) (frame_link rc s :: ls) (lc_mem l) (call_machine c) entry in
  active_frame w md os a c s l u -> invocation_at l site -> live w md c l u ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  get_reg S64 RBP t = stack s - 8 -> local_words rc (allocated_placement f pl rc) s u t ->
  (local_objects f <> [] -> scoped (waiting_calls l site) (lc_mem l) m) ->
  (local_objects f <> [] -> declarations (site_rest site) <> [] -> forall low n, fst (local_space w) <= low ->
    room (low,snd (local_space w)) (lc_mem l) n -> room (low,snd (local_space w)) m n) ->
  typed D w K m ro t -> (forall b, hidden D b -> ~ K b) ->
  live w md c next t /\ local_roots w md c next t K ro.
Proof.
  intros f next D State Site Live Plan Ctx BP Words Safe Room Typed Hidden.
  destruct (local_objects f) as [|h tail] eqn:Decls.
  { split; [intro H; contradiction|apply empty_locals; exact Decls]. }
  assert (Has : local_objects f <> []) by congruence.
  specialize (Safe ltac:(discriminate)).
  destruct Site as (ins & Site & Kind).
  assert (Rest : remaining (Exec (site_label site) (ins :: site_rest site) (site_jump site)) = declarations (site_rest site)).
  { destruct Kind as [->|[q ->]]; reflexivity. }
  specialize (Live Has). cbn zeta in Live. rewrite Site,Rest in Live.
  destruct Live as (Nested & Entry & Once & Unique & Low & Span & High & Space & All).
  assert (Cost : used_to w next = used_to w l).
  { unfold used_to. cbn [next resume_at resume_frame_at lc_frame lf_at lf_fn lc_callers]. rewrite Site. destruct Kind as [->|[q ->]]; reflexivity. }
  pose proof (SelectInv.area _ _ _ _ _ _ _ _ State pl rc Plan Ctx) as Area.
  pose proof (active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State)) as Old.
  specialize (All pl rc Plan Ctx). rewrite Old in All.
  assert (Keep : forall x n b, In (x,n) (local_objects f) -> lookup x (lf_locals (lc_frame l)) = Some (Some b) ->
      installed (local_cursor (fst (local_space w)) (lc_callers l),used_to w l) rc s t m x n b /\
      forall j, 0 <= j -> SelectLocalHomes.local_cap m b n j = SelectLocalHomes.local_cap (lc_mem l) b n j).
  { intros x n b Decl Get. destruct (All x n Decl) as [Test Case].
    destruct (existsb _ _) in Case; [rewrite Get in Case; discriminate (proj1 Case)|].
    destruct Case as (z & Find & Obj). rewrite Get in Find. injection Find as <-.
    destruct (kept_local _ _ _ _ _ _ _ _ _ _ _ Test Area Words Obj) as
      (Lo & Hi & Align & At & Own & obj & root & Find & Size & Slot & Ptr & Count & Payload).
    assert (Here : saved_row (waiting_calls l site) b).
    { exists O,(resume_frame_at site (lc_frame l) (lf_store (lc_frame l))), (mkPending (site_result site) None),x,n. auto. }
    destruct (Safe b n Here At Own) as [Row [Same Aux]].
    split; [|exact Aux].
    split; [exact Lo|]. split; [exact Hi|]. split; [exact Align|]. split; [exact Row|].
    split; [intros i I; exact (proj1 (Same i I))|].
    exists obj,root. split; [exact Find|]. split; [exact Size|]. split; [exact Slot|].
    split; [exact Ptr|]. split; [exact Count|]. intros i I. rewrite (proj2 (Same i I)). exact (Payload i I). }
  split.
  - intros _. cbn [next resume_at resume_frame_at lc_frame lf_at lf_fn lf_locals lc_callers lc_mem remaining].
    split; [exact Nested|]. split; [exact Entry|]. split; [exact Once|]. split; [exact Unique|]. split.
    + exact Low.
    + rewrite Cost. split; [exact Span|]. split; [exact High|]. split.
      * intro Pending. apply (Room ltac:(discriminate) Pending); [lia|now apply Space].
      * intros p q P Q x n Decl. change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P.
      rewrite Plan in P. injection P as <-. change (allocated_context (Abi.module_symbols md) f pl = Some q) in Q.
      rewrite Ctx in Q. injection Q as <-. destruct (All x n Decl) as [Test Case]. split; [exact Test|]. rewrite BP.
      cbn [remaining declarations flat_map app] in Case. destruct (existsb _ _).
      -- destruct Case as [Get Zero]. split; [exact Get|]. exact (proj1 (kept_binding (local_space w) _ _ _ _ _ _ (lc_mem l) _ _ Test Area Words) Zero).
      -- destruct Case as (b & Get & _). exists b. split; [exact Get|exact (proj1 (Keep x n b Decl Get))].
  - split.
    + intros x n b Decl Get. apply Hidden. exists O, (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))), (mkPending (site_result site) None), x,n. auto.
    + intros p q P Q Framed x n b obj root Decl Get Test Store j J.
      change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context (Abi.module_symbols md) f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
      assert (Cap : SelectLocalHomes.local_cap m b n j = SelectLocalHomes.local_cap (lc_mem l) b n j).
      { apply (proj2 (Keep x n b Decl Get)). lia. }
      change (lc_mem next) with m. rewrite Cap,BP. apply Typed. right.
      exists O, (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))), (mkPending (site_result site) None),
        (frame_link rc s),pl,rc,x,n,b,obj,root,j. cbn zeta.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Plan|]. split; [exact Ctx|].
      split; [exact Decl|]. split; [exact Get|]. split; [exact Store|]. split; [exact J|].
      split; [unfold frame_link,at_slot; lia|reflexivity].
Qed.

Corollary restore_locals w md os rt (a : addresses rt (output_lines os)) c l site s u t m st pl rc ls entry K ro :
  let f := lf_fn (lc_frame l) in let next := resume_at l site m st in
  let D := local_projection md (waiting_calls l site) (frame_link rc s :: ls) (lc_mem l) (call_machine c) entry in
  active_frame w md os a c s l u -> invocation_at l site -> live w md c l u ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  get_reg S64 RBP t = stack s - 8 -> local_words rc (allocated_placement f pl rc) s u t ->
  (local_objects f <> [] -> keeps_rows (plain (fun _ => False)) (lc_mem l) m) ->
  (local_objects f <> [] -> declarations (site_rest site) <> [] -> forall low n, fst (local_space w) <= low ->
    room (low,snd (local_space w)) (lc_mem l) n -> room (low,snd (local_space w)) m n) ->
  typed D w K m ro t -> (forall b, hidden D b -> ~ K b) ->
  live w md c next t /\ local_roots w md c next t K ro.
Proof.
  intros f next D State Site Live Plan Ctx BP Words Safe.
  refine (restore_locals_scoped w md os rt a c l site s u t m st pl rc ls entry K ro State Site Live Plan Ctx BP Words _).
  intro Has. exact (scope_rows _ (plain (fun _ => False)) _ _ (fun _ _ h => h) (fun _ _ => Safe Has)).
Qed.

Lemma recover_frames w md K m ro cs ls K' t ro' u base entry :
  waiting_all w md K m ro u cs ls ->
  typed (local_projection md cs ls m base entry) w K' t ro' u ->
  (forall b, saved_row cs b -> ~ K' b) ->
  (forall b, saved_row cs b -> forall space rc bp x n,
    SelectLocalState.installed_at space rc bp u m x n b -> SelectLocalState.installed_at space rc bp u t x n b /\
    forall j, 0 <= j -> SelectLocalHomes.local_cap t b n j = SelectLocalHomes.local_cap m b n j) ->
  waiting_all w md K' t ro' u cs ls.
Proof.
  revert ls. induction cs as [|[lf pd] cs IH]; intros [|link ls] All Slots Excluded Keep; try contradiction; [exact I|].
  destruct All as [[Temps [Done Cases]] More]. split.
  - split.
    + intros pl rc Plan Context n p Class Need Skip Read d Low.
      apply Slots. left. exists O,lf,pd,link,pl,rc,n,p,d. repeat split; try assumption; reflexivity.
    + split; [exact Done|]. cbn [fst] in *. intro Nonempty.
      destruct (Cases Nonempty) as (Once & Unique & _ & Low & High & Layout).
      split; [exact Once|]. split; [exact Unique|]. split.
      * intros x n b Member At. apply Excluded. exists O,lf,pd,x,n. auto.
      * split; [exact Low|]. split; [exact High|]. intros pl rc Plan Context x n Member.
        destruct (Layout pl rc Plan Context x n Member) as [Test Case]. split; [exact Test|].
        destruct (existsb _ _); [exact Case|]. destruct Case as (b & obj & root & At & Installed & Store & Homes).
        assert (Row : saved_row ((lf,pd)::cs) b) by (exists O,lf,pd,x,n; auto).
        destruct (Keep b Row _ _ _ _ _ Installed) as [New Same].
        exists b,obj,root. split; [exact At|]. split; [exact New|]. split; [exact Store|].
        intros j Range. rewrite (Same j (proj1 Range)). apply Slots. right.
        exists O,lf,pd,link,pl,rc,x,n,b,obj,root,j. repeat split; try assumption; lia.
  - assert (Lift : forall b, saved_row cs b -> saved_row ((lf,pd)::cs) b).
    { intros b (k & g & next & x & n & Pos & Decl & At). exists (S k),g,next,x,n. auto. }
    apply (IH ls More).
    + intros q cap [Ord|Aux].
      * destruct Ord as (k & g & next & p & pl & rc & n & b & d & Facts).
        apply Slots. left. exists (S k),g,next,p,pl,rc,n,b,d. exact Facts.
      * destruct Aux as (k & g & next & p & pl & rc & x & n & b & obj & root & j & Facts).
        apply Slots. right. exists (S k),g,next,p,pl,rc,x,n,b,obj,root,j. exact Facts.
    + intros b Found. exact (Excluded b (Lift b Found)).
    + intros b Found. exact (Keep b (Lift b Found)).
Qed.

Lemma restore_older_scoped w md K m ro v cs ls K' t ro' u base entry s head link :
  chain md base cs s v ls -> waiting_all w md K m ro v cs ls ->
  metadata_kept w v u -> (forall p, stack s+8 <= p < stack base+8 -> bytes u p = bytes v p) ->
  typed (local_projection md (head::cs) (link::ls) m base entry) w K' t ro' u ->
  (forall b, saved_row (head::cs) b -> ~ K' b) ->
  scoped cs m t -> waiting_all w md K' t ro' u cs ls.
Proof.
  intros Chain All Meta Bytes Slots Hidden Rows.
  pose proof (waiting_change _ _ _ _ _ _ _ _ _ _ _ m Chain All eq_refl (same_rows _ _) Meta Bytes) as New.
  refine (recover_frames _ _ _ _ _ _ _ _ _ _ _ base entry New _ _ _).
  - intros q cap [Ord|Aux].
    + destruct Ord as (k & g & next & p & pl & rc & n & b & d & Facts).
      apply Slots. left. exists (S k),g,next,p,pl,rc,n,b,d. exact Facts.
    + destruct Aux as (k & g & next & p & pl & rc & x & n & b & obj & root & j & Facts).
      apply Slots. right. exists (S k),g,next,p,pl,rc,x,n,b,obj,root,j. exact Facts.
  - intros b (k & g & next & x & n & Pos & Decl & At). apply Hidden. exists (S k),g,next,x,n. auto.
  - intros b Saved space rc bp x n (Low & End & Align & Row & Own & obj & root & Find & Size & Slot & Ptr & Count & Payload).
    destruct (Rows b n Saved Row Own) as [After [Same Aux]].
    split.
    + split; [exact Low|]. split; [exact End|]. split; [exact Align|]. split; [exact After|].
      split; [intros i I; exact (proj1 (Same i I))|]. exists obj,root. split; [exact Find|]. split; [exact Size|].
      split; [exact Slot|]. split; [exact Ptr|]. split; [exact Count|]. intros i I.
      rewrite (proj2 (Same i I)). exact (Payload i I).
    + exact Aux.
Qed.

Corollary restore_older w md K m ro v cs ls K' t ro' u base entry s head link :
  chain md base cs s v ls -> waiting_all w md K m ro v cs ls ->
  metadata_kept w v u -> (forall p, stack s+8 <= p < stack base+8 -> bytes u p = bytes v p) ->
  typed (local_projection md (head::cs) (link::ls) m base entry) w K' t ro' u ->
  (forall b, saved_row (head::cs) b -> ~ K' b) ->
  (forall b, saved_row cs b -> keeps_rows K m t) -> waiting_all w md K' t ro' u cs ls.
Proof.
  intros Chain All Meta Bytes Slots Hidden Rows.
  refine (restore_older_scoped w md K m ro v cs ls K' t ro' u base entry s head link Chain All Meta Bytes Slots Hidden _).
  exact (scope_rows _ K _ _ (fun b H => proj1 (proj1 (older_rows _ _ _ _ _ _ _ _ _ _ _ Chain All) b H)) Rows).
Qed.

Lemma outside_rows ge site xs m o t K : sources_ok ge xs m -> regions_ok m -> E_safe ge site xs m o t ->
  keeps_rows K m t.
Proof.
  intros Sources Ok Effect b n _ Row Own.
  destruct (library_object _ _ _ _ _ _ _ _ Sources Ok Row
    ltac:(intros y Y; replace y with (addr b+(y-addr b)) by lia; apply Own; lia) Effect) as [After Cells].
  split; [exact After|]. intros i I. apply Cells. lia.
Qed.

Lemma free_rows x m r t K : free_res x m = Some (r,t) -> keeps_rows K m t.
Proof.
  intros Free b n _ Row Own.
  destruct (SelectLocalFrame.free_stack _ _ _ _ _ _ Row eq_refl Free) as [Kept [Bytes Aux]].
  rewrite Kept,Bytes,Aux. split; [exact Row|]. intros i I. split; [|auto].
  split; [exists b,(mkRegion b (addr b+n) Stack Live); rewrite Kept; split; [exact Row|cbn; lia]|].
  intros d obj At Range. destruct (free_res_lifetime _ _ _ _ Free _ _ At) as (old & Was & [->|(_ & _ & ->)]).
  - exact (proj2 (Own i I) d old Was Range).
  - cbn in Range. lia.
Qed.

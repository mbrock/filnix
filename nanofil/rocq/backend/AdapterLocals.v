(** A caller leaves its local objects in place when it calls another
    function. The private entry bounds the stack slots that hold their
    [[lower]] words. The public adapter tells us which objects are live. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps ExternalMachine.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep
  SelectStack SelectRuntime SelectRetained SelectInv SelectProjection SelectImportRoots
  SelectImportResult SelectStubRoots SelectLocalInit SelectLocalKeep SelectMoves.
From Backend Require SelectLocalState SelectLocalHomes.
Import ListNotations.
Local Open Scope Z_scope.

From Backend Require Import SelectLibraryLocals.
Lemma save_locals w md os rt (a : addresses rt (output_lines os)) c inner l site s u entry child ls pl rc K ro :
  let f := lf_fn (lc_frame l) in let m := lc_mem l in let base := call_machine inner in
  let cs := waiting_calls l site in let nodes := frame_link rc s :: ls in
  active_frame w md os a inner s l u ->
  (lf_locals (lc_frame l) <> [] -> invocation_at l site /\ SelectLocalState.live w md c l u /\ local_roots w md c l u K ro) ->
  (chain md base (lc_callers l) s u ls /\ waiting_all w md K m ro u (lc_callers l) ls /\ metadata_kept w (call_machine c) u) ->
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

(** The collector returns the lower words for the old auxiliary array.
    We check that each one still describes the new IR memory. *)
Lemma restore_locals_scoped w md os rt (a : addresses rt (output_lines os)) c inner l site s u t m st pl rc ls entry K ro :
  let f := lf_fn (lc_frame l) in let next := resume_at l site m st in
  let D := local_projection md (waiting_calls l site) (frame_link rc s :: ls) (lc_mem l) (call_machine c) entry in
  active_frame w md os a inner s l u -> invocation_at l site -> live w md c l u ->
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

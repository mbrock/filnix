(** When a function calls a library, the thunk saves the arguments below
    the caller's frame. The caller leaves its local objects in place.
    We show how the collector can find their [[lower]] words there. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps ExternalMachine.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep
  SelectStack SelectRuntime SelectRetained SelectInv SelectProjection SelectImportRoots
  SelectImportResult SelectStubRoots SelectLocalInit SelectLocalKeep SelectMoves.
From Backend Require SelectLocalState SelectLocalHomes.
Import ListNotations.
Local Open Scope Z_scope.

Lemma save_locals w md os rt (a : addresses rt (output_lines os)) c l site s u entry child ls pl rc K ro :
  let f := lf_fn (lc_frame l) in let m := lc_mem l in let base := call_machine c in
  let cs := waiting_calls l site in let nodes := frame_link rc s :: ls in
  active_frame w md os a c s l u -> call_at l site -> SelectLocalState.live w md c l u ->
  local_roots w md c l u K ro -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  stack entry+8 <= stack u -> metadata_kept w u child ->
  (forall p, stack u <= p < stack base+8 -> bytes child p = bytes u p) ->
  waiting_arrays w md K m ro child cs nodes /\ local_rows md cs nodes m K base entry.
Proof.
  intros f m base cs nodes State Site Live [Exclude Homes] Plan Ctx Framed Floor Meta Same.
  pose proof (empty_callers _ _ _ _ _ _ _ _ _ (SelectInv.continuation _ _ _ _ _ _ _ _ State)) as Older.
  pose proof (SelectInv.area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & P0 & C0 & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some q) in C0. rewrite Ctx in C0. injection C0 as <-.
  destruct (body_frame _ _ _ _ _ Body) as (BP & SP & _).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (links & Chain & _).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High. fold base in High.
  assert (Bounds : forall d, slot_ok rc s u d -> stack u <= at_slot s d <= stack base).
  { intros d [Range]. unfold at_slot in *. lia. }
  assert (Words : forall d, slot_ok rc s u d -> contents s child d = contents s u d).
  { intros d Good. specialize (Bounds d Good). apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. lia. }
  assert (Installed : forall x n b, In (x,n) (local_objects f) -> lookup x (lf_locals (lc_frame l)) = Some (Some b) ->
    layout_ok f pl rc x n = true /\ SelectLocalState.installed (local_space w) rc s child m x n b).
  { intros x n b Decl Get. specialize (Live ltac:(fold f; intro E; rewrite E in Decl; contradiction)).
    unfold call_at in Site. cbn zeta in Live. rewrite Site in Live.
    destruct Live as (_ & _ & _ & _ & _ & All). destruct (All _ _ Plan Ctx _ _ Decl) as [Test Case].
    destruct (existsb _ _) in Case.
    - rewrite Get in Case. discriminate (proj1 Case).
    - destruct Case as (b' & Find & Obj). rewrite Get in Find. injection Find as <-. rewrite BP in Obj.
      split; [exact Test|]. eapply kept_local; [exact Test|exact Area|intros d D _ _; exact (Words d D)|exact Obj]. }
  assert (Base : frame_link rc s + cx_base (rc_cx rc) = stack s - 8) by (unfold frame_link,at_slot; lia).
  split.
  - intros [|k] fr pd link plan ctx x n b obj root j fn bp At Pos Lower Context Decl Get Store J.
    2: { exfalso. apply (Older b). exists k,fr,pd,x,n. auto. }
    injection At as <- <-. injection Pos as <-. unfold bp,fn in *.
    change (Abi.lower_function (Abi.module_symbols md) f = Some plan) in Lower. rewrite Plan in Lower. injection Lower as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some ctx) in Context. rewrite Ctx in Context. injection Context as <-.
    destruct (Installed _ _ _ Decl Get) as [Test Obj]. rewrite Base. split; [exact Test|]. split; [now exists (local_space w)|].
    pose proof (Homes _ _ Plan Ctx Framed _ _ _ _ _ Decl Get Test Store j J) as Home. rewrite BP in Home.
    pose proof (proj2 (proj2 (proj2 (checked_slots _ _ _ _ _ _ _ _ _ Test Store Area)) j J)) as Cell.
    unfold word_at. specialize (Words _ Cell). unfold contents,at_slot in Words. rewrite Words.
    eapply home_change; [exact Home|reflexivity|auto|auto|exact Meta].
  - split.
    + intros b ([|k] & fr & pd & x & n & At & Decl & Get).
      2: { exfalso. apply (Older b). exists k,fr,pd,x,n. auto. }
      injection At as <- <-. split; [exact (Exclude _ _ _ Decl Get)|].
      destruct (Installed _ _ _ Decl Get) as (_ & _ & _ & _ & Row & _). eexists. exact Row.
    + intros x cap ([|k] & fr & pd & link & plan & ctx & name & n & b & obj & root & j & At & Pos & Lower & Context & Decl & Get & Store & J & -> & _).
      2: { exfalso. apply (Older b). exists k,fr,pd,name,n. auto. }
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

(** Both entry points of a named library call use the same argument
    sources. Only callers with pending allocations need the arena bound. *)
Definition library_step (E : effect) md ge l site xs :=
  (local_objects (lf_fn (lc_frame l)) <> [] \/ exists b, saved_row (lc_callers l) b) ->
  site_name site <> free_name /\ sources_ok ge xs (lc_mem l) /\
  (forall o m, E ge site xs (lc_mem l) o m -> E_safe ge site xs (lc_mem l) o m) /\
  (declarations (site_rest site) <> [] -> SelectLibraryRoom.nesting md = true).

(** A library can change the heap. It cannot write to a live stack
    object when every capability it can obtain has a known source.
    The collector returns the lower words for the old auxiliary array,
    so we also check that each one describes the new IR memory. *)
Lemma restore_locals w md os rt (a : addresses rt (output_lines os)) c l site s u t ge xs o m st pl rc ls entry K ro :
  let f := lf_fn (lc_frame l) in let next := resume_at l site m st in
  let D := local_projection md (waiting_calls l site) (frame_link rc s :: ls) (lc_mem l) (call_machine c) entry in
  active_frame w md os a c s l u -> call_at l site -> live w md c l u ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  get_reg S64 RBP t = stack s - 8 -> local_words rc (allocated_placement f pl rc) s u t ->
  (local_objects f <> [] -> sources_ok ge xs (lc_mem l) /\ regions_ok (lc_mem l) /\ E_safe ge site xs (lc_mem l) o m) ->
  (local_objects f <> [] -> declarations (site_rest site) <> [] -> forall low n, fst (local_space w) <= low ->
    room (low,snd (local_space w)) (lc_mem l) n -> room (low,snd (local_space w)) m n) ->
  typed D w K m ro t -> (forall b, hidden D b -> ~ K b) ->
  live w md c next t /\ local_roots w md c next t K ro.
Proof.
  intros f next D State Site Live Plan Ctx BP Words Safe Room Typed Hidden.
  destruct (local_objects f) as [|h tail] eqn:Decls.
  { split; [intro H; contradiction|apply empty_locals; exact Decls]. }
  assert (Has : local_objects f <> []) by congruence.
  destruct (Safe ltac:(discriminate)) as (Sources & Ok & Effect).
  specialize (Live Has). unfold call_at in Site. cbn zeta in Live. rewrite Site in Live.
  destruct Live as (Nested & Entry & Once & Unique & Space & All).
  pose proof (SelectInv.area _ _ _ _ _ _ _ _ State pl rc Plan Ctx) as Area.
  pose proof (active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State)) as Old.
  specialize (All pl rc Plan Ctx). rewrite Old in All.
  assert (Keep : forall x n b, In (x,n) (local_objects f) -> lookup x (lf_locals (lc_frame l)) = Some (Some b) ->
      installed (local_space w) rc s t m x n b /\
      forall i, 0 <= i < n -> m_aux m (addr b+i) = m_aux (lc_mem l) (addr b+i)).
  { intros x n b Decl Get. destruct (All x n Decl) as [Test Case].
    destruct (existsb _ _) in Case; [rewrite Get in Case; discriminate (proj1 Case)|].
    destruct Case as (z & Find & Obj). rewrite Get in Find. injection Find as <-.
    destruct (kept_local _ _ _ _ _ _ _ _ _ _ _ Test Area Words Obj) as
      (Lo & Hi & Align & At & Own & obj & root & Find & Size & Slot & Ptr & Count & Payload).
    assert (Own' : forall x, addr b <= x < addr b+n -> SelectLocalFrame.exclusive (lc_mem l) b x).
    { intros y Y. replace y with (addr b+(y-addr b)) by lia. apply Own. lia. }
    destruct (library_object _ _ _ _ _ _ _ _ Sources Ok At Own' Effect) as [Row Same].
    split; [|intros i I; exact (proj2 (proj2 (Same (addr b+i) ltac:(lia))))].
    split; [exact Lo|]. split; [exact Hi|]. split; [exact Align|]. split; [exact Row|].
    split; [intros i I; exact (proj1 (Same (addr b+i) ltac:(lia)))|].
    exists obj,root. split; [exact Find|]. split; [exact Size|]. split; [exact Slot|].
    split; [exact Ptr|]. split; [exact Count|]. intros i I. rewrite (proj1 (proj2 (Same (addr b+i) ltac:(lia)))). exact (Payload i I). }
  split.
  - intros _. cbn [next resume_at resume_frame_at lc_frame lf_at lf_fn lf_locals lc_callers lc_mem remaining].
    split; [exact Nested|]. split; [exact Entry|]. split; [exact Once|]. split; [exact Unique|]. split.
    + intro Pending. destruct (Space Pending) as (low & Low & Free). exists low. split; [exact Low|now apply (Room ltac:(discriminate) Pending)].
    + intros p q P Q x n Decl. change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P.
      rewrite Plan in P. injection P as <-. change (allocated_context (Abi.module_symbols md) f pl = Some q) in Q.
      rewrite Ctx in Q. injection Q as <-. destruct (All x n Decl) as [Test Case]. split; [exact Test|]. rewrite BP.
      cbn [remaining declarations flat_map app] in Case. destruct (existsb _ _).
      * destruct Case as [Get Zero]. split; [exact Get|]. exact (proj1 (kept_binding (local_space w) _ _ _ _ _ _ (lc_mem l) _ _ Test Area Words) Zero).
      * destruct Case as (b & Get & _). exists b. split; [exact Get|exact (proj1 (Keep x n b Decl Get))].
  - split.
    + intros x n b Decl Get. apply Hidden. exists O, (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))), (mkPending (site_result site) None), x,n. auto.
    + intros p q P Q Framed x n b obj root Decl Get Test Store j J.
      change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context (Abi.module_symbols md) f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
      assert (Cap : SelectLocalHomes.local_cap m b n j = SelectLocalHomes.local_cap (lc_mem l) b n j).
      { unfold SelectLocalHomes.local_cap. destruct (8*j+8 <=? n) eqn:E; [|reflexivity].
        apply Z.leb_le in E. apply (proj2 (Keep x n b Decl Get)). lia. }
      change (lc_mem next) with m. rewrite Cap,BP. apply Typed. right.
      exists O, (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))), (mkPending (site_result site) None),
        (frame_link rc s),pl,rc,x,n,b,obj,root,j. cbn zeta.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Plan|]. split; [exact Ctx|].
      split; [exact Decl|]. split; [exact Get|]. split; [exact Store|]. split; [exact J|].
      split; [unfold frame_link,at_slot; lia|reflexivity].
Qed.

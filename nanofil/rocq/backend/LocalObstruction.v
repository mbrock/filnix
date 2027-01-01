(** A direct call can enter a function that needs space for a local object.
    Two IR memories can explain the same machine call even when only one
    leaves that space free. A test of the stack pointer sees no difference. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import SelectFootprint Asm Layout Amd64Machine Amd64File Amd64Flow SelectTerms SelectRep
  SelectRuntime SelectContext SelectLocalSpace SelectImport SelectCrossEdge SelectCrossMap
  SelectFramedSafety SelectMap FunctionImage ImageViews.
From Backend Require ImageEnter LocatedMemory.
Import ListNotations SelectLocalSpace.
Local Open Scope Z_scope.

(** Even a zero-byte object occupies its base address. The runtime still
    represents the new memory because the machine keeps locals in its [[frame]]. *)
Definition occupied w m := allocated m (local_req 0) (fst (local_space w)).
Lemma collision w u m n : stable w -> represents_memory w u m ->
  0 < n -> room (local_space w) m n ->
  represents_memory w u (occupied w m) /\ ~room (local_space w) (occupied w m) n.
Proof.
  intros Stable Hist Pos Space. unfold occupied. destruct (local_space w) as [lo hi] eqn:Range. cbn [fst].
  pose proof (clean_fresh lo hi m n 0 Space Pos ltac:(lia)) as Fresh.
  destruct Space as (Low & Al & High & _). split.
  - apply (Stable u m _ Hist). apply local_begin; rewrite ?Range; cbn; auto; lia.
  - intros (_ & _ & _ & _ & Free).
    specialize (Free lo ltac:(lia) (new_id m lo) (mkRegion (new_id m lo) (lo+0) Stack Live)
      ltac:(cbn [allocated m_regions object_region r_id];now rewrite oid_eqb_refl) eq_refl).
    change (lo < lo \/ (lo < lo /\ lo+0 <= lo)) in Free. lia.
Qed.

Theorem no_invariant w u m n : stable w -> represents_memory w u m -> 0 < n ->
  ~ (forall t, represents_memory w u t -> room (local_space w) t n).
Proof. intros S H P All. destruct (collision w u m n S H P (All m H)) as [A B]. exact (B (All _ A)). Qed.

Lemma unkept w (K : tracked) m v b t : (forall k, ~ K k) -> classified w K m v b -> classified w K t v b.
Proof. intros No [Z|[(k & r & _ & Kept & _)|Other]]; [now left|now destruct (No _ Kept)|right;right;exact Other]. Qed.

(** The caller passes no arguments and saves no pointers. The collector
    therefore sees the same words before and after we add the object. *)
Lemma alternate w A origin site b m p u F thread D name n :
  direct_ask w A origin site b [] m p u F thread D name ->
  m_regions m = [] -> (forall k, ~ SelectContext.kept F k) -> (forall a k, ~ roots (SelectContext.saved F) a k) ->
  (forall a k, ~ roots D a k) -> stable w -> 0 < n -> room (local_space w) m n ->
  direct_ask w A origin site b [] (occupied w m) p u F thread D name /\
  ~ room (local_space w) (occupied w m) n.
Proof.
  intros Ask Nil No Saved Root Stable Pos Space.
  destruct Ask as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & Wire & Floor & Valid & Enter & Src & Reg).
  destruct Enter as (Ret & Lo & Al & Map & Slots & Lim & TLS & Hi & Keep & Lock & Link & Ty & Sep & Canon & Fit & Free & Args & Packet).
  destruct Keep as [Hist Locks Caches Storage Published Apart Shadows Meta].
  destruct (collision w _ m n Stable Hist Pos Space) as [Other Bad]. split; [|exact Bad].
  assert (Params : fn_params (callee b) = []) by (inversion Args;reflexivity).
  do 12 (split; [assumption|]). split.
  - destruct Valid as (Old & R & Frame & Scan & Words & [Aux Cover]).
    split; [exact Old|]. split; [exact R|]. split; [exact Frame|]. split; [exact Scan|]. split.
    + intros a o Path i I. exact (unkept _ _ _ _ _ _ No (Words a o Path i I)).
    + split; [|exact Cover]. intros a o Path. destruct (Aux a o Path) as [C More]. split; [exact C|].
      intros i I. destruct (More i I) as (Read & Away & Each). split; [exact Read|]. split; [exact Away|].
      cbv zeta. intros NZ j J. exact (unkept _ _ _ _ _ _ No (Each NZ j J)).
  - split.
    + do 8 (split; [assumption|]). split.
      * constructor; [exact Other|exact Locks|exact Caches| | | | |exact Meta].
        -- intros t Map' Change. specialize (Storage t Map' Change).
           constructor; [ | | | | | | | | |exact (special_headers _ _ _ _ _ Storage)
             |exact (special_unique _ _ _ _ _ Storage)|]; intros; exfalso; eapply No; eassumption.
        -- intros k g flag Row. destruct (Published k g flag Row) as (Read & Next & Live).
           split; [exact Read|]. split; [exact Next|]. intros NZ NZ'. destruct (Live NZ NZ') as (_ & _ & K & _). contradiction (No _ K).
        -- intros x _ i r K. contradiction (No _ K).
        -- destruct Shadows as (_ & _ & _ & Issued & Away).
           split; [|split; [|split; [|split; [exact Issued|]]]].
           ++ intros lw k flag (d & r & a & K & _). contradiction (No _ K).
           ++ intros lw k (d & r & a & K & _). contradiction (No _ K).
           ++ intros lw k (d & r & a & K & _). contradiction (No _ K).
           ++ intros x Handle Protected. apply (Away x Handle).
              destruct Protected; try contradiction; econstructor; eassumption.
      * split; [exact Lock|]. split; [exact Link|]. split; [intros a k K; contradiction (Saved _ _ K)|].
        split; [intros x X; split; [exact (proj1 (Sep x X))|intros i r K; contradiction (No _ K)]|].
        split; [now apply LocatedMemory.allocated_memory|].
        assert (Shape : m_regions (occupied w m) = [mkRegion (new_id m (fst (local_space w))) (fst (local_space w)+0) Stack Live]).
        { unfold occupied. cbn [allocated m_regions]. rewrite Nil. reflexivity. }
        cbn [invoke call_memory]. rewrite Shape. split.
        -- intros k r Found. cbn [object_region r_id] in Found. destruct (oid_eqb _ _) eqn:E; [|discriminate].
           apply oid_eqb_eq in E. subst. injection Found as <-. cbn [Values.addr new_id r_end].
           destruct (local_space w) as [a h]. cbn [fst]. destruct Space as (Low & _ & End & Bound & _). lia.
        -- split; [|split; [exact Args|]].
           ++ intros k r Found. cbn [object_region r_id] in Found. destruct (oid_eqb _ _); [|discriminate]. injection Found as <-. discriminate.
           ++ unfold packet_at. cbn [invoke call_function call_arguments]. rewrite Wire. unfold args_of,bindings. rewrite Params. intros x. reflexivity.
    + split.
      * destruct Src as (V & Ready & Outer & Loan & Less & Surv & Rows & Mapped & _).
        do 8 (split; [assumption|]). unfold argument_sources. cbn [invoke call_function call_arguments].
        unfold bindings. rewrite Params. split; intros; discriminate.
      * destruct Reg as [(Con & Num & Clear & Typed & Separate & Hide & H) [P [R [B [Pins Handles]]]]].
        split.
        -- split; [exact Con|]. split; [exact Num|]. split; [exact Clear|]. split; [intros a k K; contradiction (Root _ _ K)|].
           split; [intros x X; split; [exact (proj1 (Separate x X))|intros i r K; contradiction (No _ K)]|].
           split; [exact Hide|].
           intros k Hidden. destruct (H _ Hidden) as [e At]. cbn [invoke call_memory] in At. rewrite Nil in At. discriminate.
        -- split; [exact P|]. split; [exact R|]. split; [exact B|]. split; [|exact Handles]. intros k. rewrite Pins.
           split; intros [_ [K _]]; contradiction (No _ K).
Qed.

Section Conflict.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (units : Fin.t count -> nat) (relocate : Fin.t count -> String.string -> option Z)
  (V : @views count) (L : LinkedIR.links) (start : Fin.t count) (first : function_call).
Let called := ImageEnter.called files locate units relocate V L start first.

(** The callee needs at least one free address for its first local object.
    The call log cannot tell us whether that address is free. *)
Theorem impossible log rest i D origin p u j q site b m F thread D' name :
  let k := address_of (addr (files i)) (S p) in
  let child := fun t => invoke b [] t u k in
  explains files locate units V L start first log rest i i D origin ->
  overrides files units i name j q ->
  direct_ask (active_world V i D) (files i) origin site b [] m p u F thread D' name ->
  direct_route L (files i) (files j) site b q ->
  reaches files locate relocate start first (into i p u j q :: log) j q (call_machine (child m)) ->
  m_regions m = [] -> (forall a, ~ SelectContext.kept F a) -> (forall a z, ~ roots (SelectContext.saved F) a z) ->
  (forall a z, ~ roots D' a z) -> local_objects (callee b) <> [] ->
  ~ (forall t, called j D' (child t) -> local_requirements (active_world V j D') (program (files j)) (child t)).
Proof.
  intros k child Why Over Ask Route Reach Nil No Saved Root Has All.
  assert (Obtain : forall t, direct_ask (active_world V i D) (files i) origin site b [] t p u F thread D' name ->
    local_requirements (active_world V j D') (program (files j)) (child t)).
  { intros t Request. apply All. exists (into i p u j q :: log). eexists. exists q.
    split; [exact Reach|]. split; [exact (proj2 (proj2 Route))|].
    exact (FunctionImage.direct files locate units V L start first log rest i D origin p u j q site b [] t F thread D' name Why Over Request Route). }
  destruct (Obtain m Ask) as [Space _ _ S].
  assert (Pos : 0 < budget (local_objects (callee b))).
  { destruct (local_objects (callee b)) as [|[x n] tail]; [contradiction|]. cbn [budget].
    pose proof (stride_spec n). pose proof (budget_nonnegative tail). lia. }
  destruct (alternate _ _ _ _ _ _ _ _ _ _ _ _ _ Ask Nil No Saved Root (S (or_introl Has)) Pos (Space Has)) as [Alt Bad].
  exact (Bad (local_room _ _ _ (Obtain _ Alt) Has)).
Qed.
End Conflict.

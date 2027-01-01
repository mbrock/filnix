(** When a function returns, each local object lies in its own frame.
    We use the layout of that frame to show that the return can free
    each local without disturbing any object that the caller keeps. *)

From Stdlib Require Import List ZArith Lia Bool Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Abi Regs Amd64StaticUsesLines Amd64Procedure Located LocatedAllocation
  SelectTerms SelectCopy SelectRuntime SelectRetained SelectLiveness SelectLocalInit SelectLocalState SelectLifetime SelectReleaseLocals.
From Backend Require SelectInv SelectLocalFrame.
Import ListNotations.
Local Open Scope Z_scope.
From Nanofil Require Import Machine Steps.
From Backend Require Import Located Gimso SelectDriver Amd64Machine Amd64Word SelectEndLocals.
From Backend Require PacketRoot.

(** Each live local must still have the name declared by the body. *)
Theorem names_member md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> In (IFunc (call_function c)) md -> reached md ge c l ->
  bindings_ok (lf_fn (lc_frame l)) (lf_locals (lc_frame l)).
Proof.
  intros V Plain Reads Env Member Path.
  destruct (reached_live_member _ _ _ _ V Plain Reads Env Member Path)
    as (d & Link & _ & fuel & init & first & (fr & st & Frame & _ & -> & _) & Run).
  assert (Start : stack_ok (mkConfig fr [] (call_memory c) fuel)).
  { unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. split; [apply bindings_start|constructor]. }
  destruct (names_run _ _ _ Run Start) as [Names _]. inversion Link; subst. exact Names.
Qed.

Theorem names w md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> PacketRoot.Generic.ready w md c -> reached md ge c l ->
  bindings_ok (lf_fn (lc_frame l)) (lf_locals (lc_frame l)).
Proof.
  intros V Plain Reads Env Ready.
  exact (names_member md ge c l V Plain Reads Env (proj1 (PacketRoot.Generic.initial_call _ _ _ Ready))).
Qed.

(** Releasing the callee’s objects preserves every older stack row.
    Only the local arena laws depend on how the caller entered. *)
Lemma end_locals_by w md ge c f st ls cs b xs j m fuel u pl rc K :
  let l := at_inst f st ls cs b xs j m fuel in
  SelectInv.program_ok md ge -> In (IFunc (call_function c)) md -> local_requirements w md c -> reached md ge c l ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  (local_objects f = [] -> ls = []) ->
  SelectLocalState.live w md c l u -> excludes_locals (lc_frame l) K ->
  ((forall x a, In (x,Some a) ls -> ~ K a) /\
    forall t, invalidate_locals ls m = Some t -> returned_rows w cs m t) /\
  forall v, represents_memory w v m -> exists t,
    invalidate_locals ls m = Some t /\ represents_memory w v t /\ released_locals K m t.
Proof.
  intros l (V & Plain & Reads & Env) Member Laws Path Plan Ctx Empty State Out.
  destruct (local_objects f) eqn:Objs.
  - rewrite (Empty eq_refl). split.
    { split; [intros x a H; contradiction|]. intros t [= <-]. split; [intros d D; reflexivity|].
      split; [exact (proj1 (Machine.invalidate_locals_kept [] m m eq_refl))|intros; reflexivity]. }
    intros v Rep. exists m. split; [reflexivity|]. split; [exact Rep|constructor; auto].
  - assert (Nonempty : local_objects f <> []) by (rewrite Objs; discriminate).
    destruct (State Nonempty) as (_ & Entry & _ & [Unique Separate] & Low & Span & High & _ & Installed).
    change (f = call_function c \/ nested md) in Entry.
    pose proof (names_member _ _ _ _ V Plain Reads Env Member Path) as Bindings. clear Member.
    pose proof (proj1 Bindings) as Names.
    assert (Away : forall x a, In (x,Some a) ls -> ~ K a).
    { intros x a H. destruct (Names _ _ H) as (n & Member & Found). exact (Out _ _ _ Member Found). }
    assert (Objects : forall x a, In (x,Some a) ls -> fst (local_space w) <= addr a < snd (local_space w) /\
      exists e, addr a <= e <= snd (local_space w) /\ object_region a (m_regions m) = Some (mkRegion a e Stack Live)).
    { intros x a H. destruct (Names _ _ H) as (n & Member & Found).
      destruct (Installed _ _ Plan Ctx _ _ Member) as [Layout Known].
      destruct (existsb _ _) eqn:Later in Known; [destruct Known; congruence|].
      destruct Known as (d & Lookup & Bound & End & _ & Region & _). rewrite Found in Lookup. injection Lookup as <-.
      cbn [fst snd] in Bound,End. split; [lia|]. exists (addr a+n). split; [|exact Region].
      unfold layout_ok in Layout. destruct (storage _ _) as [[obj root]|]; [|discriminate].
      repeat rewrite andb_true_iff in Layout. assert ((0 <=? n) = true) by tauto. apply Z.leb_le in H0. lia. }
    split.
    { split; [exact Away|]. intros t Pop. split; [|split; [exact (proj1 (Machine.invalidate_locals_kept _ _ _ Pop))|]].
      all: intros d D; refine (proj1 (SelectLocalFrame.return_other ls d m t _ Pop));
        intro Hit; apply in_map_iff in Hit; destruct Hit as ([x opt] & Eq & Member); cbn in Eq; subst opt;
        destruct (Names _ _ Member) as (n & Decl & Found).
      - exact (Separate x n d Decl Found D).
      - destruct (Installed _ _ Plan Ctx _ _ Decl) as [_ Known].
        destruct (existsb _ _) in Known; [destruct Known; congruence|].
        destruct Known as (a & At & [Lower _] & _). rewrite Found in At. injection At as <-.
        exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ D Lower)). }
    intros v Rep. refine (release_all w v K ls m Rep _ _ _).
    + apply (local_stable _ _ _ Laws); destruct Entry as [->|Nested]; auto.
    + refine (installed_distinct f ls _ Bindings Unique _). intros x a H.
      destruct (Objects _ _ H) as (_ & e & _ & At). eexists. split; [exact At|now split].
    + intros x a H. exact (conj (Away _ _ H) (Objects _ _ H)).
Qed.

Lemma end_locals w md ge c f st ls cs b xs j m fuel u pl rc K :
  let l := at_inst f st ls cs b xs j m fuel in
  SelectInv.program_ok md ge -> PacketRoot.Generic.ready w md c -> reached md ge c l ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  (local_objects f = [] -> ls = []) ->
  SelectLocalState.live w md c l u -> excludes_locals (lc_frame l) K ->
  ((forall x a, In (x,Some a) ls -> ~ K a) /\
    forall t, invalidate_locals ls m = Some t -> returned_rows w cs m t) /\
  forall v, represents_memory w v m -> exists t,
    invalidate_locals ls m = Some t /\ represents_memory w v t /\ released_locals K m t.
Proof.
  intros l Program Ready.
  exact (end_locals_by w md ge c f st ls cs b xs j m fuel u pl rc K Program
    (proj1 (PacketRoot.Generic.initial_call _ _ _ Ready)) (PacketRoot.Generic.initial_locals _ _ _ Ready)).
Qed.

(** An erased location changes which pointer uses remain. Follow those
    uses back to the point where the machine last recorded its roots. *)
Lemma follow w md ge c l next K m ro u :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  PacketRoot.Generic.ready w md c -> reached md ge c l -> local_path ge (layout_of md) [] l next ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  lreachable ge (layout_of md) l next /\ reached md ge c next /\
  demands w md K m ro u (lc_frame next) (get_reg S64 RBP u) [].
Proof.
  intros Valid Plain Reads Env Ready Reach Path Old.
  destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env (proj1 (PacketRoot.Generic.initial_call _ _ _ Ready)) Reach Path) as (Later & Fn & Keep).
  split.
  - clear -Path. induction Path as [x y [Step _]|x|x y z _ A _ B]; [now apply rt_step|apply rt_refl|eapply rt_trans; eassumption].
  - split; [exact Later|]. intros n ptr Class Need Free Read d Slot.
    destruct (Keep n Need Class Free d Slot) as [Prev Same]. rewrite Same in Read. rewrite Fn in Class,Slot.
    exact (Old n ptr Class Prev Free Read d Slot).
Qed.

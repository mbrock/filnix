(** The collector must keep an object alive even if only one local
    variable points to it. We show how the collector finds that
    pointer on the stack at a [[poll]]. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Abi Layout Regs Amd64Machine Amd64Word Amd64Memory Amd64Step
  Amd64StaticUsesLines Amd64Survives Amd64Checks Amd64NativeHeap Located LocatedAllocation
  Gimso SelectRep SelectRuntime SelectFootprint SelectMap SelectMapOrigin SelectAuxLayout
  SelectAuxIndex SelectAuxRow SelectAuxKeep SelectLocalInit SelectLocalRow SelectLocalHomes SelectLocalState.
Import ListNotations.
Local Open Scope Z_scope.

Lemma local_target w md f pl rc outer s u v origin o K m x n obj root j :
  let sy := module_symbols md in let p := frame_link rc s in let a := at_slot s (ls_aux obj) in
  let b := contents s u (ls_aux obj-8-8*j) in
  validated md -> In (IFunc f) md -> lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  In (x,n) (local_objects f) -> storage rc x = Some (obj,root) ->
  bytes v = bytes u -> mapped v = mapped u -> linked_frame v origin p o ->
  loaded w u o (entry_plan f pl) -> array_row w outer K m u p o ->
  0 <= stack s -> 0 <= p -> contents s u root = a -> contents s u (ls_aux obj) = ls_padded obj/8 ->
  0 <= j < ls_padded obj/8 -> b <> 0 -> aux_target w v origin b.
Proof.
  intros sy p a b Valid Fn Plan Ctx Member X B M Link (NZ & _ & Listed & _ & Total & Sites & Locals)
    [Bound Row] Stack Low Ptr Size J Nonzero.
  pose proof (proj1 (outside_row _ _ _ _ _ _ _ s Valid Fn Plan Ctx X)) as Above.
  assert (Pos : a <> 0) by (unfold a,p in *; rewrite Zlength_correct in Above; lia).
  apply in_split in Member as (before & after & Decl).
  unfold storage in X. destruct (nm_find _ _) in X; [|discriminate]. destruct (slot _ _) eqn:S in X; [|discriminate].
  injection X as _ ->. pose proof (named_index _ _ _ _ _ _ _ _ _ Valid Fn Plan Ctx Decl S) as Depth.
  set (i := first_aux (entry_plan f pl)+Zlength before).
  assert (Index : aux_index u (word_at u o) i).
  { destruct (suffix_layout _ _ _ Plan) as (pre & post & Roots & End & Size' & _).
    unfold aux_index,i,first_aux. cbn zeta. rewrite Total,Sites,Locals in *.
    rewrite Roots,<- End,<- Size',Decl,!Zlength_correct,!length_app,length_map,length_app in *.
    cbn [length] in *. lia. }
  pose proof (proj1 (Row i Index)) as Safe.
  exists p,o. split; [exact Link|]. split; [exact NZ|]. split; [unfold word_at; now rewrite B|]. exists i.
  split; [unfold aux_index,word_at; now rewrite B|]. split.
  { unfold valid_aux,aux_readable,accessible,word_at. rewrite B,M. pose proof (get_reg_range S64 RSP outer).
    exact (lower_floor _ (stack outer+8) 0 _ _ _ ltac:(unfold stack; lia) Safe). }
  unfold word_at. rewrite B. fold (word_at u (p+16+8*i)).
  replace (p+16+8*i) with (at_slot s root) by (unfold p,frame_link,at_slot,i; lia).
  change (word_at u (at_slot s root) = a) in Ptr. change (word_at u a = ls_padded obj/8) in Size.
  cbn zeta. rewrite Ptr. split; [exact Pos|]. exists j. fold (word_at u a). rewrite Size. split; [exact J|].
  split; [|exact Nonzero]. replace (a+8+8*j) with (at_slot s (ls_aux obj-8-8*j)) by (unfold a,at_slot; lia).
  reflexivity.
Qed.

Lemma retain_target w K m ro arrays u v origin lw cap :
  heap_on K m ro arrays u -> home_lower w K m ro u lw cap ->
  (lw <> 0 -> aux_target w v origin lw) ->
  home_lower w (scanned w K v origin m) m ro u lw cap.
Proof.
  intros Heap [[[Root Keep]|Redirect]|[Function|[Opaque|(k & i & -> & -> & Held)]]] Seen;
    [|left; now right|right; now left|right; right; now left|].
  2: { right. right. right. exists k,i. split; [reflexivity|]. split; [reflexivity|]. split; [exact Held|].
       right. left. apply Seen. destruct (special_headers _ _ _ _ _ Heap _ _ Held) as [[Range _] _]. lia. }
  left. left. split; [exact Root|]. destruct Keep as [Empty|Live]; [now left|].
  destruct Root as [|b obj At]; [now left|]. destruct Live as (i & Eq & Live).
  assert (b = i) by (unfold Amd64Checks.object_cap in Eq; destruct (ro b), (ro i); congruence). subst i.
  right. exists b. split; [reflexivity|]. split; [exact Live|]. apply auxiliary,Seen.
  pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ Live At)). lia.
Qed.

Theorem trace_homes w md c l u v K ro arrays origin o pl rc s :
  let f := lf_fn (lc_frame l) in let sy := module_symbols md in
  get_reg S64 RBP u = stack s - 8 ->
  validated md -> In (IFunc f) md -> lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> SelectLocalState.live w md c l u ->
  local_homes w md c l u K ro -> heap_on K (lc_mem l) ro arrays u ->
  bytes v = bytes u -> mapped v = mapped u -> (local_objects f <> [] -> rc_framed rc = true ->
    linked_frame v origin (frame_link rc s) o /\ loaded w u o (entry_plan f pl) /\
    array_row w (call_machine c) K (lc_mem l) u (frame_link rc s) o /\ 0 <= stack s /\ 0 <= frame_link rc s) ->
  local_homes w md c l u (scanned w K v origin (lc_mem l)) ro.
Proof.
  intros f sy BP Valid Fn Plan Ctx Body State Homes Heap B M Map pl' rc' P C F x n b obj root Member At Test X j J.
  fold sy f in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  assert (Any : local_objects f <> []) by (intro Bad; fold f in Member; now rewrite Bad in Member).
  destruct (Map Any F) as (Link & Loaded & Row & Stack & Low).
  apply (retain_target _ _ _ _ _ _ _ _ _ _ Heap (Homes _ _ Plan Ctx F _ _ _ _ _ Member At Test X j J)).
  rewrite BP. refine (local_target _ _ _ _ _ _ s _ _ _ _ _ _ _ _ _ _ j Valid Fn Plan Ctx Member X B M Link Loaded Row Stack Low _ _ J).
  all: unfold live in State; rewrite BP in State.
  all: destruct (State Any) as (_ & _ & Data); destruct (lf_at (lc_frame l)) as [|label [p|]|]; try now elim (Body label).
  all: destruct Data as (_ & _ & _ & _ & _ & _ & All); destruct (All pl rc Plan Ctx x n Member) as [_ Data];
    destruct (existsb _ _) in Data; [destruct Data; congruence|];
    destruct Data as (base & _ & _ & _ & _ & _ & _ & other & d & Obj & _ & R & Ptr & Count & _);
    unfold storage in X; rewrite Obj,R in X; injection X as -> ->; assumption.
Qed.

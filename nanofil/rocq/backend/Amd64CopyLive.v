(** All the loads in the loop write the same scalar
    temporary. The number of definitions grows with
    the body. The set of names stays fixed, so the
    compiler can use the same [[live|liveness]] solution
    for every list of moves. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi
  Amd64Patch Amd64WordMoves Amd64MovesFuse Amd64EmitReuse Amd64EmitOrder
  Amd64PatchFuse Amd64AllocatedFrame Amd64EmitRanges Amd64PatchPlan Amd64MovesPlan
  Amd64EmitSort Amd64CopyLoop Amd64CopyEvidence Amd64CopyFuse.
From Stdlib Require Import Sorting.Sorted.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition copy_params := [(P,TAtom "p");(L,TAtom "count")].



Definition copy_temps :=
  [(TAtom "count", L);(TAtom "i", L);(TAtom "more", W);(TAtom "next", L);
   (TAtom "p", P);(TAtom "y", L)].

Lemma copy_temp_list n s d ms :
  exists ts, Forall (eq value_temp) ts /\
    frame_temps copy_params (copy_fblocks n (moves s d ms)) =
    [(TAtom "p",P);(TAtom "count",L);(TAtom "i",L);value_temp] ++ ts ++
    [(TAtom "next",L);(TAtom "more",W)].
Proof.
  exists (flat_map finst_defs (map move_reuse ms)). split.
  - induction ms as [|[[] z] ms IH]; [constructor| |exact IH].
    constructor; [reflexivity|exact IH].
  - unfold frame_temps.
    cbn [copy_params copy_fblocks copy_fused move_fused moves map flat_map fb_insts fb_phis
      move_check move_reuse direction word_access finst_defs app].
    rewrite flat_map_app, app_nil_r. reflexivity.
Qed.

Lemma copy_sorted n s d ms :
  Order.sort temp_compare (frame_temps copy_params (copy_fblocks n (moves s d ms))) = copy_temps.
Proof.
  destruct (copy_temp_list n s d ms) as (ts & Same & Temps).
  rewrite Temps. apply sort_support.
  - repeat constructor.
  - intros t Member. rewrite !in_app_iff in Member.
    unfold copy_temps,value_temp in *. rewrite Forall_forall in Same.
    destruct Member as [Head|[InTail|Last]].
    + cbn [In] in *. tauto.
    + specialize (Same t InTail). cbn [In]. tauto.
    + cbn [In] in *. tauto.
  - intros t Member. rewrite !in_app_iff.
    unfold copy_temps, value_temp in *. cbn [In] in *. tauto.
Qed.


(** ## Live values at the loop header

    Each new move uses the pointer. The first load
    has already defined the scalar that supplies the
    stores. The body therefore needs only the pointer
    from its predecessors in addition to the count
    supplied by the [[phi]]. *)

Definition record_uses ev i :=
  fold_left (fun ev d => def_event ev (fst d)) (finst_defs i)
    (fold_left use_event (finst_uses i) ev).

Definition trip_defs (defs : nmap unit) :=
  nm_mem (TAtom "p") defs = false /\
  nm_mem (TAtom "i") defs = true /\
  nm_mem (TAtom "y") defs = true.

Lemma copy_uses ms defs gen kill :
  trip_defs defs ->
  exists last gs ks, trip_defs last /\ Forall (eq (TAtom "p")) gs /\ Forall (eq (TAtom "y")) ks /\
  fold_left record_uses (map move_reuse ms) (mkEvents defs gen kill) =
    mkEvents last (gs ++ gen) (ks ++ kill).
Proof.
  revert defs gen kill. induction ms as [|[[] z] ms IH]; intros defs gen kill Defined.
  - exists defs,[],[]. split; [exact Defined|]. repeat split; constructor.
  - assert (New : trip_defs (nm_add (TAtom "y") tt defs)).
    { unfold trip_defs. rewrite !nm_mem_add.
      destruct Defined as (P0 & Phi & Y). rewrite P0,Phi,Y. now repeat split. }
    destruct (IH _ (TAtom "p" :: gen) (TAtom "y" :: kill) New)
      as (last & gs & ks & Live & G & K & E).
    exists last,(gs ++ [TAtom "p"]),(ks ++ [TAtom "y"]).
    split; [exact Live|]. split; [apply Forall_app; split; [exact G|now repeat constructor]|].
    split; [apply Forall_app; split; [exact K|now repeat constructor]|].
    rewrite <- !app_assoc.
    change (fold_left record_uses (map move_reuse ms)
      (def_event (use_event (mkEvents defs gen kill) (TAtom "p")) (TAtom "y")) =
      mkEvents last (gs ++ TAtom "p" :: gen) (ks ++ TAtom "y" :: kill)).
    unfold use_event.
    cbn [ev_defined]. rewrite (proj1 Defined). exact E.
  - destruct (IH _ (TAtom "p" :: gen) kill Defined)
      as (last & gs & ks & Live & G & K & E).
    exists last,(gs ++ [TAtom "p"]),ks.
    split; [exact Live|]. split; [apply Forall_app; split; [exact G|now repeat constructor]|].
    split; [exact K|]. rewrite <- app_assoc.
    change (fold_left record_uses (map move_reuse ms)
      (use_event (use_event (mkEvents defs gen kill) (TAtom "y")) (TAtom "p")) =
      mkEvents last (gs ++ TAtom "p" :: gen) (ks ++ kill)).
    unfold use_event. destruct Defined as (P0 & Phi & Y).
    cbn [ev_defined]. rewrite Y. cbn [ev_defined]. rewrite P0. exact E.
Qed.

Lemma after_count defs gen kill :
  trip_defs defs ->
  fold_left use_event (jump_uses copy_branch)
    (fold_left record_uses (map FPlain copy_count) (mkEvents defs gen kill)) =
  mkEvents (nm_add (TAtom "more") tt (nm_add (TAtom "next") tt defs))
    gen (TAtom "more" :: TAtom "next" :: kill).
Proof.
  intros (_ & Counter & _).
  change (use_event (def_event (use_event (def_event
    (use_event (mkEvents defs gen kill) (TAtom "i")) (TAtom "next")) (TAtom "next"))
    (TAtom "more")) (TAtom "more") =
    mkEvents (nm_add (TAtom "more") tt (nm_add (TAtom "next") tt defs))
      gen (TAtom "more" :: TAtom "next" :: kill)).
  unfold use_event. cbn [ev_defined]. rewrite Counter.
  cbn [ev_defined def_event]. rewrite !nm_mem_add. reflexivity.
Qed.

Definition trip_reads := [TAtom "p"].
Definition trip_writes := [TAtom "i";TAtom "more";TAtom "next";TAtom "y"].

Lemma trip_gen_kill n s d ms :
  block_gen_kill (mkFBlock (TAtom "loop") copy_phi (copy_fused n (moves s d ms)) copy_branch) =
    (trip_reads,trip_writes).
Proof.
  unfold block_gen_kill.
  set (gen := [TAtom "p";TAtom "p";TAtom "p"]).
  set (kill := [TAtom "y";TAtom "i"]).
  set (defs := nm_add (TAtom "y") tt (nm_add (TAtom "i") tt nm_empty)).
  set (ev := fold_left record_uses (map move_reuse ms) (mkEvents defs gen kill)).
  cbn [fb_insts copy_fused move_fused moves map app fold_left].
  rewrite fold_left_app.
  change ((nsort (ev_gen (fold_left use_event (jump_uses copy_branch)
                (fold_left record_uses (map FPlain copy_count) ev))),
           nsort (ev_kill (fold_left use_event (jump_uses copy_branch)
                (fold_left record_uses (map FPlain copy_count) ev)))) =
          (trip_reads,trip_writes)).
  assert (Defined : trip_defs defs) by now repeat split.
  unfold ev. destruct (copy_uses ms defs gen kill Defined)
    as (last & gs & ks & Ready & G & K & Uses).
  rewrite Uses, (after_count _ _ _ Ready).
  change ((nsort (gs ++ gen),nsort (TAtom "more" :: TAtom "next" :: ks ++ kill)) =
     (trip_reads,trip_writes)).
  rewrite Forall_forall in G,K. f_equal.
  - apply sort_support; [repeat constructor| |].
    + intros t Seen. apply in_app_or in Seen as [InG|InP].
      * left. now apply G.
      * unfold gen in InP. cbn [trip_reads In] in *. tauto.
    + intros t [<-|[]]. apply in_or_app. right. now left.
  - apply sort_support; [repeat constructor| |].
    + intros t [<-|[<-|Seen]]; [right; now left|right; right; now left|].
      apply in_app_or in Seen as [InK|InY].
      * right. right. right. left. now apply K.
      * unfold kill in InY. cbn [In trip_writes] in *. tauto.
    + intros t Seen. cbn [In]. rewrite in_app_iff. cbn [kill trip_writes In] in *. tauto.
Qed.


Definition copy_shape := copy_fblocks 8 (moves 0 0 []).

Definition copy_live :=
  match temp_liveness copy_shape with
  | Some sets => sets
  | None => (nm_empty,nm_empty)
  end.

Lemma liveness_sample : temp_liveness copy_shape = Some copy_live.
Proof. vm_compute. reflexivity. Qed.

Theorem copy_liveness n s d ms :
  temp_liveness (copy_fblocks n (moves s d ms)) = Some copy_live.
Proof.
  rewrite <- liveness_sample. unfold temp_liveness,copy_shape.
  cbn [copy_fblocks map]. rewrite !trip_gen_kill. reflexivity.
Qed.

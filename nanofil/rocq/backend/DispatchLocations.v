(** A pointer call saves the suffix just after the raw call. The
    machine can start the result moves at the same address after the
    caller has stepped over any source marks in that suffix. *)
From Stdlib Require Import List Arith Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Plan Layout Regs Fuse Amd64Survives SelectLayout SelectDriver
  SelectWindows SelectLiveness SelectDirect SelectAccessSource Located SelectInv.
From Backend Require CallLocations.
Import ListNotations.
Local Open Scope list_scope.

(** The group can own only some of the marks. Recover the exact caller
    first, then move the boundary to any split of the entire suffix. *)
Theorem source_at pl b eb pre g post off op q p res args raw :
  aligned pl b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [op] -> source_count op = 2 ->
  call_suffix b eb off = Let q F CheckFunction [Tmp p] :: RawCall res (Tmp q) args :: raw ->
  exists lead, prepared_insts lead = [] /\
    source g ++ flat_map source post ++ residual b (pre ++ g :: post) =
      lead ++ Let q F CheckFunction [Tmp p] :: RawCall res (Tmp q) args :: raw /\
    forall marks rest, raw = marks ++ rest -> prepared_insts marks = [] ->
      exists h after, aligned pl b eb (pre ++ h :: after) /\ chosen h = [op] /\
        flat_map source after ++ residual b (pre ++ h :: after) = rest.
Proof.
  intros Align Prefix Pick Count Tail. pose proof Align as (_ & _ & Body & _ & _ & _ & Groups).
  apply Forall_app in Groups as [Earlier Groups]. pose proof (Forall_inv Groups) as Cover.
  unfold interval in Cover. rewrite Pick in Cover. inversion Cover as [|xs y other ys C More Eq]; subst.
  inversion More; subst. rewrite app_nil_r in Eq.
  destruct (split_locations (source g)) as (lead & xs' & Src & Skip & Head).
  rewrite Src in Eq. unfold prepared_insts in Eq,Skip. rewrite flat_map_app,Skip in Eq.
  pose proof (selected_length _ _ C) as Size. rewrite Count,Eq in Size.
  unfold call_suffix in Tail. rewrite <- Prefix,(preceding_length _ Earlier),Body,flat_map_app,<- app_assoc,seek_app in Tail.
  cbn [flat_map] in Tail. rewrite Src, <- !app_assoc in Tail.
  assert (Zero : length (filter unlocated lead) = 0) by (rewrite source_length; unfold prepared_insts; now rewrite Skip).
  rewrite <- Zero,seek_app in Tail. destruct xs' as [|i trail]; [discriminate|].
  assert (First : seek 0 (i :: trail ++ flat_map source post ++ residual b (pre ++ g :: post)) =
    i :: trail ++ flat_map source post ++ residual b (pre ++ g :: post)) by (destruct i; try contradiction; reflexivity).
  cbn [app] in Tail. rewrite First in Tail. injection Tail as -> Tail. destruct trail as [|a trail]; [discriminate|].
  injection Tail as -> Tail. change (S (S (length (prepared_insts trail))) = 2) in Size.
  assert (Empty : prepared_insts trail = []) by (apply length_zero_iff_nil; lia).
  exists lead. split; [exact Skip|]. split; [now rewrite Src,<- app_assoc,<- Tail|].
  intros marks rest Split Quiet. set (front := lead ++ Let q F CheckFunction [Tmp p] :: RawCall res (Tmp q) args :: marks).
  set (tail := flat_map source post ++ residual b (pre ++ g :: post)) in *.
  assert (Whole : source g ++ tail = front ++ rest).
  { unfold front. rewrite Src,<- !app_assoc. cbn [app]. now rewrite Tail,Split. }
  assert (A : prepared_insts front = prepared_insts (source g)).
  { unfold front,prepared_insts in *. rewrite Src,!flat_map_app. cbn [flat_map]. now rewrite Quiet,Empty. }
  assert (B : prepared_insts rest = prepared_insts tail).
  { rewrite Split in Tail. apply (f_equal prepared_insts) in Tail. unfold prepared_insts in *.
    now rewrite !flat_map_app,Empty,Quiet in Tail. }
  destruct (CallLocations.boundary _ _ _ _ _ _ _ _ Align Whole A B) as (after & Next & End).
  eexists. exists after. exact (conj Next (conj Pick End)).
Qed.

(** Both source points name the same return address. The caller can
    bind any result before crossing the marks, including a pointer
    whose lower word still has to move to its stack slot. *)
Theorem resume os md x n eb b pre g post off op q p res args raw :
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) ->
  action x = Instruction n eb off op -> nth_error (fn_blocks (fn x)) n = Some b ->
  nth_error (allocated_blocks (lowered x)) n = Some eb ->
  aligned (lowered x) b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [op] -> source_count op = 2 ->
  call_suffix b eb off = Let q F CheckFunction [Tmp p] :: RawCall res (Tmp q) args :: raw ->
  exists marks rest h after, raw = marks ++ rest /\ prepared_insts marks = [] /\ real_head rest /\
    aligned (lowered x) b eb (pre ++ h :: after) /\ chosen h = [op] /\
    flat_map source after ++ residual b (pre ++ h :: after) = rest /\
    ordinary_cut os md (finish os x) /\
    forall ge lo st locals cs m fuel,
      let frame xs := mkLFrame (fn x) st locals None (Exec (b_label b) xs (b_jump b)) in
      let at_suffix xs := mkLConfig (frame xs) cs m fuel in
      scalar_shift (frame raw) (frame rest) /\ local_path ge lo [] (at_suffix raw) (at_suffix rest) /\
      (forall pc, In pc (resumes os md x) -> site os md x (at_suffix raw) pc /\ site os md x (at_suffix rest) pc) /\
      exists y, site os md y (at_suffix rest) (finish os x).
Proof.
  intros X Listed Act B E Align Prefix Pick Count Tail.
  destruct (source_at _ _ _ _ _ _ _ _ _ _ _ _ _ Align Prefix Pick Count Tail) as (lead & Skip & Src & Move).
  destruct (split_locations raw) as (marks & rest & Split & Quiet & Head).
  destruct (Move marks rest Split Quiet) as (h & after & Next & Chosen & Rest).
  destruct (call_successor os md x n eb b pre h after off op X Listed Act B E Next Prefix Chosen
    ltac:(now rewrite Rest)) as [Cut Site]. rewrite Rest in Site.
  exists marks,rest,h,after. split; [exact Split|]. split; [exact Quiet|]. split; [exact Head|].
  split; [exact Next|]. split; [exact Chosen|]. split; [exact Rest|]. split; [exact Cut|].
  intros ge lo st locals cs m fuel frame at_suffix.
  split; [rewrite Split; now apply scalar_cross|]. split; [rewrite Split; now apply local_locations|].
  split; [|apply Site; reflexivity]. intros pc Return.
  assert (At : forall ms xs, raw = ms ++ xs -> prepared_insts ms = [] -> site os md x (at_suffix xs) pc).
  { intros ms xs Eq Empty. destruct (Move ms xs Eq Empty) as (k & back & Aligned & K & Back).
    split; [exact X|]. split; [reflexivity|]. split; [exact Listed|].
    unfold matches. rewrite Act. right. split; [exact Return|].
    exists b,(pre ++ [k]),back. split; [exact B|]. split; [exact E|]. rewrite <- app_assoc.
    split; [exact Aligned|]. pose proof Aligned as (_ & _ & _ & Ops & _).
    rewrite flat_map_app in Ops. cbn [flat_map] in Ops. rewrite K in Ops.
    assert (Len : length (flat_map chosen pre) = off).
    { pose proof (f_equal (@length _) Ops) as Size. rewrite Prefix,length_app,length_firstn in Size.
      rewrite Prefix,length_firstn. cbn [app length] in Size. lia. }
    rewrite flat_map_app. cbn [flat_map]. rewrite K,Ops.
    replace (S off) with (length (flat_map chosen pre ++ [op])) by (rewrite length_app,Len; cbn; lia).
    rewrite app_nil_r,app_assoc,firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag.
    cbn [firstn skipn app]. rewrite app_nil_r. split; [reflexivity|]. split; [reflexivity|]. now rewrite Back. }
  split; [exact (At [] raw eq_refl eq_refl)|exact (At marks rest Split Quiet)].
Qed.

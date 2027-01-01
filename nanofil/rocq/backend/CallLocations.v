(** A suspended caller remembers the exact instruction after the call.
    The machine returns to the result moves, then reaches the next cut.
    The source may take several location steps there without moving
    the machine or changing any result. *)
From Stdlib Require Import List Arith Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Plan Layout Regs Fuse Amd64Survives SelectLayout SelectDriver
  SelectWindows SelectLiveness SelectDirect SelectAccessSource Located.
Import ListNotations.

(** Moving a boundary across location markers preserves the chosen
    instructions. Some markers may belong to the terminator, so we
    split the remaining source again at the same prepared length. *)
Lemma boundary pl b eb pre g post front rest :
  aligned pl b eb (pre ++ g :: post) ->
  source g ++ flat_map source post ++ residual b (pre ++ g :: post) = front ++ rest ->
  prepared_insts front = prepared_insts (source g) ->
  prepared_insts rest = prepared_insts (flat_map source post ++ residual b (pre ++ g :: post)) ->
  let h := Group front (chosen g) in
  exists after, aligned pl b eb (pre ++ h :: after) /\
    flat_map source after ++ residual b (pre ++ h :: after) = rest.
Proof.
  intros (Name & Phis & Body & Ops & J & End & All) Split First Last h.
  apply Forall_app in All as [Before More]. apply Forall_cons_iff in More as [One Tail].
  unfold prepared_insts in Last. rewrite flat_map_app in Last.
  destruct (prepared_split _ _ _ Last) as (xs & ys & R & A & B).
  set (after := [Group xs (flat_map chosen post)]).
  assert (Source : b_insts b = flat_map source (pre ++ h :: after) ++ ys).
  { rewrite Body,!flat_map_app. cbn [flat_map after h source]. rewrite app_nil_r, <- !app_assoc.
    now rewrite Split,R. }
  assert (Rest : residual b (pre ++ h :: after) = ys).
  { unfold residual. now rewrite Source,skipn_app,skipn_all,Nat.sub_diag. }
  exists after. unfold aligned. rewrite Rest. split; [|cbn [after flat_map source]; now rewrite app_nil_r].
  split; [exact Name|]. split; [exact Phis|]. split; [exact Source|].
  split; [rewrite Ops,!flat_map_app; cbn [after h flat_map chosen]; now rewrite app_nil_r|].
  split; [exact J|]. split.
  - unfold ending in *. destruct (eb_jump eb); rewrite B; exact End.
  - apply Forall_app. split; [exact Before|]. constructor.
    + unfold interval. cbn [h source chosen]. now rewrite First.
    + constructor; [|constructor]. unfold interval. cbn [source chosen]. rewrite A. now apply intervals_cover.
Qed.

(** The same call admits two source boundaries. The first is the one
    the return step restores. The second supplies the real head that
    the existing call window needs. The path between them works for
    every store, including one that already holds the return value. *)
Theorem resume os md x n eb b pre g post off op :
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) ->
  action x = Instruction n eb off op -> nth_error (fn_blocks (fn x)) n = Some b ->
  nth_error (allocated_blocks (lowered x)) n = Some eb ->
  aligned (lowered x) b eb (pre ++ g :: post) -> flat_map chosen pre = firstn off (eb_insts eb) ->
  chosen g = [op] -> source_count op = 1 ->
  exists i raw marks rest h after,
    call_suffix b eb off = i :: raw /\ raw = marks ++ rest /\ prepared_insts marks = [] /\
    real_head rest /\ aligned (lowered x) b eb (pre ++ h :: after) /\ chosen h = [op] /\
    flat_map source after ++ residual b (pre ++ h :: after) = rest /\
    (forall pc l, In pc (resumes os md x) -> lf_fn (lc_frame l) = fn x ->
      lf_at (lc_frame l) = Exec (b_label b) raw (b_jump b) -> site os md x l pc) /\
    ordinary_cut os md (finish os x) /\
    forall ge lo st locals cs m fuel,
      let at_suffix xs := mkLConfig (mkLFrame (fn x) st locals None (Exec (b_label b) xs (b_jump b))) cs m fuel in
      local_path ge lo [] (at_suffix raw) (at_suffix rest) /\
      exists y, site os md y (at_suffix rest) (finish os x).
Proof.
  intros X Listed Act B E Align Prefix Pick Count.
  destruct (call_source _ _ _ _ _ _ _ _ Align Prefix Pick Count) as (lead & i & trail & Src & _ & Empty & Suffix).
  set (tail := flat_map source post ++ residual b (pre ++ g :: post)) in *.
  set (raw := trail ++ tail) in *. destruct (split_locations raw) as (marks & rest & Split & Skip & Head).
  assert (First : prepared_insts (lead ++ [i]) = prepared_insts (source g)).
  { rewrite Src. unfold prepared_insts in *. rewrite !flat_map_app. change (i :: trail) with ([i] ++ trail).
    now rewrite flat_map_app,Empty,app_nil_r. }
  assert (Last : prepared_insts raw = prepared_insts tail).
  { unfold raw,prepared_insts. unfold prepared_insts in Empty. now rewrite flat_map_app,Empty. }
  assert (Whole : source g ++ tail = (lead ++ [i]) ++ raw) by (unfold raw; rewrite Src,<- !app_assoc; reflexivity).
  destruct (boundary _ _ _ _ _ _ _ _ Align Whole First Last) as (back & Aligned & Back).
  assert (Moved : source g ++ tail = ((lead ++ [i]) ++ marks) ++ rest) by now rewrite Whole,Split,app_assoc.
  assert (F : prepared_insts ((lead ++ [i]) ++ marks) = prepared_insts (source g)).
  { unfold prepared_insts in *. now rewrite flat_map_app,Skip,app_nil_r. }
  assert (L : prepared_insts rest = prepared_insts tail).
  { rewrite Split in Last. unfold prepared_insts in *. now rewrite flat_map_app,Skip in Last. }
  destruct (boundary _ _ _ _ _ _ _ _ Align Moved F L) as (after & Next & Rest).
  set (h := Group ((lead ++ [i]) ++ marks) (chosen g)) in *.
  assert (Chosen : chosen h = [op]) by exact Pick.
  exists i,raw,marks,rest,h,after. split; [exact Suffix|]. split; [exact Split|]. split; [exact Skip|].
  split; [exact Head|]. split; [exact Next|]. split; [exact Chosen|]. split; [exact Rest|]. split.
  - intros pc l Return Fn Pt. split; [exact X|]. split; [exact Fn|]. split; [exact Listed|].
    unfold matches. rewrite Act,Pt. right. split; [exact Return|].
    set (k := Group (lead ++ [i]) (chosen g)) in *.
    exists b,(pre ++ [k]),back. split; [exact B|]. split; [exact E|]. rewrite <- app_assoc.
    split; [exact Aligned|]. pose proof Aligned as (_ & _ & _ & Ops & _).
    rewrite flat_map_app in Ops. cbn [flat_map k chosen] in Ops. rewrite Pick in Ops.
    assert (Len : length (flat_map chosen pre) = off).
    { pose proof (f_equal (@length _) Ops) as Size. rewrite Prefix,length_app,length_firstn in Size.
      rewrite Prefix,length_firstn. cbn [app length] in Size. lia. }
    rewrite flat_map_app. cbn [flat_map k chosen]. rewrite Pick,Ops.
    replace (S off) with (length (flat_map chosen pre ++ [op])) by (rewrite length_app,Len; cbn; lia).
    rewrite app_nil_r.
    rewrite app_assoc,firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag.
    cbn [firstn skipn app]. rewrite app_nil_r. split; [reflexivity|]. split; [reflexivity|]. now rewrite Back.
  - destruct (call_successor os md x n eb b pre h after off op X Listed Act B E Next Prefix Chosen
      ltac:(now rewrite Rest)) as [Cut Site]. rewrite Rest in Site. split; [exact Cut|].
    intros ge lo st locals cs m fuel at_suffix. split; [rewrite Split; now apply local_locations|].
    apply Site; reflexivity.
Qed.

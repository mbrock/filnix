(** Before a function reads or writes a local, it must find the
    object it allocated earlier. We recover the object's address
    and show which byte the [[check]] allows the function to use. *)
From Stdlib Require Import List Relations ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Plan Abi Layout Regs Fuse Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectDriver SelectCompare SelectAccessStep SelectFragment SelectLiveness SelectLocalPrefix SelectLocalState SelectLocalInit.
From Backend Require LocatedFrameDemand LocatedCuts SelectRuntime SelectLocalOrder Amd64LocalAccessSource.
Import ListNotations.
Local Open Scope Z_scope.

Lemma declared w md c f pl rc st locals cs b before lead rest m fuel u q x off n r al size s :
  let check := Let q A (CheckLocal x off n r al) [] in
  let l := cursor f st locals cs (b_label b) (lead ++ check::rest) (b_jump b) m fuel in
  validated md -> In (IFunc f) md -> live w md c l u -> In (x,size) (local_objects f) -> In b (fn_blocks f) ->
  b_insts b = before ++ lead ++ check::rest -> prepared_insts lead = [] ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  active md s l u -> layout_ok f pl rc x size = true /\
  exists base, lookup x locals = Some (Some base) /\
    installed (SelectRuntime.local_space w) rc s u m x size base.
Proof.
  intros check l Valid Fn Live Member At Body Skip Plan Ctx Active.
  assert (Objects : local_objects f <> []) by (intro E; rewrite E in Member; contradiction).
  destruct (Live Objects) as (_ & _ & _ & _ & Low & Span & High & _ & All). rewrite (active_base _ _ _ _ Active) in All.
  specialize (All pl rc Plan Ctx x size Member). cbn [l cursor lf_at lc_frame remaining] in All.
  rewrite (skip_declarations _ _ Skip) in All. rewrite app_assoc in Body.
  change (declarations (check :: rest)) with (declarations rest) in All.
  rewrite (SelectLocalOrder.checked_before _ _ _ _ _ _ _ _ _ _
    (Amd64LocalAccessSource.checked_locals _ _ Valid Fn) At Body) in All.
  destruct All as (Test & base & Found & Value). split; [exact Test|]. exists base. split; [exact Found|].
  eapply widen; [exact Low|eapply Z.le_trans; [exact (proj2 Span)|exact High]|exact Value].
Qed.

Lemma checked_local ge md f pl rc st locals cs b locs rest j m fuel q x off n r al base :
  let lo := layout_of md in let pm := lo_place lo f in
  let check := Let q A (CheckLocal x off n r al) [] in
  let l := cursor f st locals cs b (check::locs ++ rest) j m fuel in
  validated md -> In (IFunc f) md -> pm = allocated_placement f pl rc ->
  In (q,A) (function_temps f) -> prepared_insts locs = [] -> lookup x locals = Some (Some base) ->
  access_res m (addr base+off) (Obj base) n r al = Some ok ->
  exists last, local_path ge lo [] l (cursor f last locals cs b rest j m fuel) /\
    only_ghosts st last /\ lookup q (view pm last) = Some (WPtr (mkPtr (addr base+off) (Obj base))).
Proof.
  intros lo pm check l Valid At Pm Member Skip Local Access.
  pose proof (valid_function_temps _ _ Valid At) as Unique.
  assert (Inventory : pm_temps pm = function_temps f) by now rewrite Pm.
  assert (Only : forall k, In (q,k) (pm_temps pm) -> k = A).
  { rewrite Inventory. intros k InK. exact (LocatedCuts.unique_class _ _ _ _ Unique InK Member). }
  assert (Ghost : pm_home pm q = HGhost q false).
  { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
    exfalso. exact (LocatedFrameDemand.proof_absent _ pl _ _ Unique H (or_introl eq_refl) Member). }
  rewrite <- Inventory in Member.
  destruct (check_binding ge lo f st locals cs b (locs ++ rest) j m fuel q (CheckLocal x off n r al) []
    (addr base+off) (Obj base) ok Member Only Ghost
    ltac:(cbn [inst_step frame_of lc_frame cursor fr_locals lf_locals]; now rewrite Local,Access) I)
    as (last & Step & More & Value).
  exists last. split; [|now split]. eapply rt_trans; [|exact (local_locations ge lo [] f last locals cs b locs rest j m fuel Skip)].
  apply rt_step. split; [exact Step|]. split; [reflexivity|]. split; [reflexivity|]. intros name Class [<-|[]].
  rewrite Inventory in Only. specialize (Only _ Class). discriminate.
Qed.

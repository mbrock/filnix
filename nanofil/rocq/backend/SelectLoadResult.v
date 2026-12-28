(** After a successful [[check]], one register write completes the
    scalar load. We follow the IR past the ghost bindings and use
    the same destination rule as an arithmetic instruction. *)

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64File Amd64AuditEffect Amd64AllocatedHome Amd64RawLoad Located LocatedAllocation
  SelectRep SelectFile Gimso SelectFootprint SelectFragment SelectCompare SelectLet
  SelectAccessStep SelectLoadLine SelectDriver Amd64StaticUsesLines.
From Backend Require Amd64IntegerPair Amd64EmitIntegerLoad.
Import ListNotations.
Local Open Scope Z_scope.

(** Since no ghost occupies a physical home, the same machine
    represents the source point and the following raw instruction. *)
Lemma ghost_rep md entry f st last locals cs b ins rest j m fuel u :
  only_ghosts st last -> represents md entry (cursor f st locals cs b ins j m fuel) u ->
  represents md entry (cursor f last locals cs b rest j m fuel) u.
Proof.
  intros Ghost Rep.
  assert (Keep : forall s, active md s (cursor f st locals cs b ins j m fuel) u ->
    active md s (cursor f last locals cs b rest j m fuel) u).
  { intros s (pl & rc & Plan & Ctx & Body). exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
    exact (ghost_body _ _ _ _ _ _ Ghost Body). }
  destruct cs; [split; [reflexivity|now apply Keep, Rep]|].
  destruct Rep as (s & links & Chain & Body). exists s,links. split; [exact Chain|now apply Keep].
Qed.

Theorem payload_segment md {rt code} (a : addresses rt code) hs ge cut rep c f pl rc st last locals cs b ins
    locs rest j m fuel u v K ro arrays lw cap p raw n rights al q d t k z r pc :
  let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b ins j m fuel in
  let op := Let d k (RawLoad t 0) [Tmp q] in
  let before := cursor f last locals cs b (op :: locs ++ rest) j m fuel in
  let x := get_reg S64 RAX v in
  let run := segment FileCall.owned FileCall.result a hs ge lo cut rep c in
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  integer_load t k = Some z -> nm_find d (rc_reg rc) = Some r ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  pm_home pm d = HReg r -> (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc)) ->
  represents md (call_machine c) l u -> bytes v = bytes u -> mapped v = mapped u ->
  (forall s, body pm rc s last u -> body pm rc s last v) ->
  heap_on K m ro arrays u -> lower_on K m ro u lw cap -> In p (next_uses (lf_at (lc_frame l))) ->
  lookup p (view pm st) = Some (WPtr (mkPtr raw cap)) -> operand_size z <= n ->
  access_res m x cap n rights al = Some ok -> prepared_insts locs = [] ->
  lreachable ge lo l before -> only_ghosts st last -> lookup q (view pm last) = Some (WPtr (mkPtr x cap)) ->
  placed_at code pc (rraw_load rc t k d) ->
  (forall next w, lreachable ge lo l next -> after_let f locals cs b rest j m fuel None next ->
    represents md (call_machine c) next w -> private_effect (call_machine c) l u next w ->
    run (cut (S pc)) next (S pc) w) -> run false l pc v.
Proof.
  intros lo pm l op before x run Plan Ctx Width Reg Member Unique Home Saved Rep Bytes Map Keep
    Heap Root Use Input Size Pass Skip Path Ghost ProofWord Here Exit.
  destruct (load_line a c lo l v rc d t k z r K ro arrays u lw cap p raw n rights al
    Width Reg Heap Root Map Bytes Use Input Size Pass) as (Range & line & Lines & Inst & Permit & Step).
  rewrite Lines in Here. destruct (placed_tail _ _ _ _ Here) as [At _].
  destruct line as [| |opname suffix args|]; try contradiction.
  eapply line_rule; [exact At|exact Permit|]. intro h. rewrite Step.
  assert (Exact : raw_address x 0 = x).
  { unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small, get_reg_range. }
  pose proof (Amd64IntegerPair.integer_access_ok _ _ _ _ rights _ _ Read Size
    ltac:(destruct rights; reflexivity) Pass) as Allowed.
  pose proof (raw_result ge (frame_of lo (lc_frame before)) m q x cap t k z d ProofWord Exact Width Allowed) as Eval.
  assert (Kind : k = W \/ k = L) by (apply (Amd64EmitIntegerLoad.integer_class t k); unfold Amd64EmitIntegerLoad.reads_integer; now rewrite Width).
  destruct (write_result md c ge f pl rc last locals cs b locs rest j m fuel d k (RawLoad t 0) [Tmp q] u v r _
    Skip Plan Ctx Kind Member Unique Home Saved (ghost_rep _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ghost Rep)
    Bytes Map Keep Range Eval) as (next & Reach & [After State] & Mem & Callers & Origin & Mapping & Private).
  exists next. assert (Full : lreachable ge lo l next) by (eapply rt_trans; [exact Path|exact Reach]).
  split; [exact Full|]. apply Exit; [exact Full|exact After|exact State|].
  split; [exact Mem|]. split; [exact Callers|]. split; [|now split].
  intros h' cap' Cell. destruct (Origin _ _ Cell) as [src Old]. exact (proj1 Ghost _ _ Old).
Qed.

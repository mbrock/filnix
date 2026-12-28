(** A successful [[check]] leaves the destination address in RAX.
    The following store writes a register without changing any frame.
    We compare each byte with the IR store, since the register can
    contain high bits that the source value lacks. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64File Amd64AuditEffect Amd64AllocatedHome Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso SelectFootprint SelectFragment SelectCompare SelectLet SelectReturn
  SelectAccessStep SelectStoreLine SelectStoreFrame SelectDriver Amd64StaticUsesLines.
Import ListNotations.
Local Open Scope Z_scope.

Theorem store_payload md {rt code} (a : addresses rt code) hs ge cut rep c f rc st last locals cs b ins
    locs rest j m fuel u v K ro arrays lw cap p raw n al q d w k z r pc s links :
  let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b ins j m fuel in
  let op := RawStore w 0 (Tmp d) (Tmp q) in
  let before := cursor f last locals cs b (op :: locs ++ rest) j m fuel in
  let x := get_reg S64 RAX v in
  let run := segment FileCall.owned FileCall.result a hs ge lo cut rep c in
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k -> nm_find d (rc_reg rc) = Some r ->
  In (d,k) (pm_temps pm) -> pm_home pm d = HReg r ->
  chain md (call_machine c) cs s u links -> body pm rc s st u -> rc_framed rc = true -> exit_area rc s u ->
  bytes v = bytes u -> mapped v = mapped u -> (body pm rc s last u -> body pm rc s last v) ->
  heap_on K m ro arrays u -> lower_on K m ro u lw cap -> In p (next_uses (lf_at (lc_frame l))) ->
  lookup p (view pm st) = Some (WPtr (mkPtr raw cap)) -> operand_size z <= n ->
  access_res m x cap n Write al = Some ok -> prepared_insts locs = [] ->
  lreachable ge lo l before -> only_ghosts st last -> lookup q (view pm last) = Some (WPtr (mkPtr x cap)) ->
  located_operands lo before -> placed_at code pc (rraw_store rc w (Tmp d)) ->
  (access_res m x cap (operand_size z) Write 1 = Some ok ->
    forall y, reserved (call_machine c) y -> y < x \/ x + operand_size z <= y) ->
  (forall val t, let next := cursor f last locals cs b rest j (store_bytes m x (operand_size z) val) fuel in
    lreachable ge lo l next -> chain md (call_machine c) cs s t links -> body pm rc s last t ->
    mapped t = mapped u -> (forall y, bytes t y = write_at z (bytes u) x val y) ->
    access_res m x cap (operand_size z) Write 1 = Some ok -> run (cut (S pc)) next (S pc) t) ->
  run false l pc v.
Proof.
  intros lo pm l op before x run Width Class Reg Member Home Chain Body Frame Area Bytes Map Keep
    Heap Root Use Input Size Pass Skip Path Ghost ProofWord Typed Here Apart Exit.
  destruct (store_line a c lo l v rc d w z r K ro arrays u lw cap p raw n al Width Reg Heap Root Map Use Input Size Pass)
    as (Allowed & line & Lines & Inst & Permit & Step).
  rewrite Lines in Here. destruct (placed_tail _ _ _ _ Here) as [At _].
  destruct line as [| |opname suffix args|]; try contradiction.
  eapply line_rule; [exact At|exact Permit|]. intro h. rewrite Step.
  pose proof (Keep (ghost_body _ _ _ _ _ _ Ghost Body)) as Last.
  destruct (raw_store_path ge lo f last locals cs b locs rest j m fuel w z d q k r rc s v cap
    Skip Width Class Member Home Last Typed ProofWord Allowed) as (val & Write & Done).
  destruct (store_frame md (call_machine c) cs s v links pm rc last u z x (get_reg z (home_register r) v)
    (chain_bytes _ _ _ _ _ _ _ Chain Bytes) Last Frame Area (Apart Allowed)) as [Saved State].
  assert (Full : lreachable ge lo l (cursor f last locals cs b rest j (store_bytes m x (operand_size z) val) fuel))
    by (eapply rt_trans; [exact Path|exact Done]).
  eexists. split; [exact Full|]. apply (Exit val); try assumption.
  intro y. cbn [set_bytes bytes]. rewrite <- Bytes. apply Write.
Qed.

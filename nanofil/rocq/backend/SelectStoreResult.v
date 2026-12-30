(** A successful [[check]] leaves the destination address in RAX.
    The store takes its bytes from a register, slot or constant. We compare
    each byte with the IR store, since the machine operand can contain
    high bits that the source value lacks. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64File Amd64AuditEffect Amd64AllocatedHome Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso SelectFootprint SelectFragment SelectCompare SelectLet SelectReturn
  SelectAccessStep SelectStoreLine SelectStoreFrame SelectDriver Amd64StaticUsesLines SelectSpill SelectLiteral SelectScalar.
From Backend Require Amd64IntegerPair.
From Backend Require Import SelectRouting.
From Backend Require SelectInv SelectAccessSetup.
Import ListNotations.
Local Open Scope Z_scope.

Lemma store_stays {rt code} {a : addresses rt code} (mode : routing a) rc w d z :
  scalar_store_size w = Some z -> stays_on mode (rraw_store rc w d).
Proof.
  intros Width line0 InOp t0. destruct d, w; try discriminate Width; cbn [rraw_store EmitInst.width_value_class EmitOps.width_suffix] in InOp;
      repeat match type of InOp with context [match ?x with _ => _ end] => destruct x end;
      try apply in_app_or in InOp as [Load|InOp];
      try solve [eapply SelectAccessSetup.value_load_stays; exact Load];
      destruct InOp as [<-|[]]; apply ordinary_here; discriminate.
Qed.

Theorem store_payload_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c f rc st last locals cs b ins
    locs rest j m fuel u v K ro arrays lw cap p raw n al q base off d w k z pc s links :
  let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b ins j m fuel in
  let op := RawStore w off d (Tmp q) in
  let before := cursor f last locals cs b (op :: locs ++ rest) j m fuel in
  let x := get_reg S64 RAX v in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let endpc := (pc + length (rraw_store rc w d))%nat in
  scalar_store_size w = Some z -> Semantics.width_value_class w = Some k -> store_operand pm rc c s u k d ->
  chain md (call_machine c) cs s u links -> body pm rc s st u -> SelectPanic.link_ok rc = true -> exit_area rc s u ->
  bytes v = bytes u -> mapped v = mapped u -> (body pm rc s last u -> body pm rc s last v) ->
  heap_on K m ro arrays u -> lower_on K m ro u lw cap -> In p (next_uses (lf_at (lc_frame l))) ->
  lookup p (view pm st) = Some (WPtr (mkPtr raw cap)) -> operand_size z <= n ->
  access_res m x cap n Write al = Some ok -> prepared_insts locs = [] ->
  SelectLiveness.local_path ge lo [] l before -> only_ghosts st last -> lookup q (view pm last) = Some (WPtr (mkPtr base cap)) ->
  raw_address base off = x ->
  located_operands lo before -> placed_at code pc (rraw_store rc w d) ->
  rraw_store rc w d <> [] -> (forall i, (pc < i < endpc)%nat -> cut i = false) ->
  (access_res m x cap (operand_size z) Write 1 = Some ok ->
    forall y, reserved (call_machine c) y -> y < x \/ x + operand_size z <= y) ->
  (forall val t, let next := cursor f last locals cs b rest j (store_bytes m x (operand_size z) val) fuel in
    SelectLiveness.local_path ge lo [] l next -> chain md (call_machine c) cs s t links -> body pm rc s last t ->
    mapped t = mapped u -> (forall y, bytes t y = write_at z (bytes u) x val y) ->
    access_res m x cap (operand_size z) Write 1 = Some ok -> run (cut endpc) next endpc t) ->
  run false l pc v.
Proof.
  intros lo pm l op before x run endpc Width Class Operand Chain Body Frame Area Bytes Map Keep
    Heap Root Use Input Size Pass Skip Path Ghost ProofWord Exact Typed Here Nonempty Inside Apart Exit.
  pose proof (Keep (ghost_body _ _ _ _ _ _ Ghost Body)) as Last.
  pose proof (Amd64IntegerPair.integer_access_ok _ _ _ _ Write _ _ Write Size eq_refl Pass) as Allowed.
  destruct (retained_load _ _ _ _ _ _ _ _ _ _ _ z Heap Root Size Pass) as [Access _].
  assert (Grant : grant c lo l x (operand_size z) Write).
  { right. exists p,raw,cap. split; [exact Use|]. split; [exact Input|].
    eapply retained_grants; [exact Heap|exact Root|destruct z; cbn; lia|exact Allowed]. }
  destruct (store_trace a c lo l v rc d w z k pm last s ge u Width Class Operand Last
    ltac:(intros name src E; subst d; exact (Typed name src (or_introl eq_refl))) Map Access Grant)
    as (val & Eval & Trace).
  pose proof (raw_store_path ge lo f last locals cs b locs rest j m fuel w z d q base off k x cap val
    Skip Width Class Eval ProofWord Exact Allowed) as Done.
  assert (Full : SelectLiveness.local_path ge lo [] l (cursor f last locals cs b rest j (store_bytes m x (operand_size z) val) fuel))
    by (eapply rt_trans; [exact Path|exact Done]).
  set (post := fun (dst : option target) next t => dst = None /\ run (cut endpc) next endpc t).
  assert (Start : match rraw_store rc w d with [] => cut pc | _ => false end = false)
    by (destruct (rraw_store rc w d); congruence).
  pose proof (store_stays mode rc w d z Width) as Local.
  rewrite <- Start. refine (SelectInv.placed_local mode c ge lo cut rep post endpc l
    _ _ pc l v Local (rt_refl _ _ _) Here eq_refl Inside _).
  - intros dst next t i _ [-> Continue] Target. cbn [destination] in Target. now subst i.
  - refine (trace_fragment a c lo l ge pc _ v _ post Nonempty Trace _).
    intros t (mid & data & Same & -> & Bits).
    pose proof (preserve_body _ _ _ _ _ _ Same Last) as Mid. destruct Same as (B & M & _).
    rewrite Bytes in B. rewrite Map in M.
    destruct (store_frame md (call_machine c) cs s mid links pm rc last u z x data
      (chain_bytes _ _ _ _ _ _ _ Chain B) Mid Frame Area (Apart Allowed)) as [Saved State].
    eexists. split; [exact (SelectLiveness.local_run _ _ _ _ _ Full)|]. split; [reflexivity|]. apply (Exit val); try assumption.
    intro y. cbn [set_bytes bytes]. rewrite B,<- (write_at_wrap _ _ _ data y),Bits. apply write_at_wrap.
Qed.

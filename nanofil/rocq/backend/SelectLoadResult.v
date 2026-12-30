(** Once a pointer passes its [[check]], the processor reads the bits
    into a register. We show that the destination holds the value the IR
    expects and that the other values the program needs remain intact. *)

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64File Amd64AuditEffect Amd64AllocatedHome Amd64RawLoad Located LocatedAllocation
  SelectRep SelectFile Gimso SelectFootprint SelectFragment SelectCompare SelectLet
  SelectAccessStep SelectLoadLine SelectDriver Amd64StaticUsesLines SelectMoves SelectSpill SelectScalar.
From Backend Require Amd64IntegerPair.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope Z_scope.

(** The IR gives the checked pointer a name before it reads memory.
    The processor need not change any register or stack slot to account
    for that name. *)
Lemma ghost_rep md entry f st last locals cs b ins rest j m fuel u :
  only_ghosts st last -> active md entry (cursor f st locals cs b ins j m fuel) u ->
  active md entry (cursor f last locals cs b rest j m fuel) u.
Proof.
  intros Ghost Rep.
  assert (Keep : forall s, active md s (cursor f st locals cs b ins j m fuel) u ->
    active md s (cursor f last locals cs b rest j m fuel) u).
  { intros s (pl & rc & Plan & Ctx & Body). exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
    exact (ghost_body _ _ _ _ _ _ Ghost Body). }
  now apply Keep.
Qed.

(** The IR reads floating-point values as bit patterns. Unlike a narrow
    integer load, neither width needs a sign extension. *)
Lemma scalar_result ge fr m q base off x cap t k z d :
  lookup q (fr_env fr) = Some (WPtr (mkPtr base cap)) -> raw_address base off = x ->
  scalar_load t k = Some z -> access_res m x cap (Z.of_nat (size_bytes z)) Read 1 = Some ok ->
  let val := loaded_integer t k (load_bytes m x (Z.of_nat (size_bytes z))) in
  inst_step ge fr m (Let d k (RawLoad t off) [Tmp q]) =
    Some (IContinue (put d (WInt val) (fr_env fr)) (fr_locals fr) m).
Proof.
  intros Input Exact Width Pass. destruct t as [| | | |[]], k; try discriminate Width;
    try solve [eapply raw_result; eassumption].
  all: injection Width as <-; cbn [inst_step op_arg_classes map2_option value_x]; rewrite Input;
    cbn [word_at_class Ops.op_res Ops.op_res_int ptr_addr ptr_cap];
    rewrite Exact; unfold Ops.int_load_res; cbn in Pass; rewrite Pass; reflexivity.
Qed.

Definition readable c lo l u v x z := let p := get_reg S64 RAX v in
  grant c lo l p (operand_size z) Read /\ accessible z p u = true /\
  read_at z (bytes u) p = load_bytes (lc_mem l) x (operand_size z).

Lemma heap_read c lo l u v z K ro arrays lw cap p raw n r al :
  let fr := lc_frame l in let m := lc_mem l in let x := get_reg S64 RAX v in
  heap_on K m ro arrays u -> lower_on K m ro u lw cap -> In p (next_uses (lf_at fr)) ->
  lookup p (view (lo_place lo (lf_fn fr)) (lf_store fr)) = Some (WPtr (mkPtr raw cap)) ->
  operand_size z <= n -> access_res m x cap n r al = Some ok -> readable c lo l u v x z.
Proof.
  intros fr m x Heap Root Use Input Size Pass.
  destruct (payload_read _ _ _ _ _ _ _ _ _ _ _ z _ _ _ _ Heap Root Use Input Size Pass) as [Through Data].
  split; [now right|exact Data].
Qed.

Theorem payload_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c entry f pl rc st last locals cs b ins
    locs rest j m fuel u v x cap n rights al q base off d t k z pc :
  let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b ins j m fuel in
  let op := Let d k (RawLoad t off) [Tmp q] in
  let before := cursor f last locals cs b (op :: locs ++ rest) j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  scalar_load t k = Some z -> integer_destination pm rc c entry m u d ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  active md entry l u -> bytes v = bytes u -> mapped v = mapped u ->
  (forall s, body pm rc s last u -> body pm rc s last v) ->
  readable c lo l u v x z -> operand_size z <= n ->
  access_res m x cap n rights al = Some ok -> prepared_insts locs = [] ->
  lreachable ge lo l before -> only_ghosts st last -> lookup q (view pm last) = Some (WPtr (mkPtr base cap)) ->
  raw_address base off = x ->
  let finish := (pc + length (rraw_load rc t k d))%nat in
  placed_at code pc (rraw_load rc t k d) -> ((S pc < finish)%nat -> cut (S pc) = false) ->
  (forall next w, lreachable ge lo l next -> after_let f locals cs b rest j m fuel None next ->
    active md entry next w -> private_effect entry l u next w -> private_step ge lo entry before u next w ->
    run (cut finish) next finish w) -> run false l pc v.
Proof.
  intros lo pm l op before run Plan Ctx Width Dest Member Unique Rep Bytes Map Keep
    (Grant & Access & Data) Size Pass Skip Path Ghost ProofWord Exact finish Here Open Exit.
  unfold accessible in Access. rewrite <- Map in Access. rewrite <- Bytes in Data.
  destruct (load_line a c lo l v rc d t k z _ (load_bytes m x (operand_size z))
    Width eq_refl Grant Access Data) as (Range & line & Lines & Inst & Permit & Step). clear Access.
  unfold finish in *. rewrite Lines in Here,Open,Exit. destruct (placed_tail _ _ _ _ Here) as [At Tail].
  destruct line as [| |opname suffix args|]; try contradiction.
  eapply routed_line; [exact At| |exact Permit|].
  { apply ordinary_here. unfold rraw_load in Lines. destruct t as [| | | |[]], k; try discriminate Width;
      destruct (nm_find d (rc_reg rc)); injection Lines as <-; discriminate. }
  intro h. rewrite Step.
  pose proof (Amd64IntegerPair.integer_access_ok _ _ _ _ rights _ _ Read Size
    ltac:(destruct rights; reflexivity) Pass) as Allowed.
  pose proof (scalar_result ge (frame_of lo (lc_frame before)) m q base off x cap t k z d ProofWord Exact Width Allowed) as Eval.
  assert (Kind : scalar_class k) by (destruct t as [| | | |[]], k; try discriminate Width; unfold scalar_class; auto).
  assert (Done : forall next w, lreachable ge lo before next -> after_let f locals cs b rest j m fuel None next ->
    active md entry next w -> private_step ge lo entry before u next w ->
    exists after, lreachable ge lo l after /\ run (cut finish) after finish w).
  { intros next w Reach After State Result. pose proof Result as [(Mem & Callers & Origin & Mapping & Private) _].
    exists next. assert (Full : lreachable ge lo l next) by (eapply rt_trans; [exact Path|exact Reach]).
    split; [exact Full|]. unfold finish. rewrite Lines. apply Exit; [exact Full|exact After|exact State| |exact Result].
    split; [exact Mem|]. split; [exact Callers|]. split; [|now split].
    intros h' cap' Cell Nonnull. destruct (Origin _ _ Cell Nonnull) as [src Old]. exact (proj1 Ghost _ _ Old Nonnull). }
  assert (Before : active md entry before u) by (eapply ghost_rep; eassumption).
  unfold finish in Done. rewrite Lines in Done. unfold integer_destination in Dest. destruct (nm_find d _) as [r|].
  - destruct Dest as [Home Saved]. cbn [length write_back] in Done. rewrite Nat.add_1_r in Done.
    assert (Reg : k = W \/ k = L).
    { destruct Before as (pl' & rc' & _ & _ & Homes & _).
      destruct (Homes d k (HReg r) Member (or_introl (eq_sym Home))) as [Classes _].
      unfold scalar_class in Kind. intuition congruence. }
    destruct (write_result md entry ge f pl rc last locals cs b locs rest j m fuel d k (RawLoad t off) [Tmp q] u v r _
      Skip Plan Ctx Reg Member Unique Home Saved Before Bytes Map Keep Range Eval) as (next & Reach & [After State] & Result).
    exact (Done next _ Reach After State Result).
  - destruct Dest as (e & Slot & Home & Access). unfold write_back,slot_store,with_slot in Tail,Done,Open.
    rewrite Slot in Tail,Done,Open. cbn [length] in Done,Open. replace (pc+2)%nat with (S (S pc)) in Done by lia.
    exists l. split; [apply rt_refl|]. rewrite Open by lia.
    set (val := loaded_integer t k (load_bytes m x (operand_size z))). set (s := set_reg S64 RAX val v).
    assert (Body : forall a, body pm rc a last u -> body pm rc a last s) by (intros; apply scratch_body; auto).
    destruct Before as (pl' & rc' & P & C & B).
    assert (BP : get_reg S64 RBP s = get_reg S64 RBP u).
    { change (Abi.lower_function (Abi.module_symbols md) f = Some pl') in P. rewrite Plan in P. injection P as <-.
      change (allocated_context (Abi.module_symbols md) f pl = Some rc') in C. rewrite Ctx in C. injection C as <-.
      rewrite (proj1 (body_frame _ _ _ _ _ (Body entry B))). symmetry. exact (proj1 (body_frame _ _ _ _ _ B)). }
    pose proof (store_result a c lo l rc entry e s (slot_access_after _ _ _ _ _ s _ _ _ Access Bytes Map BP)) as Store.
    assert (Value : get_reg S64 RAX s = val).
    { unfold s. rewrite get_set_reg_same by easy. change (wrap (integer_size k) val = val) in Range.
      rewrite <- Range. rewrite wrap_wider by (destruct k; cbn; lia). reflexivity. }
    rewrite BP,Value in Store. destruct Store as (o & suf & ops & E & Safe & Run). injection E as <- <- <-.
    destruct (placed_tail _ _ _ _ Tail) as [Save _]. eapply routed_line; [exact Save|apply ordinary_here; discriminate|exact Safe|]. intro h'. rewrite Run.
    destruct (write_slot_result md c entry ge f pl rc last locals cs b locs rest j m fuel d k (RawLoad t off) [Tmp q] u s e val
      Skip Plan Ctx Kind Member Unique Home Access (ex_intro _ pl' (ex_intro _ rc' (conj P (conj C B))))
      Bytes Map Body Range Eval) as (next & Reach & [After State] & Result).
    exact (Done next _ Reach After State Result).
Qed.

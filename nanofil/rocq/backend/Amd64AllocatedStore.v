(** The allocated emitter stores a register operand directly through
    the checked address. It uses a scratch register for a spilled
    operand and can encode a constant in the store itself. We compare
    the bytes written by each form with the IR's integer store. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Total Amd64Frame Amd64Checks Amd64Access Amd64Flow
  Amd64RawStore Amd64Fused Amd64IR Amd64IntegerPair Amd64AllocatedHome
  Amd64AllocatedCheck Amd64AllocatedPair Amd64AllocatedConst.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Reading a temporary

    A byte or halfword store reads the low bits of a 32-bit
    operand. Reading those bits from the full register gives
    the same result as narrowing the IR operand. *)

Local Lemma direct_store rc hs w z n r s :
  integer_store_size w = Some z ->
  nm_find n (rc_reg rc) = Some r ->
  accessible z (get_reg S64 RAX s) s = true ->
  run_check hs (rraw_store rc w (Tmp n)) s =
    Some (None,set_bytes (write_at z (bytes s) (get_reg S64 RAX s)
                        (get_reg z (home_register r) s)) s).
Proof.
  intros Width D Access.
  set (a := effective_address (mkAddress RAX 0) s).
  assert (Addr : a = get_reg S64 RAX s).
  { unfold a, effective_address. cbn [address_base address_displacement].
    rewrite Z.add_0_r. apply wrap_small, get_reg_range. }
  assert (Move : exists l, rraw_store rc w (Tmp n) = [l] /\
    check_step (hs O) l s =
      match Amd64Step.step (hs O) (IStore z (home_register r) (mkAddress RAX 0)) s with
      | Amd64Step.Next u => Some (None,u)
      | Amd64Step.Fault _ => None
      end).
  { unfold rraw_store. rewrite D.
    destruct w; try discriminate Width; injection Width as <-;
      destruct r; eexists; split; reflexivity. }
  destruct Move as [l [-> Step]]. cbn [run_check]. rewrite Step.
  cbn [Amd64Step.step]. fold a. now rewrite Addr, Access.
Qed.

Local Lemma direct_store_value rc s ge live e n r w z k val :
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  allocated_represents rc live e s -> live n ->
  Semantics.value_x ge e k (Tmp n) = Some (WInt val) ->
  nm_find n (rc_reg rc) = Some r ->
  get_reg z (home_register r) s = wrap z val.
Proof.
  intros Width K Rep Live V Reg.
  assert (Class : exists u, class_size k = Some u /\ size_bits z <= size_bits u).
  { destruct w; try discriminate Width; injection Width as <-; injection K as <-;
      eexists; (split; [reflexivity|cbv [size_bits]; lia]). }
  destruct Class as [u [U Small]].
  destruct (value_x_temporary _ _ _ _ _ _ U V) as [v [Lookup ->]].
  destruct (Rep n v Live Lookup) as [l [Loc Home]].
  unfold key_pm_loc in Loc. rewrite Reg in Loc. injection Loc as <-.
  cbn [read_home] in Home. rewrite (wrap_narrower _ u _ Small), <- (wrap_narrower z S64)
    by (destruct z; cbv [size_bits]; lia).
  rewrite <- Home. unfold get_reg. now rewrite wrap_narrower by (destruct z; cbv [size_bits]; lia).
Qed.

(** A temporary that spills takes the same two moves as in the
    stack emitter. *)
Local Lemma spilled_store rc n w z :
  integer_store_size w = Some z -> nm_find n (rc_reg rc) = None ->
  rraw_store rc w (Tmp n) = raw_store (rc_cx rc) w (Tmp n).
Proof.
  intros Width D. unfold rraw_store, rload. rewrite D.
  destruct w; now try discriminate.
Qed.

(** ## The write to memory

    The destination lies outside the frame. The store can therefore
    change the heap without changing the value of any live integer,
    including an operand that the allocator had to spill. *)

Local Lemma store_moves rt hs rc ge live e w z k v val s :
  let cx := rc_cx rc in
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_represents rc live e s -> operand_live live v ->
  value_x ge e k v = Some (WInt val) ->
  accessible z (get_reg S64 RAX s) s = true ->
  (get_reg S64 RAX s + Z.of_nat (size_bytes z) <= regs s RBP - cx_size cx \/
   regs s RBP <= get_reg S64 RAX s) ->
  exists t, run_flow rt hs (rraw_store rc w v) s = Some (None,t,[]) /\
    (forall x, bytes t x = write_at z (bytes s) (get_reg S64 RAX s) val x) /\
    mapped t = mapped s /\ (forall g, g <> RDX -> regs t g = regs s g).
Proof.
  intros cx Width K L E F Rep Live V Acc Apart.
  destruct v as [n|i|g].
  - destruct (nm_find n (rc_reg rc)) as [r|] eqn:Reg.
    + eexists. split.
      * apply checked_flow. exact (direct_store _ _ _ _ _ _ _ Width Reg Acc).
      * rewrite (direct_store_value _ _ _ _ _ _ _ _ _ _ _ Width K Rep Live V Reg).
        split; [intro x; apply write_at_wrap|]. split; [reflexivity|intros; reflexivity].
    + rewrite (spilled_store _ _ _ _ Width Reg).
      assert (Class : exists u, class_size k = Some u).
      { destruct w; try discriminate Width; injection K as <-; eexists; reflexivity. }
      destruct Class as [u U].
      destruct (value_x_temporary _ _ _ _ _ _ U V) as [x [Lookup _]].
      destruct (Rep n x Live Lookup) as [loc [Location _]].
      unfold key_pm_loc in Location. rewrite Reg in Location.
      destruct (slot (rc_cx rc) (KTmp n)) as [off|] eqn:Slot; [|discriminate].
      rewrite (integer_store_bytes _ _ Width) in Apart.
      destruct (raw_store_correct cx ge (spilled rc live) e w z k (Tmp n) val s hs
                  Width K L E (ex_intro _ off Slot) (conj Live Reg) V F
                  (spilled_represents _ _ _ _ Rep) Acc Apart)
        as [t [Run [Bytes [Map [Other _]]]]].
      exists t. split; [now apply checked_flow|]. exact (conj Bytes (conj Map Other)).
  - exact (allocated_const_store rt hs rc ge e w k z i val s Width K V Acc).
  - unfold value_x in V. destruct (lookup g (ge_globals ge)); discriminate.
Qed.

Theorem allocated_raw_store rt hs rc ge live e w z k v val s :
  let cx := rc_cx rc in
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_represents rc live e s -> operand_live live v ->
  value_x ge e k v = Some (WInt val) ->
  accessible z (get_reg S64 RAX s) s = true ->
  (get_reg S64 RAX s + Z.of_nat (size_bytes z) <= regs s RBP - cx_size cx \/
   regs s RBP <= get_reg S64 RAX s) ->
  exists t, run_flow rt hs (rraw_store rc w v) s = Some (None,t,[]) /\
    (forall x, bytes t x = write_at z (bytes s) (get_reg S64 RAX s) val x) /\
    mapped t = mapped s /\ (forall g, g <> RDX -> regs t g = regs s g) /\
    allocated_represents rc live e t.
Proof.
  intros cx Width K L E F Rep Live V Acc Apart.
  destruct (store_moves rt hs rc ge live e w z k v val s Width K L E F Rep Live V Acc Apart)
    as [t [Run [Bytes [Map Other]]]].
  exists t. split; [exact Run|]. split; [exact Bytes|]. split; [exact Map|].
  split; [exact Other|]. intros n x Live' Lookup.
  eapply allocated_word_preserved; [exact L| | | |exact (Rep n x Live' Lookup)].
  - apply Other; discriminate.
  - intro r. apply Other. destruct r; discriminate.
  - intros i Range. rewrite Bytes. apply write_bytes_outside. unfold cx in Apart. lia.
Qed.

(** ## The checked store

    The check runs before any instruction of the store, including
    moves that fetch the source operand. On failure the branch
    skips every one of those instructions. *)

Lemma avoids_allocated_store dst rc w z v :
  integer_store_size w = Some z -> avoids dst (rraw_store rc w v) = true.
Proof.
  intro Width. destruct v as [n|i|g].
  - unfold rraw_store, rload, with_slot.
    destruct w; try discriminate Width; destruct (nm_find n (rc_reg rc)),
      (slot (rc_cx rc) (KTmp n)); reflexivity.
  - destruct w; try discriminate Width; try reflexivity.
    unfold rraw_store, rload, load_const_reg.
    destruct (Emit.integer_immediate false i); [reflexivity|].
    cbn [class_half]. repeat match goal with
    | |- context [if ?c then _ else _] => destruct c
    end; reflexivity.
  - destruct w; now try discriminate.
Qed.

(** The validator may have requested a stronger check than the write
    itself needs. Once it passes, the store writes exactly the low
    bytes of the source and preserves agreement elsewhere. *)
Theorem allocated_store_pair ge cfg b rest j e m p q earlier side v rt hs rc i s
    a base c live w k z val n rights al :
  let cx := rc_cx rc in
  let size := Z.of_nat (size_bytes z) in
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  supported_check n al -> size <= n -> Validate.rights_allow rights Write = true ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m a n base c side ->
  let e' := put q (WPtr (mkPtr a c)) e in
  (access_res m a c n rights al = Some ok ->
    allocated_represents rc live e s /\ operand_live live v /\
    value_x ge e' k v = Some (WInt val)) ->
  let m' := store_bytes m a size val in
  allocated_pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (RawStore w 0 v (Tmp q)) rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al) e' m'
    (fun u trace => trace = [] /\ scratch_only s u /\ allocated_represents rc live e' u /\
       (forall x, bytes u x = write_at z (bytes s) a val x) /\
       (forall x, bytes s x = m_bytes m x -> bytes u x = m_bytes m' x)).
Proof.
  intros cx size Width K N Size Allow Env L E F Ptr Obj e' Valid m'.
  refine (allocated_pair ge cfg b rest j e m p q earlier side _
            (AStore w 0 v (AtValue (Tmp p))) rt hs rc i s a base c z n rights al
            _ _ _ N Size Env L E F Ptr Obj _ eq_refl eq_refl _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. now rewrite term_eqb_refl.
  - exact (avoids_allocated_store _ _ _ _ _ Width).
  - intro Access. destruct (Valid Access) as [Rep [Live V]].
    pose proof (integer_access_ok _ _ _ _ _ _ _ _ Size Allow Access) as Pass.
    split.
    + exact (store_integer_step ge cfg b rest j e m q a c w k v val m'
               (allocated_address_exact _ _ _ _ _ Ptr) K
               (integer_store_result _ _ _ _ _ val _ Width Pass) V).
    + intros u S B A _ [Acc [Apart _]].
      assert (Placed : frame_placed cx u).
      { eapply frame_placed_preserved; [exact F| |exact (proj1 S)].
        apply (proj2 S); discriminate. }
      pose proof (allocated_prefix_preserves _ _ _ _ _ L S B Rep) as Frame.
      rewrite <- A in Acc, Apart.
      destruct (allocated_raw_store rt (advance hs (allocated_prefix rc p side n rights al))
                  rc ge live e' w z k v val u Width K L E Placed
                  (allocated_represents_checked _ _ _ _ q a c Frame) Live V Acc Apart)
        as [t [Run [Bytes [Map [Other New]]]]].
      rewrite A, B in Bytes.
      exists t, []. split; [exact Run|]. split; [reflexivity|]. split.
      * eapply scratch_after; [exact S|exact Map|]. intros. now apply Other.
      * split; [exact New|]. split; [exact Bytes|]. now apply store_agreement.
Qed.

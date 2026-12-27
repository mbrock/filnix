(** A register allocation can turn a load followed by a spill into
    one instruction. We follow the emitted move to its destination,
    including sign extension and the clearing of the upper bits on
    writes to 32-bit registers. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Access Amd64Flow Amd64RawLoad
  Amd64IR Amd64IntegerPair Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The destination

    The machine reads the object through the accumulator. When
    the destination has a register, the instruction writes that
    register directly and leaves the accumulator unchanged. *)

Local Lemma direct_load rc hs d t k z r s :
  integer_load t k = Some z ->
  nm_find d (rc_reg rc) = Some r ->
  accessible z (get_reg S64 RAX s) s = true ->
  let x := read_at z (bytes s) (get_reg S64 RAX s) in
  run_check hs (rraw_load rc t k d) s =
    Some (None,set_reg (load_target t k) (home_register r) (load_source t k z x) s).
Proof.
  intros Width D Access x.
  set (a := effective_address (mkAddress RAX 0) s).
  assert (Addr : a = get_reg S64 RAX s).
  { unfold a, effective_address. cbn [address_base address_displacement].
    rewrite Z.add_0_r. apply wrap_small, get_reg_range. }
  assert (Move : exists l, rraw_load rc t k d = [l] /\
    check_step (hs O) l s =
      match (if accessible z a s then
               Amd64Step.Next (set_reg (load_target t k) (home_register r)
                 (load_source t k z (read_at z (bytes s) a)) s)
             else Amd64Step.Fault Amd64Step.MemoryFault) with
      | Amd64Step.Next u => Some (None,u)
      | Amd64Step.Fault _ => None
      end).
  { unfold rraw_load. rewrite D.
    destruct t as [| | | |[]], k; cbn [integer_load] in Width;
      try discriminate; injection Width as <-; destruct r; eexists; split; reflexivity. }
  destruct Move as [l [-> Step]]. cbn [run_check]. now rewrite Step, Addr, Access.
Qed.

(** A spilled destination uses the accumulator and the same slot
    store as the stack emitter. *)
Local Lemma spilled_load rc d t k z :
  integer_load t k = Some z -> nm_find d (rc_reg rc) = None ->
  rraw_load rc t k d = raw_load (rc_cx rc) t k d.
Proof.
  intros Width D. unfold rraw_load. rewrite D.
  destruct t as [| | | |[]], k; cbn [integer_load] in Width; now try discriminate.
Qed.

Definition outside_register (g : gpr) (l : pm_loc) :=
  match l with
  | PmReg r => g <> home_register r
  | _ => True
  end.

(** In both cases the destination holds the same integer. The load
    can only change its destination and the accumulator. *)
Theorem allocated_raw_load rc hs d t k z l s :
  let cx := rc_cx rc in
  integer_load t k = Some z ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  key_pm_loc rc (KTmp d) = Some l ->
  accessible z (get_reg S64 RAX s) s = true ->
  let v := loaded_integer t k (read_at z (bytes s) (get_reg S64 RAX s)) in
  exists u, run_check hs (rraw_load rc t k d) s = Some (None,u) /\
    home_written rc s u d l v /\ mapped u = mapped s /\
    forall g, g <> RAX -> outside_register g l -> regs u g = regs s g.
Proof.
  intros cx Width L E F D Acc v.
  set (x := read_at z (bytes s) (get_reg S64 RAX s)).
  assert (Result : wrap (load_target t k) (load_source t k z x) = v).
  { apply Amd64RawLoad.load_result; [exact Width|apply read_at_range]. }
  assert (Full : wrap S64 v = v).
  { rewrite <- Result. apply wrap_wider.
    destruct t as [| | | |[]], k; cbv [load_target size_bits]; lia. }
  pose proof (home_cases _ _ _ D) as H. destruct l as [r|off|]; [| |contradiction].
  - exists (set_reg (load_target t k) (home_register r) (load_source t k z x) s).
    split; [exact (direct_load _ _ _ _ _ _ _ _ Width H Acc)|].
    split.
    + constructor; try assumption; try reflexivity.
      * cbn [read_home]. unfold get_reg.
        assert (Wide : load_target t k = S32 \/ load_target t k = S64)
          by (destruct t as [| | | |[]], k; cbn [load_target]; auto).
        destruct Wide as [W|W]; rewrite W in Result |- *.
        -- now rewrite regs_set_reg_32, Result.
        -- now rewrite regs_set_reg_64, Result.
      * apply regs_set_reg_other. destruct r; discriminate.
      * intros r' N. apply regs_set_reg_other. intro Eq.
        apply home_register_injective in Eq. congruence.
    + split; [reflexivity|]. intros. now apply regs_set_reg_other.
  - destruct H as [Spill Slot].
    rewrite (spilled_load _ _ _ _ _ Width Spill).
    destruct (raw_load_correct cx (fun _ => False) [] d off t k z s hs
                Width L E Slot F ltac:(intros ? ? ? H; contradiction) Acc)
      as [u [Run [_ [Bytes [Map [_ G]]]]]].
    exists u. split; [exact Run|]. split.
    + constructor; try assumption.
      * cbn [read_home]. unfold slot_address. rewrite (G RBP) by discriminate.
        rewrite Bytes, read_write_at_same. exact Full.
      * apply G; discriminate.
      * intros r _. apply G. destruct r; discriminate.
    + split; [exact Map|]. intros. now apply G.
Qed.

(** ## The checked load

    Before loading the operand, the machine runs the same [[check]]
    for every destination. A rejected access leaves every home
    untouched. A successful load changes only the destination home. *)

Lemma avoids_allocated_load dst rc d t k z :
  integer_load t k = Some z -> avoids dst (rraw_load rc t k d) = true.
Proof.
  intro Width. unfold rraw_load, slot_store, with_slot.
  destruct t as [| | | |[]], k; cbn [integer_load] in Width; try discriminate;
    destruct (nm_find d (rc_reg rc)), (slot (rc_cx rc) (KTmp d)); reflexivity.
Qed.

Lemma home_written_after_prefix rc s u t d l v :
  scratch_only s u -> bytes u = bytes s ->
  home_written rc u t d l v -> home_written rc s t d l v.
Proof.
  intros [_ G] B [D X Bytes BP Keep].
  assert (Base : regs u RBP = regs s RBP) by (apply G; discriminate).
  constructor; try assumption.
  - rewrite Bytes. unfold home_bytes, slot_address. now rewrite B, Base.
  - congruence.
  - intros r N. rewrite Keep by exact N. apply G; destruct r; discriminate.
Qed.

(** The check may require a larger span or stricter alignment than
    the load. The IR binds the proof and the result, while only
    the result needs a home in the machine. *)
Theorem allocated_load_pair ge cfg b rest j e m p q earlier side d rt hs rc i s
    a base c live l t k z n rights al :
  let cx := rc_cx rc in
  let size := Z.of_nat (size_bytes z) in
  integer_load t k = Some z ->
  supported_check n al -> size <= n -> Validate.rights_allow rights Read = true ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m a n base c side ->
  (access_res m a c n rights al = Some ok ->
    allocated_represents rc live e s /\ key_pm_loc rc (KTmp d) = Some l) ->
  let e' := put q (WPtr (mkPtr a c)) e in
  let val := loaded_integer t k (load_bytes m a size) in
  allocated_pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (Let d k (RawLoad t 0) [Tmp q]) rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al)
    (put d (WInt val) e') m
    (fun u trace => trace = [] /\ home_written rc s u d l val /\ mapped u = mapped s /\
       allocated_represents rc (allocated_after rc live d) (put d (WInt val) e') u /\
       forall g, g <> RAX -> g <> RCX -> g <> RDX -> outside_register g l -> regs u g = regs s g).
Proof.
  intros cx size Width N Size Allow Env L E F Ptr Obj Valid e' val.
  refine (allocated_pair ge cfg b rest j e m p q earlier side _
            (ALoad d k t 0 (AtValue (Tmp p))) rt hs rc i s a base c z n rights al
            _ _ _ N Size Env L E F Ptr Obj _ eq_refl eq_refl _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. destruct k; reflexivity.
  - exact (avoids_allocated_load _ _ _ _ _ _ Width).
  - intro Access. destruct (Valid Access) as [Rep D].
    pose proof (integer_access_ok _ _ _ _ _ _ _ _ Size Allow Access) as Pass.
    split.
    + apply load_integer_step; [exact (allocated_address_exact _ _ _ _ _ Ptr)|].
      exact (integer_load_ok _ _ _ _ _ _ Width Pass).
    + intros u S B A _ [Acc [_ Data]].
      assert (Placed : frame_placed cx u).
      { eapply frame_placed_preserved; [exact F| |exact (proj1 S)].
        apply (proj2 S); discriminate. }
      rewrite <- A in Acc.
      destruct (allocated_raw_load rc (advance hs (allocated_prefix rc p side n rights al))
                  d t k z l u Width L E Placed D Acc)
        as [v [Run [Home [Map Other]]]].
      rewrite A, Data in Home.
      pose proof (home_written_after_prefix _ _ _ _ _ _ _ S B Home) as Write.
      exists v, []. split; [now apply checked_flow|]. split; [reflexivity|].
      split; [exact Write|]. split; [now rewrite Map, (proj1 S)|]. split.
      * eapply home_written_represents; [exact L|exact Write|].
        now apply allocated_represents_checked.
      * intros. now rewrite Other, (proj2 S) by assumption.
Qed.

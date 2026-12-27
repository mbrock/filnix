(** We connect a reused operand to the earlier [[check]] or
    checks that justify it. The compiler puts no guard at
    this point. We recover the address from the actual moves
    and apply the permission tests to that address.

    The result includes a processor fault on an unmapped
    operand. When the transfer completes, its bytes lie inside
    the common object, and the header survives the transfer. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Validate Walk.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64LoopOperand
  Amd64LoopAttempt Amd64LoopAccess Amd64LoopPointerLoad Amd64PointerReadAttemptState
  Amd64PointerReadAttemptEntry Amd64PointerReadAttempt Amd64NativePolicy Amd64NativeOperand
  Amd64NativeTransfer Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReusePlan
  Amd64NativeReuseSites Amd64NativeReusePolicy
  Amd64NativeReuseTransfer Amd64NativeReuseFlight Amd64NativeReusePointer
  Amd64ReusePosition Amd64StaticUses Amd64StaticUsesReuse Amd64StaticUsesHistory Amd64ScalarMove.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Scalar operands

    A reused scalar access reloads only the address. We put
    the earlier lower word beside it to describe the permission
    test. The actual transfer uses the registers of this visit. *)

Definition scalar_after_history rt hs entry code s first em ac p x need raw q z n t :=
  let off := reuse_offset em p ac in
  let pc := first + off in
  let addr := mkAddress (payload_register ac) 0 in
  exists u a l,
    arrives rt hs entry code s (n-off) first u /\
    reuse_word rt em p u = Some a /\
    nth_error code pc = Some l /\
    effective_address addr t = raw_address a (Fuse.access_offset ac) /\
    forall old,
      supporting_history rt hs entry code s (n-off) u a raw q old ->
      let pair := reloaded_pair old u (raw_address a (Fuse.access_offset ac)) in
      full_transfer rt (hs n pc) l pair t z addr need (snd (access_size_align x)).

Lemma scalar_history_transfer rt hs entry code s first em b i ac p x need raw q z n t :
  access_place ac = AtValue p ->
  Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac ->
  Validate.raw_access raw = Some (q,x,Fuse.access_offset ac,need) ->
  scalar_payload ac = Some z ->
  placed_at code first (reuse_lines em b i ac) ->
  reuse_attempt rt hs entry code s first em ac p z n t ->
  scalar_after_history rt hs entry code s first em ac p x need raw q z n t.
Proof.
  intros Place Selected Raw Width Lines Attempt.
  destruct (scalar_from_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Place Selected Raw Width Lines Attempt)
    as (u & a & l & At & Word & Line & Address & Transfer).
  exists u,a,l. split; [exact At|]. split; [exact Word|].
  split; [exact Line|]. split; [exact Address|]. intros old Prior.
  exact (Transfer old (history_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prior Raw)).
Qed.

(** ## Pointer loads

    A pointer load uses the [[lower]] word from a root as
    well as the address. When that word agrees with the
    earlier guard, the policy holds on the real register
    state at the entrance to the shadow lookup. *)

Definition read_after_history rt hs entry code s first em p delta raw q part n v :=
  let steps := List.length (pointer_reuse_setup em p delta) in
  let lo := lookup_first first em p delta in
  let pos := lo + read_offset part in
  let l := read_instruction part in
  exists k u a w,
    k + steps <= n /\
    arrives rt hs entry code s k first u /\
    arrives rt hs entry code s (k + steps) lo w /\
    reuse_word rt em p u = Some a /\
    get_reg S64 RAX w = raw_address a delta /\
    reuse_root (reuse_context em) p u = Some (get_reg S64 RCX w) /\
    read_operand part v = read_target part w /\
    forall old,
      supporting_history rt hs entry code s k u a raw q old ->
      reuse_root (reuse_context em) p u = Some (get_reg S64 RCX old) ->
      native_policy w None 8 Read 8 /\
      (part = AddressPart -> full_transfer rt (hs n pos) l w v S64 (mkAddress RAX 0) Read 8).

Lemma read_history_transfer rt hs entry code s first em p delta raw q part n v :
  Validate.raw_access raw = Some (q,XPtr,delta,Read) ->
  reuse_read_attempt rt hs entry code s first em p delta part n v ->
  read_after_history rt hs entry code s first em p delta raw q part n v.
Proof.
  intros Raw (_ & k & u & a & w & Time & Before & Start & Word & Address & Root &
    Bytes & Map & Input & _ & Target & _).
  exists k,u,a,w. split; [exact Time|]. split; [exact Before|]. split; [exact Start|].
  split; [exact Word|]. split; [exact Address|]. split; [exact Root|]. split; [exact Target|].
  intros old Prior Saved.
  assert (Lower : get_reg S64 RCX w = get_reg S64 RCX old) by congruence.
  pose proof (reloaded_history_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Prior Raw Address Lower Bytes Map) as Tests.
  split; [exact Tests|]. intros ->.
  unfold load_input in Input. injection Input as Addr Base Data Mapping.
  apply full_transfer_decoded;
    [reflexivity|intros; reflexivity| |exact Data|exact Mapping|exact Tests].
  unfold effective_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r, wrap_small by apply get_reg_range. exact Addr.
Qed.

(** ## The operand at a validated position

    We fix the emitter and the instruction sequence before
    choosing an execution. The same code supplies the attempt
    and its transfer under either form of history. *)

Definition historical_operand f pl code b raw q p x off need :=
  exists ac pre em i post,
    let label := b_label b in
    let first := List.length pre in
    Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac /\
    access_place ac = AtValue p /\ Fuse.access_offset ac = off /\
    reusable_kind ac /\ (-2147483648 <= off <= 2147483647)%Z /\
    reuse_emission f pl em /\
    code = pre ++ reuse_lines em label i ac ++ post /\
    (forall rt hs entry s z n t,
      scalar_payload ac = Some z ->
      arrives rt hs entry code s n (first + reuse_offset em p ac) t ->
      reuse_attempt rt hs entry code s first em ac p z n t /\
      scalar_after_history rt hs entry code s first em ac p x need raw q z n t) /\
    (forall d, ac = ALoadPointer d off load_effects (AtValue p) ->
      x = XPtr /\ need = Read /\
      forall rt hs entry s part n v,
        let lo := lookup_first first em p off in
        (read_entry code entry lo part \/
         private_read_labels code entry lo (reuse_context em) label (decimal i)) ->
        arrives rt hs entry code s n (lo + read_offset part) v ->
        reuse_read_attempt rt hs entry code s first em p off part n v /\
        read_after_history rt hs entry code s first em p off raw q part n v).

Theorem reuse_with_history f pl code b raw q p x off need :
  Validate.raw_access raw = Some (q,x,off,need) ->
  reuse_at_operand f pl code b raw q p x off need ->
  historical_operand f pl code b raw q p x off need.
Proof.
  intros Raw (ac & pre & em & i & post & Selected & Place & Delta & Kind & Range &
    Use & Code & Scalar & Pointer).
  exists ac,pre,em,i,post. intros label first.
  split; [exact Selected|]. split; [exact Place|]. split; [exact Delta|].
  split; [exact Kind|]. split; [exact Range|]. split; [exact Use|]. split; [exact Code|].
  split.
  - intros rt hs entry s z n t Width Seen.
    destruct (Scalar _ _ _ _ _ _ _ Width Seen) as [Attempt _].
    split; [exact Attempt|]. rewrite <- Delta in Raw.
    eapply (scalar_history_transfer _ _ _ _ _ _ _ label i);
      [exact Place|exact Selected|exact Raw|exact Width| |exact Attempt].
    rewrite Code. apply placed_in_piece.
  - intros d Form. destruct (Pointer d Form) as (-> & -> & ReadAt).
    split; [reflexivity|]. split; [reflexivity|].
    intros rt hs entry s part n v lo Safe Seen.
    destruct (ReadAt _ _ _ _ _ _ _ Safe Seen) as [Attempt _]. split; [exact Attempt|].
    exact (read_history_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ Raw Attempt).
Qed.

(** The same live fact specifies which pointer the compiler
    reloads and which earlier visits the execution must supply.
    Its alignment check always matters. Other checks matter
    only when it needs a hull. *)
Definition historical_fact md f pl code b k raw q x off need :=
  exists live fa,
    let once := s_once (fn_src md f) in
    position_facts md f b k = Some (live,None) /\
    fact_of q live = Some fa /\
    (covered_access raw q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = true \/
     hull_covered raw q (f_p fa) (f_lo fa) (f_al fa) live once = true) /\
    historical_operand f pl code b raw q (f_p fa) x off need /\
    forall rt hs entry s tick u a old,
      earlier_interval rt hs entry code s tick u a (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) old ->
      (covered_access raw q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = false ->
         hull_visits rt hs entry code s tick u a old (f_p fa) live once) ->
      supporting_history rt hs entry code s tick u a raw q old.

Theorem historical_reuse sy md f pl code b k raw q x off need :
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  static_reuse md f pl code b k raw q ->
  historical_fact md f pl code b k raw q x off need.
Proof.
  intros Lower Emit Raw Reuse.
  destruct (static_reused_attempts _ _ _ _ _ _ _ _ _ _ _ _ Lower Emit Raw Reuse)
    as (live & fa & At & Found & Valid & Operand).
  exists live,fa. intros once. split; [exact At|]. split; [exact Found|]. split; [exact Valid|].
  split; [exact (reuse_with_history _ _ _ _ _ _ _ _ _ _ Raw Operand)|].
  intros rt hs entry s tick u a old.
  exact (supporting_fact _ _ _ _ _ _ _ _ _ _ _ live once fa Valid).
Qed.

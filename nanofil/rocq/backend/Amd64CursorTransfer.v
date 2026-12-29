(** The computer reloads the address of a [[raw-access|raw access]]
    from a register or a spill. We compare this word to the
    pointer named by the [[validator]] and use the object's
    header to check the omitted test on the actual operand. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Validate Walk Coverage.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Guarded Amd64Flight
  Amd64Flow Amd64Procedure Amd64LoopGuard Amd64LoopOperand Amd64LoopAttempt Amd64TraceDeterminism
  Amd64AllocatedHome Amd64NativeHeader Amd64NativeObject Amd64NativeOperand
  Amd64NativeTransfer Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReusePlan
  Amd64NativeReuseSites Amd64NativeReuseFlight Amd64NativeReusePolicy Amd64ScalarMove Amd64ReusePosition
  Amd64StaticUsesIndex Amd64StaticUsesSelect Amd64StaticUsesLines Amd64StaticUsesMap
  Amd64StaticUsesReuse Amd64CursorPermission.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope nat_scope.

(** ## The two words of the pointer

    A register can hold the address. The [[lower]] word
    stays in a root slot even when the arithmetic needs only
    the address. We check that the slots used for this pointer
    are readable, without assuming that the whole frame fits. *)

Definition cursor_slot cx key s :=
  match slot cx key with
  | Some off =>
      let addr := effective_address (slot_operand off) s in
      if accessible S64 addr s then Some (read_at S64 (bytes s) addr) else None
  | None => None
  end.

Definition cursor_home em p s :=
  let cx := reuse_context em in
  let address :=
    match reuse_reg em (Tmp p) with
    | Some r => Some (get_reg S64 (home_register r) s)
    | None => cursor_slot cx (KTmp p) s
    end in
  match address, cursor_slot cx (KLower (KTmp p)) s with
  | Some a, Some base => Some (a,base)
  | _, _ => None
  end.

Lemma cursor_home_address rt em p s a base :
  cursor_home em p s = Some (a,base) ->
  reuse_word rt em (Tmp p) s = Some a.
Proof.
  unfold cursor_home. cbn [reuse_word].
  destruct (cursor_slot _ (KLower _) _); [|destruct (reuse_reg _ _); try discriminate;
    destruct (cursor_slot _ _ _); discriminate].
  destruct (reuse_reg _ _) as [r|].
  - intro H. now injection H as <- _.
  - unfold cursor_slot, reuse_slot. destruct (slot _ _); [|discriminate].
    cbv zeta. destruct (accessible S64 _ s); [|discriminate].
    intro H. now injection H as <- _.
Qed.

(** A proof of a scalar access needs the two words, even
    though the instruction may read only one of them. A
    separate test of readability is useful when we also
    want to execute the loads from both locations. *)
Definition cursor_words em p s a base :=
  forall rt, reuse_word rt em (Tmp p) s = Some a /\
    reuse_root (reuse_context em) (Tmp p) s = Some base.

Lemma cursor_home_words em p s a base :
  cursor_home em p s = Some (a,base) -> cursor_words em p s a base.
Proof.
  intros Home rt. split; [exact (cursor_home_address _ _ _ _ _ _ Home)|].
  unfold cursor_home in Home. cbv zeta in Home.
  destruct (match reuse_reg em (Tmp p) with
    | Some r => Some (get_reg S64 (home_register r) s)
    | None => cursor_slot (reuse_context em) (KTmp p) s
    end); [|discriminate].
  unfold cursor_slot in Home. cbn [reuse_root]. unfold reuse_slot.
  destruct (slot _ _); [|discriminate].
  cbv zeta in Home. destruct (accessible S64 _ s); [|discriminate].
  now injection Home as _ <-.
Qed.

Local Lemma cursor_slot_placed cx key s off :
  slots_laid_out cx -> frame_placed cx s -> slot cx key = Some off ->
  cursor_slot cx key s = Some (read_at S64 (bytes s) (slot_address off s)).
Proof.
  intros Layout Frame Here. unfold cursor_slot. rewrite Here.
  now rewrite (slot_effective_address _ _ _ _ Layout Frame Here),
    (slot_accessible _ _ _ _ _ Layout Frame Here).
Qed.

(** The standard representation for allocated code implies
    this test for both a register and a spill. *)
Theorem allocated_cursor_home rc p s a base :
  slots_laid_out (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_pointer rc s p a base ->
  cursor_home (ReuseAllocated rc) p s = Some (a,base).
Proof.
  intros Layout Frame ((l & Home & <-) & root & Root & <-).
  unfold cursor_home. cbn [reuse_context reuse_reg]. apply home_cases in Home.
  rewrite (cursor_slot_placed _ _ _ _ Layout Frame Root).
  destruct l as [r|off|]; [now rewrite Home| |contradiction].
  destruct Home as (Spill & Slot).
  now rewrite Spill, (cursor_slot_placed _ _ _ _ Layout Frame Slot).
Qed.

Lemma stack_cursor_home cx p s a base :
  slots_laid_out cx -> frame_placed cx s -> pointer_slot cx s p a base ->
  cursor_home (ReuseStack cx) p s = Some (a,base).
Proof.
  intros Layout Frame (off & root & Slot & Root & <- & <-).
  unfold cursor_home. cbn [reuse_context reuse_reg].
  now rewrite (cursor_slot_placed _ _ _ _ Layout Frame Root),
    (cursor_slot_placed _ _ _ _ Layout Frame Slot).
Qed.

(** ## Checking the current object

    A scalar load may never read the lower word. We put
    this word and the computed address in a copy of the
    machine to describe the check that the optimizer removed.
    The [[region]] and header must still describe the same
    object when the machine loads the pointer. *)

Definition cursor_lower s base := set_reg S64 RCX base s.
Definition cursor_pair s base a := reloaded_pair (cursor_lower s base) s a.

Definition cursor_object s m pp base :=
  exists reg ro,
    ptr_cap pp = object_cap base ro /\
    object_region base (m_regions m) = Some reg /\
    (r_end reg <= 2 ^ 48)%Z /\
    header_at (cursor_lower s (addr base)) (addr base) reg ro.

Definition cursor_grant m pp base a x need :=
  let sz := access_size_align x in
  access_res m a (ptr_cap pp) (fst sz) need (snd sz) = Some ok /\
  exists reg ro, ptr_cap pp = object_cap base ro /\
    object_region base (m_regions m) = Some reg /\
    r_life reg = Live /\ (need = Write -> ro = false) /\
    (addr base <= a /\ a + fst sz <= r_end reg)%Z.

(** Only the object's header and the earlier spans connect
    the IR pointer to native memory. A successful test does
    not require any of the payload bytes to be mapped. *)
Theorem cursor_operand md f b k raw rest q x off need fa extra s m pp base :
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  cursor_witness md f b k = Some (fa,extra) ->
  cursor_object s m pp base -> cursor_accepts m pp fa extra = true ->
  let a := raw_address (ptr_addr pp) off in
  let pair := cursor_pair s (Values.addr base) a in
  get_reg S64 RCX pair = addr base /\
  cursor_grant m pp base a x need /\
  operand_tests pair None x need.
Proof.
  intros Here Raw Witness (reg & ro & Cap & Region & Fits & Header) Accepted a pair.
  pose proof (lower_range _ _ _ _ Header) as Range.
  pose proof (lower_reg _ _ _ _ Header) as Lower.
  assert (Fit : objects_fit (cursor_regions m (ptr_cap pp))).
  { apply (cursor_fits m base reg); [rewrite Cap; destruct ro; auto|exact Region|lia|exact Fits]. }
  pose proof (cursor_permission_local _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Here Raw Witness Fit Accepted) as Permit.
  assert (Keep : get_reg S64 RCX pair = get_reg S64 RCX (cursor_lower s (Values.addr base))).
  { apply reloaded_lower. }
  assert (Base : get_reg S64 RCX pair = addr base) by congruence.
  assert (Input : guard_input pair m (addr base) (ptr_cap pp)).
  { eapply preserved_input; [exact Keep|split; reflexivity|].
    rewrite Cap. exact (GuardObject _ _ _ _ _ Header Region). }
  assert (Address : get_reg S64 RAX pair = a).
  { unfold pair, cursor_pair. rewrite reloaded_address.
    unfold a, raw_address. apply Z.mod_mod. lia. }
  pose proof (proj1 (access_size_align_pos x)) as Size.
  assert (Test : operand_tests pair None x need).
  { apply (proj2 (native_permission _ _ _ _ _ need (snd (access_size_align x)) Size Base Input)).
    rewrite Address. exact Permit. }
  split; [exact Base|]. split; [|exact Test].
  unfold cursor_grant. split; [exact Permit|].
  pose proof (native_live _ _ _ _ _ _ _ Size Base Input Test) as Live.
  rewrite Address in Live. destruct Live as (i & obj & flag & _ & Eq & Rest).
  assert (i = base) by (unfold object_cap in Eq, Cap; destruct ro,flag; congruence). subst i. now exists obj,flag.
Qed.

(** ## Finding the same instruction in the output

    The map from the IR to AMD64 already gives us the
    first line of the address setup. We also retain the
    emitter's context so the home lookup uses precisely
    the register assignment that produced those lines. *)

Definition cursor_emitter sy f pl :=
  if setjmp_func f then Some (ReuseStack (plan_ctx pl))
  else option_map ReuseAllocated (allocated_context sy f pl).

Definition cursor_site sy f pl code ordinal b k raw q fa :=
  let i := Z.of_nat (plan_index (b_insts b) k) in
  exists em ac first,
    let lines := reuse_lines em (b_label b) i ac in
    cursor_emitter sy f pl = Some em /\
    reuse_emission f pl em /\
    Fuse.proven_access Fuse.Heap raw q (AtValue (f_p fa)) = Some ac /\
    located_lines sy f pl ordinal k = Some (first,lines) /\
    placed_at code first lines.

Theorem cursor_site_selected sy md f pl code ordinal b k raw rest q x off need fa extra :
  valid md = Some true -> In (IFunc f) md ->
  nth_error (fn_blocks f) ordinal = Some b ->
  skipn k (b_insts b) = raw :: rest ->
  pending_check (b_insts b) k = None ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  cursor_witness md f b k = Some (fa,extra) ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  cursor_site sy f pl code ordinal b k raw q fa.
Proof.
  intros Valid Fn Block Here Pending Raw Witness Lower Emit.
  destruct (proj1 (cursor_selected _ _ _ _ _ _ _ _ _ _ _ _ Here Raw) Witness)
    as (live & Index & Fact & _).
  destruct (indexed_native_use _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Valid Fn Block Here Raw Lower Emit)
    as (pb & fi & first & body & _ & Label & _ & Use & Position & Chosen & Lines).
  unfold fused_use in Use. rewrite Pending in Use.
  destruct Use as (live' & fa' & ac & Index' & Fact' & -> & Selected).
  rewrite Index in Index'. injection Index' as <-.
  rewrite Fact in Fact'. injection Fact' as <-.
  unfold selected_lines in Chosen. unfold cursor_site, cursor_emitter.
  destruct (setjmp_func f) eqn:Stack.
  - rewrite Label in Chosen. subst body.
    exists (ReuseStack (plan_ctx pl)),ac,first.
    exact (conj eq_refl (conj (conj Stack eq_refl)
      (conj Selected (conj Position Lines)))).
  - destruct Chosen as (rc & ei & Context & Homes & Id & Pick & Body).
    cbn [chosen_access] in Pick. rewrite Id in Pick. subst ei.
    rewrite Label in Body. subst body. rewrite Context.
    exists (ReuseAllocated rc),ac,first.
    exact (conj eq_refl (conj (conj Stack Homes)
      (conj Selected (conj Position Lines)))).
Qed.

(** ## The scalar instruction

    We recover the machine before the address setup for
    every visit to the operand, even when the operand faults.
    Showing that the caller's pointer still has this home
    at each such visit is a separate obligation. *)

Definition cursor_represents em p u m pp base fa extra :=
  cursor_words em p u (ptr_addr pp) (addr base) /\
  cursor_object u m pp base /\ cursor_accepts m pp fa extra = true.

Definition cursor_visit rt hs entry code s first em ac p fa extra x off need z n t :=
  let steps := reuse_offset em (Tmp p) ac in
  let pc := first + steps in
  let addr := mkAddress (payload_register ac) 0 in
  let a := effective_address addr t in
  steps <= n /\
  exists u word l,
    arrives rt hs entry code s (n-steps) first u /\
    reuse_word rt em (Tmp p) u = Some word /\
    nth_error code pc = Some l /\ a = raw_address word off /\
    forall m pp base, cursor_represents em p u m pp base fa extra ->
      word = ptr_addr pp /\
      cursor_grant m pp base a x need /\
      full_transfer rt (hs n pc) l (cursor_pair u (Values.addr base) a) t z addr need
        (snd (access_size_align x)).

(** The type and offset here come from the IR instruction.
    The line, register and actual width of the transfer come
    from the emitted code. The comparison uses the unmodified
    procedure semantics, including an unmapped operand. *)
Theorem cursor_scalar sy md f pl code ordinal b k raw rest q x off need fa extra
    p em ac first z :
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  cursor_witness md f b k = Some (fa,extra) ->
  cursor_site sy f pl code ordinal b k raw q fa ->
  f_p fa = Tmp p ->
  cursor_emitter sy f pl = Some em ->
  option_map fst (located_lines sy f pl ordinal k) = Some first ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  scalar_payload ac = Some z ->
  reuse_emission f pl em /\
  fst (access_size_align x) = Z.of_nat (size_bytes z) /\
  forall rt hs entry s n t,
    arrives rt hs entry code s n (first + reuse_offset em (Tmp p) ac) t ->
    cursor_visit rt hs entry code s first em ac p fa extra x off need z n t.
Proof.
  intros Here Raw Witness (em' & ac' & first' & Emitter & Use & Selection & Position & Lines)
    Pointer Context Location Selected Width.
  rewrite Pointer, Selected in Selection. injection Selection as <-.
  rewrite Context in Emitter. injection Emitter as <-.
  rewrite Position in Location. injection Location as Id. subst first'.
  destruct (reused_access_fields _ _ _ _ _ _ _ Selected Raw) as (Place & Delta & _).
  split; [exact Use|]. split.
  - exact (scalar_width _ _ _ _ (scalar_selected _ _ _ _ _ _ _ _ _ Selected Raw Width) Width).
  - intros rt hs entry s n t Seen.
    pose proof (scalar_attempted_reuse _ _ _ _ _ _ _ _ _ _ _ _ _ _ Place Width Lines Seen)
      as Attempt.
    pose proof (proj1 Attempt) as Count.
    pose proof Raw as Original. rewrite <- Delta in Raw.
    destruct (scalar_from_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Place Selected Raw Width Lines Attempt)
      as (u & word & l & Before & Word & Line & Address & Transfer).
    rewrite Delta in Address, Transfer.
    split; [exact Count|]. exists u,word,l.
    split; [exact Before|]. split; [exact Word|].
    split; [exact Line|]. split; [exact Address|].
    intros m pp base (Home & Object & Accepted).
    rewrite (proj1 (Home rt)) in Word.
    injection Word as <-. split; [reflexivity|].
    destruct (cursor_operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Here Original Witness Object Accepted) as (_ & Grant & Tests).
    rewrite Address. split; [exact Grant|].
    exact (Transfer (cursor_lower u (Values.addr base)) Tests).
Qed.

(** A proof that follows control flow forward can supply
    the earlier machine directly. The instruction count
    identifies this occurrence even when the code loops. *)
Corollary cursor_visit_transfer rt hs entry code s first em ac p fa extra x off need z n t
    u m pp base :
  let steps := reuse_offset em (Tmp p) ac in
  let pc := first + steps in
  let addr := mkAddress (payload_register ac) 0 in
  let a := effective_address addr t in
  cursor_visit rt hs entry code s first em ac p fa extra x off need z n t ->
  arrives rt hs entry code s (n-steps) first u ->
  cursor_represents em p u m pp base fa extra ->
  a = raw_address (ptr_addr pp) off /\
  cursor_grant m pp base a x need /\
  exists l, nth_error code pc = Some l /\
    full_transfer rt (hs n pc) l (cursor_pair u (Values.addr base) a) t z addr need
      (snd (access_size_align x)).
Proof.
  intros steps pc addr a (_ & v & word & l & Seen & _ & Line & Address & More) At Input.
  pose proof (arrival_state _ _ _ _ _ _ _ _ _ _ Seen At) as Same. subst v.
  destruct (More m pp base Input) as (-> & Grant & Transfer).
  split; [exact Address|]. split; [exact Grant|]. exists l. now split.
Qed.

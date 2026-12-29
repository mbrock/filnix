(** A [[flight]] adds an offset to a pointer without changing its
    [[capability]]. The allocator can share the [[lower]] word or
    copy it through RCX. Only the address calculation advances the IR. *)

From Stdlib Require Import List String ZArith Relations Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout EmitInst Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines Amd64FlightAdd Amd64IR
  Amd64ProcedureLoop Amd64File Located LocatedAllocation Gimso SelectHeap SelectRep SelectFile SelectFragment
  SelectCopy SelectMoves.
From Backend Require RegsProof LocatedLive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma pointer_step ge lo f st mid last locals cs b rest j m fuel p d delta x cap :
  let pm := lo_place lo f in
  lookup p (view pm st) = Some (WPtr (mkPtr x cap)) ->
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  changes st mid (pm_lower pm d) -> changes mid last (pm_home pm d) ->
  read_temp pm last d P = Some (WPtr (mkPtr (raw_address x delta) cap)) ->
  lstep ge lo (at_inst f st locals cs b (flight_add p d delta :: rest) j m fuel)
              (at_inst f last locals cs b rest j m fuel).
Proof.
  intros pm Input Member Unique Lower Address Value.
  set (ptr := WPtr (mkPtr (raw_address x delta) cap)).
  set (cfg := mkConfig (Semantics.mkFrame f (view pm st) locals None (Exec b rest j)) (callers_of lo cs) m fuel).
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
    (c':=at_code cfg b rest j (put d ptr (view pm st)) m); try apply loses_same; try reflexivity.
  - apply step_next. exact (flight_add_step ge cfg b rest j _ m p d delta x cap Input).
  - change (writes pm [d] (view pm st) (put d ptr (view pm st)) st last).
    split.
    + intros n k InT Write. rewrite lookup_put_name in *.
      destruct (name_eqb n d) eqn:Eq.
      * apply name_eqb_true in Eq. subst n. now rewrite (Unique k InT).
      * apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
    + intros h Free. specialize (Free d P Member (or_introl (or_introl eq_refl))).
      unfold occupies in Free. rewrite Address, Lower by tauto. reflexivity.
Qed.

Lemma flags_body pm rc s st u h eff : body pm rc s st u ->
  body pm rc s st (set_flags h eff u).
Proof.
  intros [Homes Frame]. constructor; try assumption.
Qed.

(** The signed immediate and the source literal denote the same
    offset modulo the address width. LEA leaves flags alone and ADD
    changes them, but neither instruction accesses memory. *)
Definition offset_line src dst iv :=
  if String.eqb (hreg64 src) (hreg64 dst) then ins "add" "q" [imm iv;reg (hreg64 dst)]
  else ins "lea" "q" [Layout.mem iv (hreg64 src);reg (hreg64 dst)].

Lemma offset_step {functions : FileCall.table} {rt code} (a : addresses rt code) c ge lo l pc u src dst delta iv x
    (post : option target -> lconfig -> machine -> Prop) next :
  integer_immediate false delta = Some iv -> get_reg S64 (home_register src) u = x ->
  lreachable ge lo l next ->
  let v := set_reg S64 (home_register dst) (raw_address x delta) u in
  post None next v -> (forall h eff, post None next (set_flags h eff v)) ->
  fragment (FileCall.result functions) a c ge lo post [offset_line src dst iv] pc l u.
Proof.
  intros Select Value Reach v Plain Flags.
  assert (Fits : fits_signed S32 iv = true).
  { unfold integer_immediate in Select. destruct ((_ <=? _) && (_ <=? _)) eqn:B; [|discriminate].
    apply fits_signed_iff. change (- two31 <= iv < two31). injection Select as <-.
    rewrite andb_true_iff, !Z.leb_le in B. lia. }
  assert (Sum : wrap S64 (x + iv) = raw_address x delta) by exact (RegsProof.imm32_add_mod_sound false x _ _ Select).
  unfold offset_line. destruct (String.eqb (hreg64 src) (hreg64 dst)) eqn:Same.
  - assert (Alias : src = dst) by (destruct src,dst; discriminate || reflexivity). subst src.
    assert (Decode : audit_decode (ins "add" "q" [imm iv;reg (hreg64 dst)]) =
      Some (Ordinary (IBinary BAdd S64 (SImm iv) (home_register dst)))).
    { destruct dst; lazy -[fits_signed]; now rewrite Fits. }
    split.
    + exists (Basic (Ordinary (IBinary BAdd S64 (SImm iv) (home_register dst)))).
      split; [unfold file_decode; cbn [ins local_call extra_decode helper_form]; now rewrite Decode|].
      intros p n r T. rewrite file_attempted_basic in T. discriminate.
    + intro h. unfold file_step. cbn [ins local_call extra_decode helper_form is_ret].
      rewrite (audit_decode_sound rt h _ _ _ Decode). cbn [audit_step Amd64Step.step source_value
        binary_writes binary_value advance_file next_pc resume_pc option_map].
      rewrite Value, wrap_add_r, Sum. exists next. split; [exact Reach|]. left. split; [reflexivity|apply Flags].
  - set (addr := mkAddress (home_register src) iv).
    assert (Decode : audit_decode (ins "lea" "q" [Layout.mem iv (hreg64 src);reg (hreg64 dst)]) =
      Some (Lea addr (home_register dst))).
    { unfold addr. destruct src,dst; lazy -[fits_signed]; now rewrite Fits. }
    split.
    + exists (Basic (Lea addr (home_register dst))).
      split; [unfold file_decode; cbn [ins local_call extra_decode helper_form]; now rewrite Decode|].
      intros p n r T. rewrite file_attempted_basic in T. discriminate.
    + intro h. unfold file_step. cbn [ins local_call extra_decode helper_form is_ret].
      rewrite (audit_decode_sound rt h _ _ _ Decode). cbn [audit_step advance_file next_pc resume_pc option_map].
      unfold effective_address,addr. cbn [address_base address_displacement]. rewrite Value, Sum.
      exists next. split; [exact Reach|]. left. split; [reflexivity|exact Plain].
Qed.

(** The two moves copy a root between stack slots. The address
    register survives both moves, so the final instruction still sees
    the original address even when it overwrites that register. *)
Lemma copy_root {functions : FileCall.table} {rt code} (a : addresses rt code) c s (Bounds : within c s) ge lo post pc l pm rc st u from dest cap src line :
  body pm rc s st u ->
  encodes (CCap cap) (contents s u from) -> slot_ok rc s u from -> slot_ok rc s u dest ->
  (forall mid v, changes st mid (HSlot dest) -> mid (HSlot dest) = CCap cap ->
    body pm rc s mid v ->
    get_reg S64 (home_register src) v = get_reg S64 (home_register src) u ->
    mapped v = mapped u -> local_bytes s u v ->
    contents s v dest = contents s u from ->
    (forall e, e <> dest -> e mod 8 = 0 -> contents s v e = contents s u e) ->
    fragment (FileCall.result functions) a c ge lo post [line] (S (S pc)) l v) ->
  fragment (FileCall.result functions) a c ge lo post [ins "mov" "q" [Layout.mem (-from) "rbp";reg "rcx"];
    ins "mov" "q" [reg "rcx";Layout.mem (-dest) "rbp"];line] pc l u.
Proof.
  intros Body Root From Dest Continue.
  pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
  pose proof (reload a c lo l s Bounds rc u from false "rcx" "ecx" RCX From BP eq_refl eq_refl) as Load.
  assert (Wide : wrap S64 (contents s u from) = contents s u from) by (apply wrap_small, read_at_range).
  cbn [width class_suffix] in Load. rewrite Wide in Load.
  set (t := set_reg S64 RCX (contents s u from) u) in *.
  assert (Slot : slot_ok rc s t dest) by (destruct Dest; constructor; assumption).
  pose proof (save_slot a c lo l s Bounds rc t dest "rcx" RCX eq_refl Slot BP) as Store.
  assert (Value : get_reg S64 RCX t = contents s u from) by (unfold t; rewrite get_set_reg_same by easy; exact Wide).
  rewrite Value in Store.
  destruct Load as (? & ? & ? & E & Safe & Run). injection E as <- <- <-.
  destruct Store as (? & ? & ? & E & Safe' & Run'). injection E as <- <- <-.
  split; [exact Safe|]. intro h. rewrite Run. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  split; [exact Safe'|]. intro h'. rewrite Run'. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  destruct (replace_cell st (HSlot dest) (CCap cap)) as (mid & Other & Cell).
  apply (Continue mid); auto.
  - apply spill with (st:=st); [apply scratch_body; auto|exact Other| |exact (slot_range _ _ _ _ Dest)|
      exact (slot_align _ _ _ _ Dest)|exact (slot_clear _ _ _ _ Dest)].
    rewrite Cell, Wide. exact Root.
  - change (get_reg S64 (home_register src) t = get_reg S64 (home_register src) u).
    unfold t. apply get_set_reg_other. destruct src; discriminate.
  - exact (private_slot _ _ _ _ (contents s u from) Dest (body_frame _ _ _ _ _ Body)).
  - unfold contents. cbn [set_bytes bytes]. now rewrite read_write_at_same.
  - intros e Ne Al. exact (spill_other s t dest _ e Ne Al (slot_align _ _ _ _ Dest)).
Qed.

(** The source and destination addresses occupy registers. The lower
    words occupy slots, which need access permissions only when the
    emitter actually copies the root. *)
Theorem immediate_flight {functions : FileCall.table} md c s {rt code} (a : addresses rt code) ge pl rc idx f st locals cs b rest j m fuel
    p d delta iv src dst from dest x cap u :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let pm := lo_place lo f in
  let cx := rc_cx rc in
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  In (p,P) (pm_temps pm) -> (forall k, In (p,k) (pm_temps pm) -> k = P) ->
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  nm_find p (rc_reg rc) = Some src -> pm_home pm p = HReg src ->
  nm_find d (rc_reg rc) = Some dst -> output_home pm rc s u d ->
  slot cx (KLower (KTmp p)) = Some from -> pm_lower pm p = HSlot from ->
  slot cx (KLower (KTmp d)) = Some dest -> pm_lower pm d = HSlot dest ->
  (shared_lower cx (LowerOf (Tmp p)) d = false -> slot_ok rc s u from /\ slot_ok rc s u dest) ->
  read_temp pm st p P = Some (WPtr (mkPtr x cap)) ->
  integer_immediate false delta = Some iv -> (iv =? 0) = false ->
  let i := flight_add p d delta in
  private_impl functions md c s a ge lo (reinst_lines rc b (EPlain idx (PInst (FPlain i))))
    (at_inst f st locals cs b (i::rest) j m fuel) u
    (fun target l => target = None /\ exists last, l = at_inst f last locals cs b rest j m fuel).
Proof.
  intros sy lo pm cx Plan Context PIn PK DIn DK Src Home Dst Out From Lower Dest Result Slots Read Imm NZ i.
  unfold output_home in Out. rewrite Dst in Out. destruct Out as [Address Saved].
  assert (Input : lookup p (view pm st) = Some (WPtr (mkPtr x cap))).
  { apply LocatedLive.view_read; [exact (in_map fst _ _ PIn)|]. intros k InT. now rewrite (PK k InT). }
  pose proof Read as Source. unfold read_temp in Read. rewrite Home, Lower in Read.
  destruct (st (HReg src)) as [[y| |]| |] eqn:Bits; try discriminate.
  destruct (st (HSlot from)) eqn:Root; try discriminate. injection Read as -> ->.
  set (before := at_inst f st locals cs b (i::rest) j m fuel).
  assert (Lines : reinst_lines rc b (EPlain idx (PInst (FPlain i))) =
    (if shared_lower cx (LowerOf (Tmp p)) d then [] else
      [ins "mov" "q" [Layout.mem (-from) "rbp";reg "rcx"];
       ins "mov" "q" [reg "rcx";Layout.mem (-dest) "rbp"]]) ++ [offset_line src dst iv]).
  { unfold i, flight_add, reinst_lines, rpinst_lines, rflight_lines. rewrite Dst. fold cx.
    cbn [rflight_addr_into flight_add_args flight_arg_val radd_into rlower_load lower_load].
    unfold slot_load, slot_store, with_slot. fold cx. rewrite From, Dest, Src, Imm, NZ. unfold offset_line.
    destruct (String.eqb (hreg64 src) (hreg64 dst)); reflexivity. }
  rewrite Lines. intros Bounds (pl' & rc' & Plan' & Context' & Body) post.
  change (Abi.lower_function sy f = Some pl') in Plan'. rewrite Plan in Plan'. injection Plan' as <-.
  change (allocated_context sy f pl = Some rc') in Context'. rewrite Context in Context'. injection Context' as <-.
  change (body pm rc s st u) in Body.
  pose proof (body_homes _ _ _ _ _ Body p P _ PIn (or_introl (eq_sym Home))) as Addr.
  destruct Addr as [_ Addr]. rewrite Bits in Addr.
  assert (Finish : forall pc mid v, changes st mid (HSlot dest) -> mid (HSlot dest) = CCap cap ->
    body pm rc s mid v -> get_reg S64 (home_register src) v = get_reg S64 (home_register src) u ->
    mapped v = mapped u -> local_bytes s u v ->
    contents s v dest = contents s u from ->
    (forall e, e <> dest -> e mod 8 = 0 -> contents s v e = contents s u e) ->
    fragment (FileCall.result functions) a c ge lo post [offset_line src dst iv] pc before v).
  { intros pc mid v Other Cell New Same Map Private Copy Kept.
    destruct (replace_cell mid (HReg dst) (CWord (WInt (raw_address x delta)))) as (last & Keep & Word).
    set (after := at_inst f last locals cs b rest j m fuel).
    assert (Steps : local_path ge lo [d] before after).
    { apply rt_step. split; [|split; [reflexivity|split; [reflexivity|auto]]]. eapply pointer_step with (mid:=mid); [exact Input|exact DIn|exact DK| | |].
      - now rewrite <- Result in Other.
      - now rewrite <- Address in Keep.
      - change (read_temp pm last d P = Some (WPtr (mkPtr (raw_address x delta) cap))).
        unfold read_temp. rewrite Address, Result, Word, Keep, Cell by discriminate. reflexivity. }
    assert (Written : body pm rc s last (set_reg S64 (home_register dst) (raw_address x delta) v)).
    { eapply register_write; [exact New|exact Keep|rewrite Word; apply wrap_wrap|exact Saved]. }
    assert (Origin : inherits st last).
    { intros h c' At Nonnull. destruct (integer_inherits _ _ _ L _ Keep Word h c' At Nonnull) as [q Q].
      destruct (home_dec q (HSlot dest)) as [->|Ne]; [exists (HSlot from); congruence|exists q; now rewrite <- Other]. }
    assert (Flow : slot_flow lo s before u last v [d]).
    { eapply copied_slots with (src:=p) (off:=from) (dest:=dest) (cap:=cap);
        [exact PIn|now left|exact Source|exact Lower|exact Root|exact DIn|exact Result|now rewrite Keep by discriminate| |exact Copy|].
      - change (forall k, last (pm_home pm d) <> CCap k). rewrite Address,Word. discriminate.
      - intros; now apply Kept. }
    assert (Free : untouched_words pm s u v).
    { intros e Al Away. apply Kept; [|exact Al]. intros ->. apply (Away d P DIn). right. now split. }
    eapply offset_step; [exact Imm|rewrite Same; exact Addr|exact (local_run _ _ _ _ _ Steps)| |].
    all: intros; split; [split; [split; [reflexivity|now exists last]|exists pl,rc; auto using flags_body]|
      split; [exact (conj eq_refl (conj eq_refl (conj Origin (conj Map (conj eq_refl Private)))))|exists [d]; split; [exact Steps|split; [exact (conj eq_refl (conj eq_refl Free))|exact Flow]]]]. }
  destruct (shared_lower cx (LowerOf (Tmp p)) d) eqn:Share; intros pc Here.
  - unfold shared_lower in Share. rewrite From, Dest in Share. apply andb_true_iff in Share.
    destruct Share as [_ Eq]. apply Z.eqb_eq in Eq. subst dest. apply (Finish pc st); auto.
    + now intros h _.
    + intros q Outside; reflexivity.
  - destruct (Slots eq_refl) as [Access Write].
    pose proof (body_homes _ _ _ _ _ Body p P _ PIn (or_intror (conj eq_refl (eq_sym Lower)))) as Cap.
    destruct Cap as (_ & _ & _ & Cap). rewrite Root in Cap.
    eapply copy_root; [exact Bounds|exact Body|exact Cap|exact Access|exact Write|apply Finish].
Qed.

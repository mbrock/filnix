(** The adapter passes a word through the thread's buffer. The caller
    places it in a register or a spill slot. The located store records
    only the low half of a narrow integer, even when the processor
    copied all eight bytes to a slot. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64Flow Amd64Procedure Amd64File Amd64StaticUsesLines Located LocatedAllocation LocatedLive
  Gimso SelectRep SelectFragment SelectMoves SelectReturn SelectStack SelectCall SelectFlight
  SelectInline SelectAdapterFrame SelectAdapterRead SelectAdapterStep.
From Backend Require SelectLet.
Import ListNotations.
Local Open Scope Z_scope.

Lemma checked_body c pm rc s st v h h' : body pm rc s st v -> body pm rc s st (checked c v h h').
Proof.
  intros [Homes (BP & SP & TP & Rest & Words)]. constructor.
  - intros n k loc Member Here. specialize (Homes _ _ _ Member Here).
    destruct loc as [r| |]; try exact Homes. destruct r; exact Homes.
  - split; [exact BP|]. split; [exact SP|]. split; [exact TP|]. split; [|exact Words].
    intros r CS Miss. destruct r; now apply Rest.
Qed.

Definition data_home pm rc parent v d :=
  (exists r, nm_find d (rc_reg rc) = Some r /\ pm_home pm d = HReg r) \/
  exists e, nm_find d (rc_reg rc) = None /\ slot (rc_cx rc) (KTmp d) = Some e /\
    pm_home pm d = HSlot e /\ slot_ok rc parent v e.

Lemma write_data c sy f pl pm rc parent st v d x :
  allocated_context sy f pl = Some rc -> body pm rc parent st v -> data_home pm rc parent v d ->
  read_at S64 (bytes v) (tls (call_machine c) + offset false 0) = x ->
  let half := temp_is_w rc d in let k := if half then W else L in
  let u := save_data c rc parent d v in
  exists mid, changes st mid (pm_home pm d) /\ mid (pm_home pm d) = integer_cell k (wrap (width half) x) /\
    body pm rc parent mid u /\ local_bytes parent v u /\ mapped u = mapped v /\
    forall e, pm_home pm d <> HSlot e -> e mod 8 = 0 -> contents parent u e = contents parent v e.
Proof.
  intros Ctx Body Home Read half k u. set (z := fetch c v false).
  assert (Load : body pm rc parent st z) by (apply scratch_body; auto).
  assert (Word : forall size, get_reg size RAX z = wrap size x).
  { intro size. unfold z,fetch. rewrite Read. apply get_set_reg_same. destruct size; cbn; lia. }
  destruct (replace_cell st (pm_home pm d) (integer_cell k (wrap (width half) x))) as (mid & Other & Value).
  exists mid. split; [exact Other|]. split; [exact Value|]. unfold u,save_data. fold z half.
  destruct Home as [(r & Dest & Home)|(e & Dest & Slot & Home & Good)]; rewrite Dest; rewrite Home in Other,Value.
  - split.
    + refine (register_write _ _ _ _ _ _ _ _ Load Other _ (SelectLet.saved_destination _ _ _ _ _ _ Ctx Dest)).
      rewrite Value,Word. unfold k. destruct half; cbn [integer_cell encodes width];
        [rewrite wrap_narrower by (cbn; lia)|]; apply wrap_wrap.
    + split; [intros p H; reflexivity|]. split; [reflexivity|intros; reflexivity].
  - rewrite Slot. split.
    + refine (spill _ _ _ _ _ _ _ _ Load Other _ (slot_range _ _ _ _ Good) (slot_align _ _ _ _ Good) (slot_clear _ _ _ _ Good)).
      rewrite Value,Word,wrap_wrap. unfold k. destruct half; cbn [integer_cell encodes width];
        [apply wrap_narrower; cbn; lia|reflexivity].
    + split; [exact (private_slot _ _ _ _ _ Good (body_frame _ _ _ _ _ Body))|].
      split; [reflexivity|]. intros off Ne Align. refine (spill_other parent z e _ off _ Align (slot_align _ _ _ _ Good)). congruence.
Qed.

(** Writing the lower completes a pointer result. Any other pointer
    that reads the same slot must now have the same capability. *)
Lemma write_lower c pm rc parent mid u off cap lw :
  body pm rc parent mid u -> slot_ok rc parent u off ->
  read_at S64 (bytes u) (tls (call_machine c) + offset true 0) = lw ->
  let t := save_lower c parent off u in
  exists out, changes mid out (HSlot off) /\ out (HSlot off) = CCap cap /\
    body pm rc parent out t /\ local_bytes parent u t /\
    forall e, e mod 8 = 0 -> contents parent t e = if Z.eq_dec e off then wrap S64 lw else contents parent u e.
Proof.
  intros Body Good Read t. set (z := fetch c u true).
  assert (Load : body pm rc parent mid z) by (apply scratch_body; auto).
  destruct (replace_cell mid (HSlot off) (CCap cap)) as (out & Other & Cell).
  exists out. split; [exact Other|]. split; [exact Cell|]. unfold t,save_lower. fold z. split.
  - refine (spill _ _ _ _ _ _ _ _ Load Other _ (slot_range _ _ _ _ Good) (slot_align _ _ _ _ Good) (slot_clear _ _ _ _ Good)).
    now rewrite Cell.
  - split; [exact (private_slot _ _ _ _ _ Good (body_frame _ _ _ _ _ Body))|].
    intros e Align. destruct (Z.eq_dec e off) as [->|Ne].
    + unfold contents. rewrite bytes_set_bytes,read_write_at_same. unfold z,fetch. rewrite get_set_reg_same by easy.
      now rewrite Read,wrap_wrap.
    + refine (spill_other parent z off _ e _ Align (slot_align _ _ _ _ Good)). congruence.
Qed.

Section Install.
Context (c : function_call) (sy : Abi.symbols) (ge : genv) (f : func) (st : store) (b : name) (j : jump)
  (lf : lframe) (cs : list (lframe * pending)) (m : Memory.mem) (fuel x : Z) (cap : Values.cap)
  (parent v : machine) (rc : rctx) (pl : plan).
Let lo := allocated_layout sy.
Let pm := lo_place lo (lf_fn lf).
Let start r := mkLConfig (mkLFrame f st [] None (Exec b [] j))
  ((lf,converted_pending r (fn_ret f))::cs) m fuel.
Let fresh := refresh (lf_store lf) v.
Hypothesis Value : body_value ge (view (lo_place lo f) st) f j x cap.
Hypothesis Ctx : allocated_context sy (lf_fn lf) pl = Some rc.
Hypothesis Body : body pm rc parent fresh v.
Hypothesis Read : read_at S64 (bytes v) (tls (call_machine c) + offset false 0) = x.
Hypothesis Only : forall n k, In (n,k) (pm_temps pm) -> forall t, In (n,t) (pm_temps pm) -> t = k.

Lemma bind_integer d : let k := if temp_is_w rc d then W else L in
  data_home pm rc parent v d -> In (d,k) (pm_temps pm) ->
  let t := save_data c rc parent d v in
  exists out, lstep ge lo (start (CResult d k)) (mkLConfig (with_store lf out) cs m fuel) /\
    body pm rc parent out t /\ local_bytes parent v t /\ mapped t = mapped v /\
    forall e q, out (HSlot e) = CCap q -> e mod 8 = 0 -> contents parent t e = contents parent v e.
Proof.
  intros k Home Member t. destruct (write_data c _ _ _ _ _ _ _ _ _ _ Ctx Body Home Read)
    as (out & Other & Cell & State & Local & Map & Slots).
  exists out. split.
  - refine (bind_converted ge sy f st b j lf cs m fuel x cap d k v out Value _ Member (Only _ _ Member) _ _).
    + unfold k. destruct (temp_is_w rc d); cbn; auto.
    + fold lo pm. unfold k. destruct (temp_is_w rc d); unfold read_temp; now rewrite Cell.
    + intros h Free. apply Other. intro E. apply Free. now left.
  - split; [exact State|]. split; [exact Local|]. split; [exact Map|]. intros e q Eq. apply Slots.
    intro E. rewrite E,Eq in Cell. destruct (temp_is_w rc d); discriminate.
Qed.

Lemma bind_pair d off lw : data_home pm rc parent v d -> In (d,P) (pm_temps pm) ->
  temp_is_w rc d = false -> pm_lower pm d = HSlot off -> pm_home pm d <> HSlot off ->
  slot_ok rc parent v off -> wrap S64 x = x ->
  let mid := save_data c rc parent d v in
  read_at S64 (bytes mid) (tls (call_machine c) + offset true 0) = lw ->
  let t := save_lower c parent off mid in
  exists out, lstep ge lo (start (CResult d P)) (mkLConfig (with_store lf out) cs m fuel) /\
    read_temp pm out d P = Some (WPtr (mkPtr x cap)) /\
    body pm rc parent out t /\ local_bytes parent v t /\ mapped t = mapped v /\
    forall e q, out (HSlot e) = CCap q -> e mod 8 = 0 -> contents parent mid e = contents parent v e.
Proof.
  intros Home Member Wide Low Ne Good Range mid Shadow t.
  destruct (write_data c _ _ _ _ _ _ _ _ _ _ Ctx Body Home Read) as (tmp & Other & Word & State & Local & Map & Slots).
  fold mid in State,Local,Map,Slots. rewrite Wide in Word. cbn [width integer_cell] in Word. rewrite Range in Word.
  assert (Good' : slot_ok rc parent mid off).
  { destruct Good. constructor; try assumption. unfold accessible. now rewrite Map. }
  destruct (write_lower c _ _ _ _ _ _ cap _ State Good' Shadow) as (out & Lower & Cell & Final & Last & _).
  assert (Result : read_temp pm out d P = Some (WPtr (mkPtr x cap))).
  { unfold read_temp. now rewrite Low,Lower,Word,Cell by assumption. }
  exists out. split.
  - refine (bind_converted ge sy f st b j lf cs m fuel x cap d P v out Value ltac:(cbn; auto) Member (Only _ _ Member) Result _).
    intros h Free. unfold occupies in Free. fold lo pm in Free. rewrite Low in Free. rewrite Lower,Other by tauto. reflexivity.
  - split; [exact Result|]. split; [exact Final|]. split.
    + intros p Away. rewrite Last; [now apply Local|].
      rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ State)). rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)) in Away. exact Away.
    + split; [exact Map|]. intros e q Eq. apply Slots. intro E. rewrite <- E,Lower,Word in Eq by exact Ne. discriminate.
Qed.
End Install.

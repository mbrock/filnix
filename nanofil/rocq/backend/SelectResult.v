(** The caller must check whether the function raised an exception
    before it saves the result. For a pointer, it saves the address
    from RDX and the [[lower]] from RCX. The collector cannot run
    between these two writes. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64File Amd64AllocatedHome Amd64StaticUsesLines Located
  Gimso LocatedAllocation SelectRep SelectFragment SelectMoves SelectReturn SelectCall SelectStack SelectFlight.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition pointer_channel d := ChSlots [KTmp d;KLower (KTmp d)].

Inductive destination := Plain (d : option name) | Pair (d : name).
Definition result_slots dest := match dest with Plain d => channel d | Pair d => pointer_channel d end.
Definition result_binding rc dest := match dest with Plain d => destination_result rc d | Pair d => CResult d P end.
Definition result_type rc dest := match dest with Plain d => destination_type rc d | Pair _ => RClass P end.

(** The signature uses one digit for both integer widths. A W caller
    reads only the low half of RDX. A W callee writes EDX, which
    clears the high half even if its source home contains stale bits. *)
Definition compatible_result src dst := src = dst \/ (src = RClass L /\ dst = RClass W) \/
  (src = RClass W /\ dst = RClass L).

Definition result_regs rc dest := match dest with
  | Plain None => True
  | Plain (Some n) => exists r, nm_find n (rc_reg rc) = Some r
  | Pair n => exists r off, nm_find n (rc_reg rc) = Some r /\ slot (rc_cx rc) (KLower (KTmp n)) = Some off end.

Definition no_call line := match helper_form line with
  | Ins "call" _ _ => false
  | _ => true end.

(** A successful call falls through the conditional jump. If the callee set
    the exception flag instead, the caller would unlink its frame
    and return without installing a pointer. *)
Lemma result_no_calls rc d protocol :
  forallb no_call (rfast_result rc Registers (pointer_channel d)) = true /\
  forallb no_call (rexc_exit_lines rc protocol) = true.
Proof.
  split.
  - unfold rfast_result,pointer_channel. cbn [rreg_slot_stores_acc rstore_key].
    unfold slot_store,with_slot. destruct (nm_find _ _), (slot (rc_cx rc) (KTmp d)), (slot (rc_cx rc) (KLower (KTmp d))); reflexivity.
  - assert (Leave : forallb no_call (rleave_ret rc) = true).
    { unfold rleave_ret,callee_save_restores. induction (rc_saves rc); [reflexivity|exact IHl]. }
    unfold rexc_exit_lines,rframe_pop,frame_pop,slot_load,with_slot.
    destruct protocol, (rc_framed rc), (slot (rc_cx rc) KThread), (slot (rc_cx rc) KRetbuf); exact Leave.
Qed.

Definition install s r off h v :=
  let t := set_reg S64 (home_register r) (get_reg S64 RDX v) (tested h v) in
  set_bytes (write_at S64 (bytes t) (at_slot s off) (get_reg S64 RCX v)) t.

Definition pending_pointer (post : machine -> Z -> machine -> Prop) c rc d v :=
  get_reg S64 RAX v = 0 /\ exists s r off, within c s /\
    nm_find d (rc_reg rc) = Some r /\ temp_is_w rc d = false /\
    slot (rc_cx rc) (KLower (KTmp d)) = Some off /\ slot_ok rc s v off /\
    frame rc s v /\ forall h, post s off (install s r off h v).

Lemma resume_pointer {result : FileCall.exit_contract} post {rt code} (a : addresses rt code) c ge lo pc v rc d l :
  pending_pointer post c rc d v ->
  fragment result a c ge lo (fun dst next u => dst = None /\ next = l /\
    (exists s off, post s off u /\ frame rc s v /\ slot_ok rc s v off /\
      bytes u = write_at S64 (bytes v) (at_slot s off) (get_reg S64 RCX v)) /\ mapped u = mapped v)
    (rfast_result rc Registers (pointer_channel d)) pc l v.
Proof.
  intros (Clear & s & r & off & Bounds & Dest & Wide & Low & Slot & Frame & Done).
  pose proof (proj1 Frame) as BP.
  unfold rfast_result,pointer_channel. cbn [rreg_slot_stores_acc rstore_key].
  unfold slot_store,with_slot. rewrite Dest,Wide,Low. apply result_test; [now apply clear_bit|]. intro h.
  set (t := set_reg S64 (home_register r) (get_reg S64 RDX v) (tested h v)).
  assert (Move : moves a c lo l (tested h v) [ins "mov" "q" [reg "rdx";reg (hreg64 r)]] t).
  { eapply decoded_move with (i:=IMov S64 (SReg RDX) (home_register r));
      [auto|destruct r; reflexivity|intros; discriminate|reflexivity]. }
  destruct Move as (op & suf & ops & Eq & Safe & Step). injection Eq as <- <- <-.
  split; [exact Safe|]. intro h'. rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  eapply complete_move with (l':=l) (v:=install s r off h v); [|apply rt_refl|].
  - assert (Slot' : slot_ok rc s t off) by (destruct Slot; constructor; assumption).
    pose proof (save_slot a c lo l s Bounds rc t off "rcx" RCX eq_refl Slot' ltac:(destruct r; exact BP)) as Save.
    destruct r; exact Save.
  - split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
    exists s,off. split; [apply Done|]. split; [exact Frame|]. now split.
Qed.

(** When the caller has no free register, it saves the result on the
    stack. It first copies the integer or pointer address from RDX.
    Only a pointer needs a second slot. *)
Definition install_slot s e h v :=
  set_bytes (write_at S64 (bytes v) (at_slot s e) (get_reg S64 RDX v)) (tested h v).

Definition install_pair s e off h v :=
  let t := install_slot s e h v in
  set_bytes (write_at S64 (bytes t) (at_slot s off) (get_reg S64 RCX v)) t.

Lemma result_spill {rt code} (a : addresses rt code) c lo l s rc d v e h :
  within c s -> frame rc s v -> nm_find d (rc_reg rc) = None ->
  slot (rc_cx rc) (KTmp d) = Some e -> slot_ok rc s v e ->
  moves a c lo l (tested h v) (rstore_key rc "rdx" (KTmp d)) (install_slot s e h v).
Proof.
  intros Bounds Frame Dest Slot Ok. unfold rstore_key,slot_store,with_slot. rewrite Dest,Slot.
  assert (Good : slot_ok rc s (tested h v) e) by (destruct Ok; constructor; assumption).
  exact (save_slot a c lo l s Bounds rc (tested h v) e "rdx" RDX eq_refl Good (proj1 Frame)).
Qed.

Lemma resume_spilled {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc v rc d l s e
    (post : machine -> Prop) :
  get_reg S64 RAX v = 0 -> within c s -> frame rc s v -> nm_find d (rc_reg rc) = None ->
  slot (rc_cx rc) (KTmp d) = Some e -> slot_ok rc s v e -> (forall h, post (install_slot s e h v)) ->
  fragment result a c ge lo (fun dst next u => dst = None /\ next = l /\ post u)
    (rfast_result rc Registers (channel (Some d))) pc l v.
Proof.
  intros Clear Bounds Frame Dest Slot Ok Done. unfold rfast_result,channel. cbn [rreg_slot_stores_acc].
  apply result_test; [now apply clear_bit|]. intro h.
  pose proof (result_spill a c lo l s rc d v e h Bounds Frame Dest Slot Ok) as Move.
  destruct Move as (op & suf & args & Line & Safe & Step). rewrite Line.
  split; [exact Safe|]. intro h'. rewrite Step. exists l. split; [apply rt_refl|]. left. now repeat split.
Qed.

Lemma resume_spilled_pointer {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc v rc d l s e off
    (post : machine -> Prop) :
  get_reg S64 RAX v = 0 -> within c s -> frame rc s v -> nm_find d (rc_reg rc) = None ->
  slot (rc_cx rc) (KTmp d) = Some e -> slot_ok rc s v e ->
  slot (rc_cx rc) (KLower (KTmp d)) = Some off -> slot_ok rc s v off ->
  (forall h, post (install_pair s e off h v)) ->
  fragment result a c ge lo (fun dst next u => dst = None /\ next = l /\ post u)
    (rfast_result rc Registers (pointer_channel d)) pc l v.
Proof.
  intros Clear Bounds Frame Dest Slot Ok Low Root Done. unfold rfast_result,pointer_channel. cbn [rreg_slot_stores_acc].
  apply result_test; [now apply clear_bit|]. intro h.
  destruct (result_spill a c lo l s rc d v e h Bounds Frame Dest Slot Ok) as (op & suf & args & Line & Safe & Step).
  rewrite Line. cbn [app rstore_key]. unfold slot_store,with_slot. rewrite Low.
  split; [exact Safe|]. intro h'. rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  assert (Good : slot_ok rc s (install_slot s e h v) off) by (destruct Root; constructor; assumption).
  eapply complete_move with (l':=l) (v:=install_pair s e off h v); [|apply rt_refl|now repeat split].
  exact (save_slot a c lo l s Bounds rc _ off "rcx" RCX eq_refl Good (proj1 Frame)).
Qed.

(** The located return binds both halves at once. The machine still
    has the address and the lower in the two result registers. *)
Lemma bind_pointer md ge v parent pl rc f st b src lf cs m fuel d r off cap :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let pm := lo_place lo (lf_fn lf) in
  let l := mkLConfig (mkLFrame f st [] None (Exec b [] (JRet src)))
    ((lf,mkPending (CResult d P) None)::cs) m fuel in
  Abi.lower_function sy (lf_fn lf) = Some pl -> allocated_context sy (lf_fn lf) pl = Some rc ->
  body pm rc parent (refresh (lf_store lf) v) v -> fn_ret f = RClass P ->
  value_x ge (view (lo_place lo f) st) P src = Some (WPtr (mkPtr (get_reg S64 RDX v) cap)) ->
  pm_home pm d = HReg r -> pm_lower pm d = HSlot off -> slot_ok rc parent v off ->
  In (d,P) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = P) ->
  (In r callee_saved_hregs -> exists e, In (r,e) (rc_saves rc)) ->
  exists out, let next := mkLConfig (with_store lf out) cs m fuel in
    lstep ge lo l next /\ read_temp pm out d P = Some (WPtr (mkPtr (get_reg S64 RDX v) cap)) /\
    forall h, active md parent next (install parent r off h v).
Proof.
  intros sy lo pm l Plan Ctx Body Ret Value Home Low Slot Member Only Saved.
  set (addr := get_reg S64 RDX v).
  destruct (replace_cell (refresh (lf_store lf) v) (HReg r) (CWord (WInt addr))) as (mid & Addr & Word).
  destruct (replace_cell mid (HSlot off) (CCap cap)) as (out & Lower & Cell).
  assert (Read : read_temp pm out d P = Some (WPtr (mkPtr addr cap))).
  { unfold read_temp. rewrite Home,Low,Cell,Lower,Word by discriminate. reflexivity. }
  exists out. split.
  - refine (bind_result ge sy f st [] b src lf cs m m fuel d P P _ _ v out Ret Value eq_refl eq_refl Member Only Read _).
    intros h Free. unfold occupies in Free. fold lo pm in Free. rewrite Home,Low in Free. rewrite Lower,Addr by tauto. reflexivity.
  - split; [exact Read|]. intro h. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
    refine (spill pm rc parent mid _ out off (get_reg S64 RCX v)
      (register_write pm rc parent _ (tested h v) mid r addr (flags_body _ _ _ _ _ _ _ Body) Addr _ Saved)
      Lower _ (slot_range _ _ _ _ Slot) (slot_align _ _ _ _ Slot) (slot_clear _ _ _ _ Slot)).
    + rewrite Word. apply wrap_small,get_reg_range.
    + now rewrite Cell.
Qed.

(** The caller writes all of RDX even for a narrow integer. In that
    case the located cell records only the low 32 bits, exactly the
    part that the next integer instruction reads. *)
Lemma bind_spilled md ge v parent pl rc f st b src lf cs m fuel d e source locals prior :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let pm := lo_place lo (lf_fn lf) in
  let half := temp_is_w rc d in let k := if half then W else L in
  let l := mkLConfig (mkLFrame f st locals None (Exec b [] (JRet src)))
    ((lf,mkPending (CResult d k) None)::cs) prior fuel in
  invalidate_locals locals prior = Some m ->
  Abi.lower_function sy (lf_fn lf) = Some pl -> allocated_context sy (lf_fn lf) pl = Some rc ->
  body pm rc parent (refresh (lf_store lf) v) v -> fn_ret f = RClass source ->
  value_x ge (view (lo_place lo f) st) source src = Some (WInt (get_reg S64 RDX v)) ->
  pm_home pm d = HSlot e -> slot_ok rc parent v e ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  exists out, let next := mkLConfig (with_store lf out) cs m fuel in
    lstep ge lo l next /\ out (HSlot e) = integer_cell k (get_reg (width half) RDX v) /\
    forall h, active md parent next (install_slot parent e h v).
Proof.
  intros sy lo pm half k l Pop Plan Ctx Body Ret Value Home Slot Member Only.
  set (x := get_reg (width half) RDX v).
  destruct (replace_cell (refresh (lf_store lf) v) (HSlot e) (integer_cell k x)) as (out & Other & Cell).
  exists out. split.
  - refine (bind_result ge sy f st locals b src lf cs prior m fuel d source k _ (WInt x) v out Ret Value Pop _ Member Only _ _).
    + transitivity (Some (WInt (wrap (width half) (get_reg S64 RDX v)))); [unfold k; destruct half; reflexivity|].
      unfold x,get_reg. now rewrite wrap_narrower by (destruct half; cbn; lia).
    + change (read_temp pm out d k = Some (WInt x)). unfold k. destruct half; unfold read_temp; now rewrite Home,Cell.
    + intros h Free. apply Other. intro E. apply Free. left. exact (eq_trans E (eq_sym Home)).
  - split; [exact Cell|]. intro h. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
    refine (spill pm rc parent _ (tested h v) out e (get_reg S64 RDX v) (flags_body _ _ _ _ _ _ _ Body) Other _
      (slot_range _ _ _ _ Slot) (slot_align _ _ _ _ Slot) (slot_clear _ _ _ _ Slot)).
    rewrite Cell. unfold k,x,get_reg. rewrite wrap_wrap. destruct half; cbn [integer_cell encodes width];
      [apply wrap_narrower; cbn; lia|reflexivity].
Qed.

(** The address slot must differ from the root slot. Otherwise the
    second write would destroy the address that the caller needs. *)
Lemma bind_spilled_pointer md ge v parent pl rc f st b src lf cs m fuel d e off cap :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let pm := lo_place lo (lf_fn lf) in
  let l := mkLConfig (mkLFrame f st [] None (Exec b [] (JRet src)))
    ((lf,mkPending (CResult d P) None)::cs) m fuel in
  Abi.lower_function sy (lf_fn lf) = Some pl -> allocated_context sy (lf_fn lf) pl = Some rc ->
  body pm rc parent (refresh (lf_store lf) v) v -> fn_ret f = RClass P ->
  value_x ge (view (lo_place lo f) st) P src = Some (WPtr (mkPtr (get_reg S64 RDX v) cap)) ->
  pm_home pm d = HSlot e -> pm_lower pm d = HSlot off -> e <> off -> slot_ok rc parent v e -> slot_ok rc parent v off ->
  In (d,P) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = P) ->
  exists out, let next := mkLConfig (with_store lf out) cs m fuel in
    lstep ge lo l next /\ read_temp pm out d P = Some (WPtr (mkPtr (get_reg S64 RDX v) cap)) /\
    forall h, active md parent next (install_pair parent e off h v).
Proof.
  intros sy lo pm l Plan Ctx Body Ret Value Home Low Apart Place Slot Member Only.
  set (addr := get_reg S64 RDX v).
  destruct (replace_cell (refresh (lf_store lf) v) (HSlot e) (CWord (WInt addr))) as (mid & Addr & Word).
  destruct (replace_cell mid (HSlot off) (CCap cap)) as (out & Lower & Cell).
  assert (Read : read_temp pm out d P = Some (WPtr (mkPtr addr cap))).
  { unfold read_temp. rewrite Home,Low,Cell,Lower,Word by congruence. reflexivity. }
  exists out. split.
  - refine (bind_result ge sy f st [] b src lf cs m m fuel d P P _ _ v out Ret Value eq_refl eq_refl Member Only Read _).
    intros h Free. unfold occupies in Free. fold lo pm in Free. rewrite Home,Low in Free. rewrite Lower,Addr by tauto. reflexivity.
  - split; [exact Read|]. intro h. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
    refine (spill pm rc parent mid _ out off (get_reg S64 RCX v)
      (spill pm rc parent _ (tested h v) mid e addr (flags_body _ _ _ _ _ _ _ Body) Addr _
        (slot_range _ _ _ _ Place) (slot_align _ _ _ _ Place) (slot_clear _ _ _ _ Place))
      Lower _ (slot_range _ _ _ _ Slot) (slot_align _ _ _ _ Slot) (slot_clear _ _ _ _ Slot)).
    + rewrite Word. apply wrap_small,get_reg_range.
    + now rewrite Cell.
Qed.

(** Both result registers survive the callee's epilogue. The saved
    return address sends control to the caller's exception test. *)
Lemma numeric_pair {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc resume rc b src u x lw first last
    (post : option target -> lconfig -> machine -> Prop) :
  let s := call_machine c in
  lreachable ge lo first last -> frame rc s u -> exit_area rc s u -> pair_input rc s u src x lw ->
  (resume < List.length code)%nat -> caller_pc s = address_of a resume ->
  (forall v, mapped v = mapped u ->
    (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes v p = bytes u p) ->
    get_reg S64 RAX v = 0 -> get_reg S64 RDX v = wrap S64 x -> get_reg S64 RCX v = lw ->
    stack v = wrap S64 (stack s + 8) -> get_reg S64 RBP v = get_reg S64 RBP s -> top_link s v = top_link s s ->
    (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) ->
    exists next, lreachable ge lo last next /\ post (Some (Resume resume)) next v) ->
  fragment result a c ge lo post (rejump_lines rc b None (EJumpPlain (PReturnValue (RClass P) src Registers))) pc first u.
Proof.
  intros s Skip Frame Area Input Bound Address Done.
  destruct (pair_loads a c lo rc u first src x lw Area (proj1 Frame) Input)
    as [(op & suf & args & Load & Safe & Step) (op' & suf' & args' & Lower & Safe' & Step')].
  cbn [rejump_lines rpjump_lines rret_value]. rewrite Load,Lower.
  split; [exact Safe|]. intro h. rewrite Step. exists first. split; [apply rt_refl|]. left. split; [reflexivity|].
  split; [exact Safe'|]. intro h'. rewrite Step'. exists last. split; [exact Skip|]. left. split; [reflexivity|].
  eapply numeric_exit; [| |exact Bound|exact Address|].
  - destruct Frame as (BP & SP & TP & Regs & Words).
    split; [exact BP|]. split; [exact SP|]. split; [exact TP|]. split; [|exact Words].
    intros r CS Miss. specialize (Regs r CS Miss). destruct r; exact Regs.
  - destruct Area. constructor; assumption.
  - intros v Map Bytes Clear D C _. apply Done; [exact Map|exact Bytes|exact Clear| |].
    + rewrite D,get_set_reg_other by discriminate. rewrite get_set_reg_same by easy. apply wrap_wrap.
    + rewrite C,get_set_reg_same by easy. destruct src; [|destruct Input as [_ ->]; reflexivity|contradiction].
      destruct Input as [_ (off & _ & _ & ->)]. apply wrap_small,read_at_range.
Qed.

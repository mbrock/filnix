(** The imported function returns its result in registers. We bind
    that value in the caller's IR and check the moves that install it
    in the caller's own registers and stack slots. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Steps Single ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64Asm Amd64File Amd64AllocatedHome Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectRep SelectFragment SelectMoves SelectReturn SelectCall SelectStack
  SelectFlight SelectResult SelectDriver SelectInvoke OpenIR OpenLocated Amd64Xmm SelectLanes SelectImportLane.
From Backend Require SelectLet LocatedCuts LocatedNeed SelectSpill.
Import ListNotations.
Local Open Scope Z_scope.

Definition resume_frame_at site lf st := mkLFrame (lf_fn lf) st (lf_locals lf) None
  (Exec (site_label site) (site_rest site) (site_jump site)).

Section ImportResult.
Context (E : effect) (md : Syntax.module) (ge : genv) (l : lconfig) (site : call_site)
  (xs : list Values.word) (m : Memory.mem) (v : machine).
Let lo := layout_of md.
Let lf := lc_frame l.
Let pm := lo_place lo (lf_fn lf).
Let old := view pm (lf_store lf).
Let fresh := refresh (lf_store lf) v.
Definition resume_at st := mkLConfig (resume_frame_at site lf st) (lc_callers l) m (lc_fuel l).
Hypothesis Site : open_site ge (config_of lo l) site.
Hypothesis Args : map_option (arg_x ge old) (site_args site) = Some xs.
Lemma bind_import o st e : E ge site xs (lc_mem l) o m -> returned_env (site_result site) o old = Some e ->
  writes pm (result_names (site_result site)) old e fresh st -> open_lstep E ge lo l (resume_at st).
Proof.
  intros Effect Return Write. refine (located_import E ge lo l site xs o m e (lf_store lf) fresh st
    (loses_same _ _) Site Args Effect Return _ Write).
  intros h Keep. apply (refresh_loses (Abi.module_symbols md) (lf_fn lf)). intro Lost. apply Keep.
  destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind).
  cbn [config_of frame_of c_frame fr_at] in At. unfold lf. rewrite At.
  destruct Kind as [->|[q ->]]; split; first [discriminate|exact Lost].
Qed.

Lemma bind_one st d k x y : site_result site = CResult d k -> E ge site xs (lc_mem l) (Ret x) m -> word_at_class k x = Some y ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  read_temp pm st d k = Some y -> (forall h, ~ occupies pm d k h -> st h = fresh h) ->
  open_lstep E ge lo l (resume_at st).
Proof.
  intros Res Effect Cast Member Only Read Other. eapply bind_import with (e:=put d y old); [exact Effect|rewrite Res|rewrite Res].
  - cbn -[word_at_class]. now rewrite Cast.
  - split; [|intros h Free; apply Other; exact (Free d k Member (or_introl (or_introl eq_refl)))].
    intros n t InT Write. rewrite lookup_put_name in *.
    destruct (name_eqb n d) eqn:Eq.
    + apply name_eqb_true in Eq. subst n. now rewrite (Only t InT).
    + apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
Qed.

(** The caller reads only EDX for a 32-bit result. An indirect callee
    can return a full word in RDX under the same signature. *)
Definition caller_registers K ro sig pc o := FileCall.registers K ro m sig pc v o \/
  (sig = RClass W /\ get_reg S64 RAX v = 0 /\ o = Ret (WInt (get_reg S32 RDX v))).

(** The pending move depends on the result type. A pointer needs
    a second move to save its [[lower]] from RCX. *)
Theorem bind_packet o c parent pl rc dest K ro pc : E ge site xs (lc_mem l) o m ->
  validated md -> In (IFunc (lf_fn lf)) md ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some rc ->
  within c parent -> body pm rc parent fresh v ->
  (forall d k off, In (d,k) (pm_temps pm) -> occupies pm d k (HSlot off) -> slot_ok rc parent v off) ->
  home_of pm rc dest -> site_result site = binding_of rc dest ->
  (exists ys, result_packet (site_result site) o ys) -> caller_registers K ro (type_of rc dest) pc o ->
  exists st, let next := resume_at st in open_lstep E ge lo l next /\
    match dest with
    | Longs _ _ => False
    | Lane p d => get_reg S64 RAX v = 0 /\
        match nm_find d (rc_reg rc) with
        | Some r => forall h, active md parent next
            (set_reg S64 (home_register r) (get_reg S64 RAX (extracted p h v)) (extracted p h v))
        | None => exists e, slot (rc_cx rc) (KTmp d) = Some e /\ slot_ok rc parent v e /\
            (forall cap, st (HSlot e) <> CCap cap) /\ forall h, active md parent next
              (set_bytes (write_at S64 (bytes v) (at_slot parent e) (get_reg S64 RAX (extracted p h v))) (extracted p h v)) end
    | General (Plain d) => pending_result (active md parent next) rc d v \/
        exists n e, d = Some n /\ get_reg S64 RAX v = 0 /\ nm_find n (rc_reg rc) = None /\
          slot (rc_cx rc) (KTmp n) = Some e /\ slot_ok rc parent v e /\
          (forall cap, st (HSlot e) <> CCap cap) /\ forall h, active md parent next (install_slot parent e h v)
    | General (Pair d) => (exists cap, o = Ret (WPtr (mkPtr (get_reg S64 RDX v) cap)) /\
        read_temp pm st d P = Some (WPtr (mkPtr (get_reg S64 RDX v) cap))) /\
        (pending_pointer (fun s off t => s = parent /\ pm_lower pm d = HSlot off /\ active md parent next t) c rc d v \/
         exists e off, get_reg S64 RAX v = 0 /\ nm_find d (rc_reg rc) = None /\ slot (rc_cx rc) (KTmp d) = Some e /\
           slot (rc_cx rc) (KLower (KTmp d)) = Some off /\ pm_lower pm d = HSlot off /\
           slot_ok rc parent v e /\ slot_ok rc parent v off /\ (forall cap, st (HSlot e) <> CCap cap) /\
           forall h, active md parent next (install_pair parent e off h v))
    end.
Proof.
  intros Effect V Member Plan Ctx Bounds Body Slots Home Res (ys & Packet) Regs. rewrite Res in Packet.
  assert (Only : forall n k, In (n,k) (pm_temps pm) -> forall t, In (n,t) (pm_temps pm) -> t = k).
  { intros n k Class t Temp. unfold pm,lo,layout_of in Class,Temp. rewrite LocatedNeed.allocated_inventory in Class,Temp.
    eapply LocatedCuts.unique_class; [exact (valid_function_temps _ _ V Member)|exact Temp|exact Class]. }
  destruct dest as [[[d|]|d]|p d|x y]; cbn [home_of binding_of type_of] in Home,Res,Regs,Packet; try contradiction.
  2,3,4: destruct Regs as [Regs|[Bad _]]; [|try destruct p; discriminate].
  - destruct o as [[x|p|q z]| | | | | | | |]; try contradiction.
    2,3: cbn [result_binding destination_result] in Packet; destruct (temp_is_w rc d);
      destruct Packet as (_ & Bad & _ & Limit); contradiction.
    set (half := temp_is_w rc d). set (k := if half then W else L).
    set (z := get_reg (width half) RDX v).
    assert (Reg : get_reg S64 RAX v = 0 /\ word_at_class k (WInt x) = Some (WInt z)).
    { unfold caller_registers in Regs. cbn [result_type destination_type] in Regs. fold half in Regs.
      destruct Regs as [Regs|(Eq & Clear & Value)].
      - assert (Both : get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = x) by (destruct half; exact Regs).
        destruct Both as [Clear <-]. split; [exact Clear|].
        transitivity (Some (WInt (wrap (width half) (get_reg S64 RDX v)))).
        + unfold k. destruct half; reflexivity.
        + unfold z,get_reg. now rewrite wrap_narrower by (destruct half; cbn; lia).
      - injection Value as ->. split; [exact Clear|]. unfold k,z. destruct half; [|discriminate].
        change (Some (WInt (wrap S32 (get_reg S32 RDX v))) = Some (WInt (get_reg S32 RDX v))).
        unfold get_reg. now rewrite wrap_wrap. }
    destruct Reg as [Clear Cast].
    assert (Class : In (d,k) (pm_temps pm)) by (destruct Home as [(r & _ & _ & A)|(e & _ & _ & _ & A)]; exact A).
    destruct (replace_cell fresh (pm_home pm d) (integer_cell k z)) as (out & Other & Cell).
    exists out. split.
    + eapply bind_one with (k:=k) (x:=WInt x) (y:=WInt z);
        [exact Res|exact Effect|exact Cast|exact Class|exact (Only _ _ Class)| |].
      * unfold k. destruct half; unfold read_temp; now rewrite Cell.
      * intros h Free. apply Other. intro Eq. apply Free. now left.
    + destruct Home as [(r & Dest & Home & _)|(e & Dest & Slot & Home & _)].
      2: { rewrite Home in Other,Cell. pose proof (Slots _ _ _ Class (or_introl (eq_sym Home))) as Ok.
           right. exists d,e. refine (conj eq_refl (conj Clear (conj Dest (conj Slot (conj Ok (conj _ _)))))).
           - rewrite Cell. unfold k. destruct half; discriminate.
           - intro h. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
             refine (spill pm rc parent _ (tested h v) out e (get_reg S64 RDX v) (flags_body _ _ _ _ _ _ _ Body) Other _
               (slot_range _ _ _ _ Ok) (slot_align _ _ _ _ Ok) (slot_clear _ _ _ _ Ok)).
             rewrite Cell. unfold k,z,get_reg. rewrite wrap_wrap. destruct half; cbn [integer_cell encodes width];
               [apply wrap_narrower; cbn; lia|reflexivity]. }
      rewrite Home in Other,Cell. left. split; [exact Clear|]. exists r. split; [exact Dest|]. intro h. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
      refine (register_write pm rc parent _ (tested h v) out r z (flags_body _ _ _ _ _ _ _ Body) Other _
        (SelectLet.saved_destination _ _ _ _ _ _ Ctx Dest)).
      rewrite Cell. apply integer_write. unfold k,z,get_reg. destruct half; apply wrap_wrap.
  - destruct o; try contradiction. exists fresh. split.
    + eapply bind_import with (e:=old); [exact Effect|rewrite Res; reflexivity|rewrite Res]. split; [intros n k T [Bad|Bad]; easy|auto].
    + left. split; [apply clear_bit; exact Regs|]. intro h. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|]. exact (flags_body _ _ _ _ _ _ _ Body).
  - assert (Both : exists off, pm_lower pm d = HSlot off /\ pm_home pm d <> HSlot off /\ In (d,P) (pm_temps pm)).
    { destruct Home as [(r & off & _ & _ & _ & H & Lw & Cl)|(e & off & _ & _ & H & _ & _ & Lw & Ne & Cl)];
        exists off; split; [exact Lw|split; [congruence|exact Cl]|exact Lw|split; [congruence|exact Cl]]. }
    destruct Both as (off & Low & Apart & Class).
    destruct o as [[x|[addr cap]|q z]| | | | | | | |]; try contradiction; try solve [destruct Packet as (_ & Bad & _); contradiction].
    destruct Regs as (Clear & Addr & _). cbn [ptr_addr] in Addr. subst addr.
    pose proof (Slots _ _ _ Class (or_intror (conj eq_refl (eq_sym Low)))) as Ok. set (z := get_reg S64 RDX v).
    destruct (replace_cell fresh (pm_home pm d) (CWord (WInt z))) as (mid & Other & Word).
    destruct (replace_cell mid (HSlot off) (CCap cap)) as (out & Lower & Cell).
    assert (Read : read_temp pm out d P = Some (WPtr (mkPtr z cap))).
    { unfold read_temp. rewrite Low,Cell,Lower,Word by exact Apart. reflexivity. }
    exists out. split.
    + refine (bind_one out d P _ _ Res Effect eq_refl Class (Only _ _ Class) Read _).
      intros h Free. unfold occupies in Free. rewrite Low in Free. rewrite Lower,Other by tauto. reflexivity.
    + split; [now exists cap|]. destruct Home as [(r & q & Dest & Wide & Slot & Home & Eq & _)|(e & q & Dest & At & Home & _ & Slot & Eq & Ne & _)];
        rewrite Low in Eq; injection Eq as <-; rewrite Home in Other,Word.
      2: { right. exists e,off. pose proof (Slots _ _ _ Class (or_introl (eq_sym Home))) as Good.
           refine (conj Clear (conj Dest (conj At (conj Slot (conj Low (conj Good (conj Ok (conj _ _)))))))).
           - rewrite Lower,Word by congruence. discriminate.
           - intro h. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
             refine (spill pm rc parent mid _ out off (get_reg S64 RCX v)
               (spill pm rc parent _ (tested h v) mid e z (flags_body _ _ _ _ _ _ _ Body) Other _
                 (slot_range _ _ _ _ Good) (slot_align _ _ _ _ Good) (slot_clear _ _ _ _ Good))
               Lower _ (slot_range _ _ _ _ Ok) (slot_align _ _ _ _ Ok) (slot_clear _ _ _ _ Ok)).
             + rewrite Word. apply wrap_small,get_reg_range.
             + now rewrite Cell. }
      left. split; [exact Clear|]. exists parent,r,off. split; [exact Bounds|]. split; [exact Dest|].
      split; [exact Wide|]. split; [exact Slot|]. split; [exact Ok|]. split; [exact (body_frame _ _ _ _ _ Body)|].
      intro h. split; [reflexivity|]. split; [exact Low|]. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
      refine (spill pm rc parent mid _ out off (get_reg S64 RCX v)
        (register_write pm rc parent _ (tested h v) mid r z (flags_body _ _ _ _ _ _ _ Body) Other _
          (SelectLet.saved_destination _ _ _ _ _ _ Ctx Dest))
        Lower _ (slot_range _ _ _ _ Ok) (slot_align _ _ _ _ Ok) (slot_clear _ _ _ _ Ok)).
      * rewrite Word. apply wrap_small,get_reg_range.
      * now rewrite Cell.
  - destruct Home as (Class & Wide & Home).
    assert (Value : get_reg S64 RAX v = 0 /\ o = Ret (WInt (read_lane p XMM0 v))).
    { destruct p; destruct o as [[x| | ]| | | | | | | |]; try contradiction;
        destruct Regs as [Clear <-]; now split. }
    destruct Value as [Clear ->]. set (z := read_lane p XMM0 v).
    destruct (replace_cell fresh (pm_home pm d) (CWord (WInt z))) as (out & Other & Cell).
    exists out. split.
    + refine (bind_one out d (floating p) _ (WInt z) Res Effect _ Class (Only _ _ Class) _ _).
      * transitivity (Some (WInt (wrap (lane p) z))); [destruct p; reflexivity|].
        unfold z,read_lane. now rewrite wrap_wrap.
      * destruct p; unfold read_temp; now rewrite Cell.
      * intros h Free. apply Other. intro Eq. apply Free. now left.
    + split; [exact Clear|].
      assert (Body' : forall h, body pm rc parent fresh (extracted p h v)).
      { intro h. eapply SelectSpill.preserve_body; [|exact Body]. split; [reflexivity|]. split; [reflexivity|].
        intros r _ Ne. unfold extracted. now rewrite get_set_reg_other. }
      destruct (nm_find d (rc_reg rc)) as [r|] eqn:Dest.
      * rewrite Home in Other,Cell. intro h. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
        refine (register_write pm rc parent _ _ out r _ (Body' h) Other _ (SelectLet.saved_destination _ _ _ _ _ _ Ctx Dest)).
        rewrite Cell,wrap_small by apply get_reg_range. now rewrite extracted_word.
      * destruct Home as (e & At & Home). rewrite Home in Other,Cell.
        pose proof (Slots _ _ _ Class (or_introl (eq_sym Home))) as Good.
        exists e. split; [exact At|]. split; [exact Good|]. split; [rewrite Cell; discriminate|].
        intro h. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
        refine (spill pm rc parent _ _ out e (get_reg S64 RAX (extracted p h v)) (Body' h) Other _
          (slot_range _ _ _ _ Good) (slot_align _ _ _ _ Good) (slot_clear _ _ _ _ Good)).
        rewrite Cell,wrap_small by apply get_reg_range. now rewrite extracted_word.
Qed.
End ImportResult.

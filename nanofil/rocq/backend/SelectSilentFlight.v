(** The processor can omit a [[flight]] when its address already
    occupies the result register and its [[lower]] already occupies
    the result slot. The IR still defines a pointer. We follow the
    lower back to its donor, which need not supply the address. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Fuse Amd64Word Amd64Machine
  Amd64Flow Amd64AllocatedHome Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64File
  Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout SelectFragment
  SelectCopy SelectMoves SelectDriver SelectInv SelectWindows SelectSpill SelectOffset SelectLoadForm SelectLoad
  SelectFlightInputs SelectNoLower SelectAdjust.
From Backend Require RegsProof.
Import ListNotations.
Local Open Scope list_scope.

Definition shared rc d arg lw := shared_lower (rc_cx rc) lw d = true /\
  exists n r, flight_arg_val arg = Tmp n /\ nm_find n (rc_reg rc) = Some r /\ nm_find d (rc_reg rc) = Some r.

Definition accepts x d arg lw :=
  let rc := context x in
  adjust_ok x d Unchanged arg arg lw && shared_lower (rc_cx rc) lw d &&
  match flight_arg_val arg with
  | Tmp n => match nm_find n (rc_reg rc), nm_find d (rc_reg rc) with
    | Some r, Some s => hreg_eqb r s
    | _, _ => false end
  | _ => false end && match emitted x with [] => true | _ => false end.

Lemma accepts_spec x d arg lw : accepts x d arg lw = true ->
  emitted x = [] /\ adjust_ok x d Unchanged arg arg lw = true /\ shared (context x) d arg lw.
Proof.
  unfold accepts. rewrite !andb_true_iff. intros [[[Ok Lower] Reg] Empty].
  split; [now destruct (emitted x)|]. split; [exact Ok|]. split; [exact Lower|].
  destruct (flight_arg_val arg) as [n| |] eqn:Arg; try discriminate.
  destruct (nm_find n _) as [r|] eqn:Src, (nm_find d _) as [s|] eqn:Dst; try discriminate.
  apply RegsProof.hreg_eqb_spec in Reg. subst s. exists n,r. auto.
Qed.

(** The located store already holds the two cells that the IR writes.
    We name the destination in the local path so that its next use
    can recover the donor's root even if the donor is then dead. *)
Lemma rename md ge x c s u st locals cs b locs rest j m fuel d arg lw :
  let f := fn x in let rc := context x in let pm := allocated_placement (fn x) (lowered x) (context x) in let lo := layout_of md in
  let i := Flight d Copy [arg] lw in
  let l := at_inst f st locals cs b (i :: locs ++ rest) j m fuel in
  lo_place lo f = pm -> prepared_insts locs = [] -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  adjust_ok x d Unchanged arg arg lw = true -> shared rc d arg lw ->
  within c s -> body pm rc s st u -> frame_slots pm rc s u -> operand_reads pm st i ->
  local_path ge lo [d] l (at_inst f st locals cs b rest j m fuel) /\ slot_flow lo s l u st u [d].
Proof.
  intros f rc pm lo i l Place Skip Unique Ok [Lower (n & r & Arg & Src & Dst)] Bounds Body Free Reads.
  destruct lw as [|[q| |]]; try discriminate.
  unfold shared_lower in Lower. apply andb_true_iff in Lower as [_ Lower].
  destruct (slot (rc_cx rc) (KLower (KTmp q))) as [off|] eqn:From; [|discriminate].
  destruct (slot (rc_cx rc) (KLower (KTmp d))) as [dest|] eqn:To; [|discriminate].
  apply Z.eqb_eq in Lower. subst dest.
  unfold adjust_ok in Ok. fold rc in Ok. cbn zeta in Ok. rewrite To in Ok.
  assert (Input : locate rc (flight_arg_val arg) = Some (FromReg r)) by (rewrite Arg; unfold locate; now rewrite Src).
  rewrite Input in Ok. destruct (locate rc (Tmp d)) in Ok; [|discriminate].
  rewrite !andb_true_iff in Ok. destruct Ok as [[[[[[[[Kd D] Donor] A] _] _] _] _] _].
  unfold donor_ok in Donor. rewrite !andb_true_iff in Donor. destruct Donor as [[Kq Q] _].
  assert (Use : In q (Validate.inst_uses i)) by (unfold i; destruct arg as [[]|[]]; cbn; auto).
  destruct (donor x s u st i Body Free Reads ge q off Kq Q From Use) as (cap & Cap & Slot & _ & Cell & _).
  assert (Read : In n (Validate.inst_uses i)).
  { unfold i. destruct arg as [v|v]; cbn [flight_arg_val] in Arg; subst v; now left. }
  destruct (flight_value x c s u st i Bounds Body Free Reads ge m arg _ A Input)
    as [_ Value]; [intros name E; assert (name = n) by congruence; now subst name|].
  unfold arg_ok in A. rewrite Arg in A. apply andb_true_iff in A as [Kn N].
  assert (Reg : pm_home pm d = HReg r /\ pm_home pm n = HReg r).
  { unfold pm. cbn [allocated_placement pm_home]. unfold temp_home,key_pm_loc.
    fold (kept x d) (kept x n) rc. now rewrite Kd,Kn,Src,Dst. }
  destruct Reg as [Out Inp].
  assert (Root : pm_lower pm d = HSlot off).
  { unfold pm. cbn [allocated_placement pm_lower]. unfold lower_home. fold (kept x d) rc. now rewrite Kd,To. }
  destruct (Reads _ _ Read (temp_member _ _ _ N)) as (v & _ & Addr & _).
  pose proof (proj2 (body_homes _ _ _ _ _ Body _ _ _ (temp_member _ _ _ N) (or_introl (eq_sym Inp)))) as Bits.
  assert (Word : st (HReg r) = CWord (WInt (read_input S64 (FromReg r) u))).
  { unfold read_temp in Addr. fold pm in Addr. rewrite Inp in Addr.
    destruct arg; destruct (st (HReg r)) as [[z| |]| |]; try discriminate; try contradiction;
      change (get_reg S64 (home_register r) u = z) in Bits; now rewrite <- Bits. }
  fold pm in Slot,Value,Cap. split.
  - unfold lo in Place. refine (adjust_step md ge f st st st locals cs b locs rest j m fuel d Unchanged arg arg (LowerOf (Tmp q))
      (read_input S64 (FromReg r) u) cap Skip _ _ _ _ _ _ _ _).
    + rewrite Place. exact (temp_member _ _ _ D).
    + now rewrite Place.
    + intros h _. reflexivity.
    + now rewrite Place,Root.
    + intros h _. reflexivity.
    + now rewrite Place,Out.
    + rewrite Place,Root,Out. discriminate.
    + rewrite <- Place in Value,Cap. cbn -[flight_arg_x flight_cap view lo_place read_input].
      now rewrite Value,Cap.
  - destruct (Reads _ _ Use (temp_member _ _ _ Q)) as (val & _ & QRead & _).
    rewrite <- Place in Slot,Root,Out.
    rewrite <- Place in QRead. eapply copied_slots with (src:=q) (off:=off) (dest:=off) (cap:=cap) (val:=val);
      [|exact Use|exact QRead|exact Slot|exact Cell| |exact Root|exact Cell| |reflexivity|intros; reflexivity].
    + change (In (q,P) (pm_temps (lo_place lo f))). rewrite Place. exact (temp_member _ _ _ Q).
    + change (In (d,P) (pm_temps (lo_place lo f))). rewrite Place. exact (temp_member _ _ _ D).
    + change (forall k, st (pm_home (lo_place lo f) d) <> CCap k). rewrite Out,Word. discriminate.
Qed.

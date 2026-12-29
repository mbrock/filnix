(** The caller reads the result only after checking its size. The
    thread's buffer holds one data word and one [[lower]] word. Only
    a caller that expects a pointer needs the lower. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Steps.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64LoopGuard
  Amd64StaticUsesLines Amd64File Located LocatedAllocation LocatedLive Gimso SelectRep SelectFragment
  SelectFile SelectMoves SelectReturn SelectStack SelectCall SelectFlight SelectSpill SelectInline
  SelectAdapterFrame SelectAdapterRead SelectAdapterStep SelectAdapterBind SelectAdapterTail.
From Backend Require SelectResult LocatedCuts LocatedNeed.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition preserved_lowers parent v t (out : store) :=
  forall e q, out (HSlot e) = CCap q -> e mod 8 = 0 -> contents parent t e = contents parent v e.

Definition outside_data rc parent v t := forall e, e mod 8 = 0 ->
  (forall n, slot (rc_cx rc) (KTmp n) <> Some e) -> contents parent t e = contents parent v e.

Lemma data_only c rc parent d v :
  (nm_find d (rc_reg rc) = None -> exists off, slot (rc_cx rc) (KTmp d) = Some off /\ slot_ok rc parent v off) ->
  outside_data rc parent v (save_data c rc parent d v).
Proof.
  intros Spill e Al Away. unfold save_data. destruct (nm_find _ _) as [r|]; [reflexivity|].
  destruct (Spill eq_refl) as (off & At & Good). rewrite At.
  refine (spill_other parent (fetch c v false) off _ e _ Al (slot_align _ _ _ _ Good)).
  specialize (Away d). congruence.
Qed.

Definition installed pm rc parent v dest x cap lw out t :=
  body pm rc parent out t /\ local_bytes parent v t /\ mapped t = mapped v /\
  match dest with
  | SelectResult.Plain _ => preserved_lowers parent v t out /\ outside_data rc parent v t
  | SelectResult.Pair d => exists off mid,
      pm_lower pm d = HSlot off /\ slot_ok rc parent v off /\
      read_temp pm out d P = Some (WPtr (mkPtr x cap)) /\
      bytes t = write_at S64 (bytes mid) (at_slot parent off) lw /\ preserved_lowers parent v mid out /\ outside_data rc parent v mid
  end.

Definition copy_lines rc dest exc retok finish :=
  let '(need,cells) := Abi.generic_result (SelectResult.result_binding rc dest) in
  [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] ++ rgeneric_results rc need cells retok ++ [label finish].

Section Copy.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (hs : nat -> nat -> havoc) (c : function_call)
  (ge : genv) (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (functions : FileCall.table) (md : Syntax.module) (f : func) (st : store) (b : name) (j : jump)
  (lf : lframe) (cs : list (lframe * pending)) (m : Memory.mem) (fuel x lw : Z) (cap : Values.cap)
  (parent v : machine) (rc : rctx) (pl : plan).
Let sy := Abi.module_symbols md.
Let lo := allocated_layout sy.
Let pm := lo_place lo (lf_fn lf).
Let start dest := mkLConfig (mkLFrame f st [] None (Exec b [] j))
  ((lf,converted_pending (SelectResult.result_binding rc dest) (fn_ret f))::cs) m fuel.
Let run := segment FileCall.owned (FileCall.result functions) a hs ge lo cut rep c.
Let failure := [ins "mov" "q" [reg "rdx";reg "rdi"];ins "mov" "l" [imm 8;reg "esi"];
  ins "xor" "l" [reg "edx";reg "edx"];ins0 "call" [plt "filc_cc_rets_check_failure"];ins0 "ud2" []].

Theorem copy_result dest pc exc retok finish :
  let lines := copy_lines rc dest exc retok finish in let last := (pc + List.length lines)%nat in
  unique_labels code = true -> placed_at code pc lines ->
  (forall i, (pc <= i < last)%nat -> cut i = false) ->
  validated md -> In (IFunc (lf_fn lf)) md -> allocated_context sy (lf_fn lf) pl = Some rc ->
  inline_space c -> backed c v -> within c parent -> tls parent = tls (call_machine c) ->
  rc_framed rc = true -> exit_area rc parent v -> body pm rc parent (refresh (lf_store lf) v) v ->
  (forall d k e, In (d,k) (pm_temps pm) -> occupies pm d k (HSlot e) -> slot_ok rc parent v e) ->
  call_home pm rc dest -> body_value ge (view (lo_place lo f) st) f j x cap ->
  get_reg S64 RAX v = 0 -> get_reg S64 RDX v = 8 -> wrap S64 x = x -> wrap S64 lw = lw ->
  read_at S64 (bytes v) (tls (call_machine c) + offset false 0) = x ->
  read_at S64 (bytes v) (tls (call_machine c) + offset true 0) = lw ->
  (forall out t, let next := mkLConfig (with_store lf out) cs m fuel in
    lstep ge lo (start dest) next -> installed pm rc parent v dest x cap lw out t -> run (cut last) next last t) ->
  run (cut pc) (start dest) pc v.
Proof.
  intros lines last Unique Here Interior Valid Member Ctx Space Back Bounds TLS Framed Area Body Slots Home Value Clear Size X LW Data Shadow End.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (Only : forall n k, In (n,k) (pm_temps pm) -> forall t, In (n,t) (pm_temps pm) -> t = k).
  { intros n k Class t Temp. unfold pm,lo in Class,Temp. rewrite LocatedNeed.allocated_inventory in Class,Temp.
    eapply LocatedCuts.unique_class; [exact (valid_function_temps _ _ Valid Member)|exact Temp|exact Class]. }
  assert (Base : forall h h', get_reg S64 RSI (checked c v h h') = tls (call_machine c)).
  { intros h h'. change (get_reg S64 RSI (set_reg S64 RSI (tls (call_machine c)) (tested h v)) = tls (call_machine c)).
    rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
  assert (Move : forall h h' d, data_home pm rc parent v d -> let z := checked c v h h' in
    data_home pm rc parent z d /\ (nm_find d (rc_reg rc) = None -> exists off, slot (rc_cx rc) (KTmp d) = Some off /\ slot_ok rc parent z off)).
  { intros h h' d [Reg|(e & E & At & H & Good)] z.
    - split; [now left|destruct Reg as (r & R & _); congruence].
    - assert (G : slot_ok rc parent z e) by (destruct Good; constructor; assumption).
      split; [right; exists e; auto|intro; exists e; auto]. }
  destruct dest as [[d|]|d].
  2: { refine (discard_result a hs c ge lo cut rep functions _ pc v exc finish Here Interior Clear _).
       intro h. pose proof (discard_converted ge sy f st b j lf cs m fuel x cap v Value) as Step.
       eexists. split; [apply rt_step; exact Step|]. apply End; [exact Step|].
       split; [exact (flags_body _ _ _ _ _ _ _ Body)|]. split; [unfold local_bytes; reflexivity|]. split; [reflexivity|].
       split; unfold preserved_lowers,outside_data; reflexivity. }
  - set (k := if temp_is_w rc d then W else L).
    assert (Dest : data_home pm rc parent v d /\ In (d,k) (pm_temps pm)).
    { destruct Home as [(r & Dest & H & Class)|(e & Dest & At & H & Class)]; split; try assumption.
      - left. now exists r.
      - right. exists e. exact (conj Dest (conj At (conj H (Slots d k e Class (or_introl (eq_sym H)))))). }
    destruct Dest as [Dest Class].
    set (cell := Cell 0 k (CellValue (Tmp d)) None).
    assert (Shape : lines = ([ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] ++ slot_load (rc_cx rc) KThread "rsi" ++
      ins "cmp" "q" [imm 8;reg "rdx"] :: ins0 "jae" [sym retok] :: failure ++ [label retok]) ++
      (rgeneric_slot_copy rc cell ++ [label finish])).
    { unfold lines,copy_lines,SelectResult.result_binding,destination_result,cell,k. destruct (temp_is_w rc d);
        unfold rgeneric_results,Abi.generic_result; cbn [Abi.result_tos Abi.indexed map fst snd flat_map]; rewrite app_nil_r, <- !app_assoc; reflexivity. }
    unfold last in *. rewrite Shape in Here,Interior,End.
    refine (take_result a hs c ge lo cut rep functions _ pc rc parent v exc retok failure _ finish Unique Here Interior Framed Area Bounds Frame TLS Clear Size _).
    intros h h'. set (z := checked c v h h').
    destruct (Move h h' d Dest) as [Home' Spill].
    exists (save_data c rc parent d z). split.
    + exact (copy_cell a c lo (start (SelectResult.Plain (Some d))) rc parent d z k None Space Back Bounds (Base h h') (proj1 Frame) Spill ltac:(discriminate)).
    + destruct (bind_integer c sy ge f st b j lf cs m fuel x cap parent z rc pl Value Ctx (checked_body _ _ _ _ _ _ _ _ Body) Data Only d Home' Class)
        as (out & Step & State & Local & Map & Writes). eexists. split; [apply rt_step; exact Step|]. apply End; [exact Step|].
      exact (conj State (conj Local (conj Map (conj Writes (data_only c rc parent d z Spill))))).
  - assert (Dest : exists off, data_home pm rc parent v d /\ In (d,P) (pm_temps pm) /\
      temp_is_w rc d = false /\ slot (rc_cx rc) (KLower (KTmp d)) = Some off /\
      pm_lower pm d = HSlot off /\ pm_home pm d <> HSlot off).
    { destruct Home as [(r & off & R & W & S & H & L & Class)|(e & off & R & At & H & W & S & L & Ne & Class)].
      - exists off. split; [left; now exists r|]. repeat split; try assumption; congruence.
      - exists off. split; [right; exists e; exact (conj R (conj At (conj H (Slots d P e Class (or_introl (eq_sym H))))))|].
        repeat split; try assumption; congruence. }
    destruct Dest as (off & Dest & Class & Wide & Slot & Low & Ne).
    pose proof (Slots d P off Class (or_intror (conj eq_refl (eq_sym Low)))) as Good.
    set (cell := Cell 0 P (CellValue (Tmp d)) (Some (CellValue (Tmp d)))).
    assert (Shape : lines = ([ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] ++ slot_load (rc_cx rc) KThread "rsi" ++
      ins "cmp" "q" [imm 8;reg "rdx"] :: ins0 "jae" [sym retok] :: failure ++ [label retok]) ++
      (rgeneric_slot_copy rc cell ++ [label finish])).
    { unfold lines,copy_lines,SelectResult.result_binding,destination_result,cell,rgeneric_results,Abi.generic_result.
      cbn [Abi.result_tos Abi.indexed map fst snd flat_map]. rewrite app_nil_r, <- !app_assoc. reflexivity. }
    unfold last in *. rewrite Shape in Here,Interior,End.
    refine (take_result a hs c ge lo cut rep functions _ pc rc parent v exc retok failure _ finish Unique Here Interior Framed Area Bounds Frame TLS Clear Size _).
    intros h h'. set (z := checked c v h h'). set (mid := save_data c rc parent d z).
    destruct (Move h h' d Dest) as [Home' Spill].
    assert (Good' : slot_ok rc parent z off) by (destruct Good; constructor; assumption).
    exists (save_lower c parent off mid). split.
    + refine (copy_cell a c lo (start (SelectResult.Pair d)) rc parent d z P (Some off) Space Back Bounds (Base h h') (proj1 Frame) Spill _).
      intros e E. inversion E; subst. auto.
    + destruct (copy_data a c lo (start (SelectResult.Pair d)) rc parent d z Space Back Bounds (Base h h') (proj1 Frame) Spill)
        as (_ & _ & _ & _ & Same).
      assert (Read : read_at S64 (bytes mid) (tls (call_machine c) + offset true 0) = lw) by (rewrite <- Shadow; exact Same).
      destruct (bind_pair c sy ge f st b j lf cs m fuel x cap parent z rc pl Value Ctx (checked_body _ _ _ _ _ _ _ _ Body) Data Only d off lw Home' Class Wide Low Ne Good' X Read)
        as (out & Step & Result & State & Local & Map & Keeps).
      eexists. split; [apply rt_step; exact Step|]. apply End; [exact Step|].
      split; [exact State|]. split; [exact Local|]. split; [exact Map|]. exists off,mid.
      split; [exact Low|]. split; [exact Good|]. split; [exact Result|]. split; [|exact (conj Keeps (data_only c rc parent d z Spill))].
      unfold save_lower,fetch. rewrite bytes_set_bytes,get_set_reg_same by easy. now rewrite Read,LW.
Qed.
End Copy.

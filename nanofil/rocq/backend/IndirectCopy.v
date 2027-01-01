(** The caller reads the result only after checking its size. The
    thread's buffer holds one data word and one [[lower]] word. Only
    a caller that expects a pointer needs the lower. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Maps Syntax Values Semantics.
From Backend Require Import SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Labels
  Amd64LoopGuard Amd64StaticUsesLines Amd64File Located LocatedAllocation Gimso SelectRep SelectFragment
  SelectMoves SelectReturn SelectStack SelectCall SelectFlight SelectInline SelectAdapterRead
  SelectAdapterStep SelectAdapterBind OpenIR OpenLocated SelectImportLane SelectRouting IndirectSize
  IndirectTail.
From Backend Require SelectResult LocatedCuts LocatedNeed SelectLocalKeep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma checked_body c pm rc s st v h h' : body pm rc s st v -> body pm rc s st (checked c v h h').
Proof.
  intros [Homes (BP & SP & TP & Rest & Words)]. constructor.
  - intros n k loc Member Here. specialize (Homes _ _ _ Member Here).
    destruct loc as [r| |]; try exact Homes. destruct r; exact Homes.
  - split; [exact BP|]. split; [exact SP|]. split; [exact TP|]. split; [|exact Words].
    intros r CS Miss. destruct r; now apply Rest.
Qed.

Definition preserved_lowers parent v t (out : store) :=
  forall e q, out (HSlot e) = CCap q -> e mod 8 = 0 -> contents parent t e = contents parent v e.

Definition outside_data rc parent v t := forall e, e mod 8 = 0 ->
  (forall n, slot (rc_cx rc) (KTmp n) <> Some e) -> contents parent t e = contents parent v e.

Lemma data_only c pm rc parent d v :
  data_home pm rc parent v d ->
  outside_data rc parent v (save_data c rc parent d v) /\
  (forall e, e mod 8 = 0 -> pm_home pm d <> HSlot e -> contents parent (save_data c rc parent d v) e = contents parent v e).
Proof.
  intros [(r & R & H)|(off & R & At & H & Good)]; unfold save_data; rewrite R.
  - unfold outside_data. split; intros; reflexivity.
  - rewrite At. split; intros e Al Away;
      refine (spill_other parent (fetch c v false) off _ e _ Al (slot_align _ _ _ _ Good)).
    + specialize (Away d). congruence.
    + congruence.
Qed.

Definition installed pm rc parent v dest x cap lw out t :=
  body pm rc parent out t /\ local_bytes parent v t /\ mapped t = mapped v /\
  match dest with
  | General (SelectResult.Pair d) => exists off mid,
      pm_lower pm d = HSlot off /\ slot_ok rc parent v off /\
      read_temp pm out d P = Some (WPtr (mkPtr x cap)) /\
      bytes t = write_at S64 (bytes mid) (at_slot parent off) lw /\ preserved_lowers parent v mid out /\ In (d,P) (pm_temps pm) /\
      outside_data rc parent v mid /\ (forall e, e mod 8 = 0 -> pm_home pm d <> HSlot e -> contents parent mid e = contents parent v e)
  | _ => preserved_lowers parent v t out /\ outside_data rc parent v t /\ SelectLocalKeep.local_words rc pm parent v t end.

Definition copy_lines rc dest exc retok finish :=
  let '(need,cells) := Abi.generic_result (binding_of rc dest) in
  [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] ++ rgeneric_results rc need cells retok ++ [label finish].

(** A caller copies the result in the same way whether the function
    lives in this file or another one. Only the IR step differs. *)
Definition copied pm st v x cap r out := match r with
  | CVoid => out = refresh st v
  | CResult d k => In k [W;L;P;Double] /\ In (d,k) (pm_temps pm) /\
      (forall t, In (d,t) (pm_temps pm) -> t = k) /\ read_temp pm out d k = Some (receive k x cap) /\
      (forall h, ~ occupies pm d k h -> out h = refresh st v h)
  | _ => False end.

Section Copy.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (route : routing a) (c : function_call)
  (ge : genv) (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (result : FileCall.exit_contract) (md : Syntax.module) (start : lconfig)
  (lf : lframe) (x lw : Z) (cap : Values.cap)
  (parent v : machine) (rc : rctx) (pl : plan).
Let sy := Abi.module_symbols md.
Let lo := allocated_layout sy.
Let pm := lo_place lo (lf_fn lf).
Let bind := copied pm (lf_store lf) v x cap.
Let run := run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.
Let failure := [ins "mov" "q" [reg "rdx";reg "rdi"];ins "mov" "l" [imm 8;reg "esi"];
  ins "xor" "l" [reg "edx";reg "edx"];ins0 "call" [plt "filc_cc_rets_check_failure"];ins0 "ud2" []].

Lemma copy_here d k lower :
  stays_on route (rgeneric_slot_copy rc (Cell 0 k (CellValue (Tmp d)) lower)).
Proof.
  destruct lower as [[[n|z|]|]|]; unfold rgeneric_slot_copy,rstore_key,slot_store,with_slot;
    destruct (nm_find _ _); repeat match goal with |- context [slot ?cx ?key] => destruct (slot cx key) end;
    intros i Member u; repeat (destruct Member as [<-|Member]; [apply ordinary_here; discriminate|]); contradiction.
Qed.

Theorem copy_result dest pc exc retok finish :
  let lines := copy_lines rc dest exc retok finish in let last := (pc + List.length lines)%nat in
  unique_labels code = true -> placed_at code pc lines ->
  (forall i, (pc <= i < last)%nat -> cut i = false) ->
  validated md -> In (IFunc (lf_fn lf)) md -> allocated_context sy (lf_fn lf) pl = Some rc ->
  inline_space c -> backed c v -> within c parent -> tls parent = tls (call_machine c) ->
  rc_framed rc = true -> exit_area rc parent v -> body pm rc parent (refresh (lf_store lf) v) v ->
  (forall d k e, In (d,k) (pm_temps pm) -> occupies pm d k (HSlot e) -> slot_ok rc parent v e) ->
  dynamic_home pm rc dest ->
  Z.land (get_reg S8 RAX v) 1 = 0 -> (binding_of rc dest <> CVoid -> 8 <= get_reg S64 RDX v < 2^64) -> wrap S64 x = x -> wrap S64 lw = lw ->
  read_at S64 (bytes v) (tls (call_machine c) + offset false 0) = x ->
  read_at S64 (bytes v) (tls (call_machine c) + offset true 0) = lw ->
  (forall out t, bind (binding_of rc dest) out -> installed pm rc parent v dest x cap lw out t ->
    exists next, open_lreachable OutsideStep ge lo start next /\ run (cut last) next last t) ->
  run (cut pc) start pc v.
Proof.
  intros lines last Unique Here Interior Valid Member Ctx Space Back Bounds TLS Framed Area Body Slots Home Clear Size X LW Data Shadow End.
  assert (Bind : forall h h' d k out, In k [W;L;P;Double] -> In (d,k) (pm_temps pm) ->
    (forall t, In (d,t) (pm_temps pm) -> t = k) -> read_temp pm out d k = Some (receive k x cap) ->
    (forall r, ~ occupies pm d k r -> out r = refresh (lf_store lf) (checked c v h h') r) -> bind (CResult d k) out).
  { intros h h' d k out Kind Temp Only Read Other. repeat split; assumption. }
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
  destruct dest as [[[d|]|d]|[|] d|]; try contradiction.
  2: { refine (discard_result a route c ge lo cut rep result start pc v exc finish Here Interior Clear _).
       intro h. apply (End (refresh (lf_store lf) v)); [reflexivity|].
       split; [exact (flags_body _ _ _ _ _ _ _ Body)|]. split; [unfold local_bytes; reflexivity|]. split; [reflexivity|].
       unfold preserved_lowers,outside_data,SelectLocalKeep.local_words. repeat split; intros; reflexivity. }
  1: set (k := if temp_is_w rc d then W else L); assert (Kind : k = (if temp_is_w rc d then W else L) \/ (k = Double /\ temp_is_w rc d = false)) by now left.
  1: assert (Dest : data_home pm rc parent v d /\ In (d,k) (pm_temps pm)).
    { destruct Home as [(r & Dest & H & Class)|(e & Dest & At & H & Class)]; split; try assumption.
      - left. now exists r.
      - right. exists e. exact (conj Dest (conj At (conj H (Slots d k e Class (or_introl (eq_sym H)))))). }
  3: destruct Home as (Class & Wide & Place); set (k := Double);
       assert (Kind : k = (if temp_is_w rc d then W else L) \/ (k = Double /\ temp_is_w rc d = false)) by (now right);
       assert (Dest : data_home pm rc parent v d /\ In (d,k) (pm_temps pm)).
  3: { split; [|exact Class]. destruct (nm_find d (rc_reg rc)) as [r|] eqn:R.
         - left. now exists r.
         - destruct Place as (e & At & H). right. exists e. exact (conj R (conj At (conj H (Slots d k e Class (or_introl (eq_sym H)))))). }
  3: clear Class.
  1,3: (destruct Dest as [Dest Class];
    set (cell := Cell 0 k (CellValue (Tmp d)) None);
    assert (Shape : lines = ([ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] ++ slot_load (rc_cx rc) KThread "rsi" ++
      ins "cmp" "q" [imm 8;reg "rdx"] :: ins0 "jae" [sym retok] :: failure ++ [label retok]) ++
      (rgeneric_slot_copy rc cell ++ [label finish])) by
      (unfold lines,copy_lines,cell,k; cbn [binding_of lane_class SelectResult.result_binding destination_result]; destruct (temp_is_w rc d);
        unfold rgeneric_results,Abi.generic_result; cbn [Abi.result_tos Abi.indexed map fst snd flat_map]; rewrite app_nil_r, <- !app_assoc; reflexivity);
    unfold last in *; rewrite Shape in Here,Interior,End;
    refine (take_result a route c ge lo cut rep result start pc rc parent v exc retok failure (rgeneric_slot_copy rc cell) finish (copy_here _ _ _) ltac:(discriminate) Unique Here Interior Framed Area Bounds Frame TLS Clear (Size ltac:(discriminate)) _);
    intros h h'; set (z := checked c v h h');
    destruct (Move h h' d Dest) as [Home' Spill];
    exists (save_data c rc parent d z); split;
    [exact (copy_cell a c lo start rc parent d z k None Space Back Bounds (Base h h') (proj1 Frame) Spill ltac:(discriminate))|];
    destruct (bind_scalar c sy lf x cap parent z rc pl bind (Bind h h') Ctx (checked_body _ _ _ _ _ _ _ _ Body) Data Only d k Kind Home' Class)
        as (out & Step & State & Local & Map & Writes); apply (End out); [exact Step|];
    destruct (data_only c pm rc parent d z Home') as [Payload Other];
    refine (conj State (conj Local (conj Map (conj Writes (conj Payload _)))));
    intros e Good Away _; apply Other; [exact (slot_align _ _ _ _ Good)|];
    intro E; exact (Away d k Class (or_introl (eq_sym E)))).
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
    { unfold lines,copy_lines,binding_of,SelectResult.result_binding,destination_result,cell,rgeneric_results,Abi.generic_result.
      cbn [Abi.result_tos Abi.indexed map fst snd flat_map]. rewrite app_nil_r, <- !app_assoc. reflexivity. }
    unfold last in *. rewrite Shape in Here,Interior,End.
    refine (take_result a route c ge lo cut rep result start pc rc parent v exc retok failure (rgeneric_slot_copy rc cell) finish (copy_here _ _ _) ltac:(discriminate) Unique Here Interior Framed Area Bounds Frame TLS Clear (Size ltac:(discriminate)) _).
    intros h h'. set (z := checked c v h h'). set (mid := save_data c rc parent d z).
    destruct (Move h h' d Dest) as [Home' Spill].
    assert (Good' : slot_ok rc parent z off) by (destruct Good; constructor; assumption).
    exists (save_lower c parent off mid). split.
    + refine (copy_cell a c lo start rc parent d z P (Some off) Space Back Bounds (Base h h') (proj1 Frame) Spill _).
      intros e E. inversion E; subst. auto.
    + destruct (copy_data a c lo start rc parent d z Space Back Bounds (Base h h') (proj1 Frame) Spill)
        as (_ & _ & _ & _ & Same).
      assert (Read : read_at S64 (bytes mid) (tls (call_machine c) + offset true 0) = lw) by (rewrite <- Shadow; exact Same).
      destruct (bind_pair c sy lf x cap parent z rc pl bind (Bind h h') Ctx (checked_body _ _ _ _ _ _ _ _ Body) Data Only d off lw Home' Class Wide Low Ne Good' X Read)
        as (out & Step & Result & State & Local & Map & Keeps).
      apply (End out); [exact Step|].
      split; [exact State|]. split; [exact Local|]. split; [exact Map|]. exists off,mid.
      split; [exact Low|]. split; [exact Good|]. split; [exact Result|]. split; [|exact (conj Keeps (conj Class (data_only c pm rc parent d z Home')))].
      unfold save_lower,fetch. rewrite bytes_set_bytes,get_set_reg_same by easy. now rewrite Read,LW.
Qed.
End Copy.

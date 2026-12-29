(** An arithmetic instruction may read a temporary from a spill slot
    and reuse that slot for its result. The proof checks each access
    against the frame before it changes the located store. None of the
    moves changes a retained [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines Amd64EmitStack Amd64EmitIntegerLoad Amd64File
  Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectFragment SelectMoves
  SelectDriver SelectInv SelectLet SelectCompare SelectALU Fuse Amd64Compiled Amd64EmitEffective.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Execution.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

(** A register move or a reload can precede the arithmetic. The
    located machine waits until the last instruction, which may be
    the store that spills the result. *)
Fixpoint trace (lines : list line) u (post : machine -> Prop) : Prop :=
  match lines with
  | [] => post u
  | (Ins _ _ _ as line)::tail => permitted FileCall.owned a lo c l u line /\
      forall h pc, exists v, file_step a h pc line u = Some (Go (S pc),v) /\ trace tail v post
  | _ => False end.

Lemma trace_app prefix tail u post mid : trace prefix u mid ->
  (forall v, mid v -> trace tail v post) -> trace (prefix ++ tail) u post.
Proof.
  revert u. induction prefix as [|[| |op suf args|] rest IH]; intros u Run End; try contradiction.
  - now apply End.
  - destruct Run as [Safe Step]. split; [exact Safe|]. intros h pc.
    destruct (Step h pc) as (v & Next & More). exists v. split; [exact Next|now apply IH].
Qed.

Lemma trace_move lines u v post : moves a c lo l u lines v -> post v -> trace lines u post.
Proof.
  intros (op & suf & args & -> & Safe & Next) Done. split; [exact Safe|].
  intros h pc. exists v. split; [apply Next|exact Done].
Qed.

Lemma trace_register lines u post : sequence a lines u post -> trace lines u post.
Proof.
  revert u. induction lines as [|[| |op suf args|] rest IH]; intros u Run; try contradiction; [exact Run|].
  destruct Run as (_ & effect & [Safe Step] & More). split; [apply Safe|].
  intros h pc. exists (effect h u). split; [apply Step|now apply IH].
Qed.

Lemma trace_fragment ge pc lines u post end_at : lines <> [] -> trace lines u post ->
  (forall v, post v -> exists next, lreachable ge lo l next /\ end_at None next v) ->
  fragment a c ge lo end_at lines pc l u.
Proof.
  revert pc u. induction lines as [|[| |op suf args|] tail IH]; try contradiction.
  intros pc u _ [Safe Step] End. split; [exact Safe|]. intro h.
  destruct (Step h pc) as (v & Next & More). rewrite Next. destruct tail as [|head tail].
  - destruct (End v More) as (next & Path & Done). exists next. split; [exact Path|]. now left.
  - exists l. split; [apply rt_refl|]. left. split; [reflexivity|now apply IH].
Qed.

Lemma read_slot rc entry off half full low r u : slot_access rc c entry (lc_mem l) u off (width half) Read ->
  spells full r -> register low = Some (S32,r) ->
  moves a c lo l u [ins "mov" (class_suffix half) [Layout.mem (-off) "rbp";reg (if half then low else full)]]
    (set_reg (width half) r (read_at (width half) (bytes u) (get_reg S64 RBP u - off)) u).
Proof.
  intros ([_ Slot] & _ & Addr & Access & Own) Full Low. pose proof (slot_disp _ _ _ _ Slot) as Fit.
  eapply decoded_move with (i:=ILoad (width half) (mkAddress RBP (-off)) r); [auto| | |].
  - destruct half; [now apply decode_stack_read32|now apply decode_stack_load].
  - intros p n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. exact Own.
  - intro h. cbn [Amd64Step.step]. now rewrite Addr,Access.
Qed.

Lemma store_result rc entry off u : slot_access rc c entry (lc_mem l) u off S64 Write ->
  moves a c lo l u [ins "mov" "q" [reg "rax";Layout.mem (-off) "rbp"]]
    (set_bytes (write_at S64 (bytes u) (get_reg S64 RBP u - off) (get_reg S64 RAX u)) u).
Proof.
  intros ([_ Slot] & _ & Addr & Access & Own).
  eapply decoded_move; [auto|exact (decode_stack_store _ "rax" RAX (slot_disp _ _ _ _ Slot) eq_refl)| |].
  - intros p n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. exact Own.
  - intro h. cbn [Amd64Step.step]. now rewrite Addr,Access.
Qed.
End Execution.

Definition target_reg (dst : option hreg) := match dst with Some r => home_register r | None => RAX end.
Definition target_full (dst : option hreg) := match dst with Some r => hreg64 r | None => "rax" end.
Definition target_low (dst : option hreg) := match dst with Some r => hreg32 r | None => "eax" end.
Definition write_back rc d (dst : option hreg) := match dst with
  | Some _ => [] | None => slot_store (rc_cx rc) "rax" (KTmp d) end.

Lemma preserve_body pm rc s st u v : unchanged u v RAX -> body pm rc s st u -> body pm rc s st v.
Proof.
  intros (Bytes & _ & Other) [Homes (BP & SP & TP & Saved & Words)]. constructor.
  - intros n k h Member At. specialize (Homes n k h Member At). destruct h as [r| |]; try exact Homes.
    + rewrite Other; [exact Homes|unfold observed; eauto|destruct r; discriminate].
    + unfold contents. now rewrite Bytes.
  - unfold frame,stack. rewrite (Other RBP), (Other RSP) by (unfold observed; auto; discriminate).
    split; [exact BP|]. split; [exact SP|]. split; [exact TP|]. split.
    + intros r CS Miss. rewrite Other; [now apply Saved|unfold observed; eauto|destruct r; discriminate].
    + now rewrite Bytes.
Qed.

(** A result in RAX still needs its final store. The arithmetic has
    preserved the base pointer, so the store uses the same address
    that the frame certificate authorized at the start. *)
Lemma finish_trace md c entry {rt code} (a : addresses rt code) ge pl rc f st locals cs b locs rest j m fuel d k o args u x lines :
  let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
  let i := Let d k o args in let l := cursor f st locals cs b (i::locs ++ rest) j m fuel in
  let dst := nm_find d (rc_reg rc) in
  prepared_insts locs = [] -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  ((k = W \/ k = L) \/ ((k = Single \/ k = Double) /\ dst = None)) ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  integer_destination pm rc c entry m u d -> wrap (integer_size k) x = x ->
  inst_step ge (frame_of lo (lc_frame l)) m i = Some (IContinue (put d (WInt x) (view pm st)) locals m) ->
  lines <> [] -> trace a c lo l lines u (delivered u (target_reg dst) x) ->
  private_impl md c entry a ge lo (lines ++ write_back rc d dst) l u (after_let f locals cs b rest j m fuel).
Proof.
  intros sy lo pm i l dst Skip P C K M U Home Range Eval Nonempty Run _ Rep post.
  unfold integer_destination in Home. fold dst in Home. destruct lines as [|head tail]; [contradiction|].
  intros pc _. destruct dst as [r|].
  - destruct K as [K|[_ Bad]]; [|discriminate]. cbn [write_back]. rewrite app_nil_r. destruct Home as [Place Saved].
    eapply trace_fragment; [exact Nonempty|exact Run|]. intros v Done.
    destruct (write_result md entry ge f pl rc st locals cs b locs rest j m fuel d k o args u u r x
      Skip P C K M U Place Saved Rep eq_refl eq_refl (fun _ B => B) Range Eval)
      as (next & Path & [End State] & Mem & Callers & Roots & _ & Fn & _).
    exists next. split; [exact Path|]. split.
    + split; [exact End|]. eapply replace_machine; [exact Done| |exact State].
      rewrite <- (proj2 Done). apply wrap_wrap.
    + destruct Done as [[Bytes [Map _]] _]. split; [exact Mem|]. split; [exact Callers|].
      split; [exact Roots|]. split; [exact Map|]. split; [exact Fn|intros p _; exact (f_equal (fun b => b p) Bytes)].
  - destruct Home as (off & Slot & Place & Access). unfold write_back,slot_store,with_slot. rewrite Slot.
    eapply trace_fragment with (post:=fun w => exists next, lreachable ge lo l next /\ post None next w);
      [discriminate| |auto].
    eapply trace_app; [exact Run|]. intros v [Keep Value]. destruct Keep as (Bytes & Map & Other).
    assert (BP : get_reg S64 RBP v = get_reg S64 RBP u) by (apply Other; [now left|discriminate]).
    pose proof (store_result a c lo l rc entry off v (slot_access_after rc c entry m u v off S64 Write Access Bytes Map BP)) as Store.
    cbn [target_reg] in Value. rewrite BP,Value in Store. eapply trace_move; [exact Store|].
    exact (write_slot_result md c entry ge f pl rc st locals cs b locs rest j m fuel d k o args u v off x
      Skip P C ltac:(unfold scalar_class; tauto) M U Place Access Rep Bytes Map
      (fun s => preserve_body _ _ s _ _ _ (conj Bytes (conj Map Other))) Range Eval).
Qed.

(** A word operand may come from a long temporary. We read exactly
    the requested width even when the emitter omits a redundant move. *)
Inductive input := FromReg (r : hreg) | FromSlot (off : Z) | Literal (n : Z).
Definition locate rc arg := match arg with
  | Tmp n => match nm_find n (rc_reg rc) with
    | Some r => Some (FromReg r) | None => option_map FromSlot (slot (rc_cx rc) (KTmp n)) end
  | Const n => Some (Literal n) | Global _ => None end.
Definition read_input z src u := match src with
  | FromReg r => get_reg z (home_register r) u
  | FromSlot off => read_at z (bytes u) (get_reg S64 RBP u - off)
  | Literal n => wrap z n end.
Definition allowed rc c m u z src := match src with
  | FromSlot off => exists entry, slot_access rc c entry m u off z Read | _ => True end.

Lemma input_range z src u : wrap z (read_input z src u) = read_input z src u.
Proof. destruct src; [apply wrap_wrap|apply wrap_small,read_at_range|apply wrap_wrap]. Qed.

Lemma scalar_operand rc arg src ge pm st c entry m u k : scalar_class k -> locate rc arg = Some src ->
  (forall n, arg = Tmp n -> has_location rc n = true -> integer_input ge pm rc c entry m st u n k) ->
  allowed rc c m u (integer_size k) src /\ value_x ge (view pm st) k arg =
    Some (WInt (read_input (integer_size k) src u)).
Proof.
  intro K. unfold locate. destruct arg as [n|i|]; try discriminate; intros Eq Input.
  - specialize (Input n eq_refl). unfold has_location,integer_input in Input.
    destruct (nm_find n _) as [r|]; [injection Eq as <-; split; [exact I|exact (Input eq_refl)]|].
    destruct (slot _ _) as [off|]; try discriminate. injection Eq as <-.
    destruct (Input eq_refl) as (addr & E & _ & Access & Value). injection E as <-. split; [now exists entry|exact Value].
  - injection Eq as <-. split; [easy|destruct K as [[->| ->]|[->| ->]]; reflexivity].
Qed.

Lemma operand_value rc arg src ge pm st c entry m u half : locate rc arg = Some src ->
  (forall n, arg = Tmp n -> has_location rc n = true -> integer_input ge pm rc c entry m st u n (int_class half)) ->
  allowed rc c m u (width half) src /\ value_x ge (view pm st) (int_class half) arg =
    Some (WInt (read_input (width half) src u)).
Proof.
  replace (width half) with (integer_size (int_class half)) by (destruct half; reflexivity).
  apply scalar_operand. left. destruct half; auto.
Qed.

Definition loaded z u r x v := unchanged u v r /\ get_reg z r v = x /\
  forall q, q <> r -> get_reg z q v = get_reg z q u.

Lemma load_first {rt code} (a : addresses rt code) c lo l rc arg src half dst u :
  locate rc arg = Some src -> allowed rc c (lc_mem l) u (width half) src ->
  trace a c lo l (rload_into rc arg half (target_full dst) (target_low dst)) u
    (loaded (width half) u (target_reg dst) (read_input (width half) src u)).
Proof.
  intros E Access. set (r := target_reg dst). set (z := width half).
  assert (Full : spells (target_full dst) r) by (unfold r; destruct dst as [q|]; [destruct q|]; reflexivity).
  assert (Low : register (target_low dst) = Some (S32,r)) by (unfold r; destruct dst as [q|]; [destruct q|]; reflexivity).
  assert (WriteReg : forall x, wrap z x = x -> loaded z u r x (set_reg z r x u)).
  { intros x Small. split.
    - split; [reflexivity|]. split; [reflexivity|]. intros. now apply get_set_reg_other.
    - split; [now rewrite get_set_reg_same by easy|intros; now apply get_set_reg_other]. }
  unfold locate in E. destruct arg as [n|i|]; try discriminate.
  - unfold rload_into. destruct (nm_find n _) as [q|] eqn:Q.
    + injection E as <-. destruct (String.eqb _ _ && _) eqn:Same.
      * apply andb_true_iff in Same as [Same _]. assert (home_register q = r) as Eq by
          (unfold r; destruct dst as [p|]; [destruct p,q|destruct q]; discriminate || reflexivity).
        cbn [trace read_input]. rewrite Eq. unfold loaded,unchanged. auto.
      * eapply trace_move; [|apply WriteReg; apply input_range].
        eapply decoded_move with (i:=IMov z (SReg (home_register q)) r); [auto| |intros; discriminate|reflexivity].
        pose proof (allocated_spelling q half) as Src. unfold spells in Full. unfold z.
        destruct half; unfold hreg_at,alu_size in Src; lazy -[register hreg32 hreg64 target_full target_low home_register r];
          now rewrite Src,?Full,?Low.
    + unfold with_slot. destruct (slot _ _) as [off|]; try discriminate. injection E as <-.
      destruct Access as [entry Access]. eapply trace_move; [exact (read_slot a c lo l rc entry off half _ _ r u Access Full Low)|].
      apply WriteReg. apply wrap_small,read_at_range.
  - injection E as <-. eapply trace_move; [exact (constant a c lo l u i half _ _ r Full Low)|].
    rewrite <- zero_upper. apply WriteReg. apply wrap_wrap.
Qed.

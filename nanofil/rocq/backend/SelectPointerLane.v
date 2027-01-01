(** A pointer and a floating-point value use separate registers even
    when they share a return instruction. The pointer occupies RDX and
    RCX. The floating-point value passes through RAX on its way to XMM0.
    Both orders must preserve the pointer's [[lower]] through the return. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AllocatedHome
  Amd64Xmm Amd64File Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectCopy SelectMoves SelectReturn
  SelectFootprint SelectNumericReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition order {A : Type} (front : bool) (p y : A) := if front then [p;y] else [y;p].
Definition kind (half : bool) := if half then Single else Double.
Definition pointer rc src := rload rc src L "d" ++ rlower_load rc src "rcx".
Definition loaded x lw u := set_reg S64 RCX lw (set_reg S64 RDX (wrap S64 x) u).
Definition final_state (front : bool) k x lw y u :=
  if front then put k y false false (loaded x lw u) else loaded x lw (put k y false false u).

Lemma emitted rc b front half src z :
  let k := kind half in let fp := lines rc k z false false in let ptr := pointer rc src in
  let exit := rframe_pop rc ++ rsuccess rc Registers in
  rejump_lines rc b None (EJumpPlain (PReturnTyped (order front P k) (order front src z))) =
  if front then ptr ++ (fp ++ exit) else fp ++ (ptr ++ exit).
Proof.
  destruct front,half; lazy -[rev' rev_append rload rlower_load to_xmm app rframe_pop rsuccess];
    unfold rev'; rewrite !rev_append_rev, !app_nil_r, !rev_app_distr, !rev_involutive, <- !app_assoc; reflexivity.
Qed.

Lemma pointer_after rc s u src x lw half y : pair_input rc s u src x lw ->
  pair_input rc s (put (kind half) y false false u) src x lw.
Proof.
  destruct src as [n| |]; try exact (fun H => H). intros [Address Lower]. split.
  - destruct (nm_find n _) as [r|]; [destruct half,r; exact Address|destruct half; exact Address].
  - destruct half; exact Lower.
Qed.

Lemma number_after rc s u e z half x lw y : input_word half rc s u e z y ->
  input_word half rc s (loaded x lw u) e z y.
Proof.
  destruct z as [n| |]; try exact (fun H => H). intros [Value Loc]. split; [exact Value|].
  destruct (nm_find n _) as [r|]; [destruct r; exact Loc|].
  destruct Loc as (off & Slot & Ok & ->). exists off. split; [exact Slot|]. split; [destruct Ok; constructor; assumption|reflexivity].
Qed.

Lemma pointer_frame rc s u x lw : frame rc s u -> frame rc s (loaded x lw u).
Proof.
  intros (BP & SP & TP & Regs & Words). split; [exact BP|]. split; [exact SP|]. split; [exact TP|].
  split; [|exact Words]. intros r CS Miss. specialize (Regs r CS Miss). destruct r; exact Regs.
Qed.

Lemma result_words front half x lw y u :
  let v := final_state front (kind half) x lw y u in
  wrap S64 lw = lw -> get_reg S64 RDX v = wrap S64 x /\ get_reg S64 RCX v = lw /\
    wrap (width half) (xmm_bits v XMM0) = bits (kind half) y.
Proof.
  intros v Wide. unfold v,final_state,loaded. destruct front,half; cbn [kind put xmm_step]; unfold get_reg,bits,short;
    cbn [set_reg regs set_xmm xmm_bits width class_eqb gpr_eqb gpr_index Z.eqb Pos.eqb merge_reg];
    repeat split; destruct (xmm_eq XMM0 XMM0); try contradiction;
    repeat rewrite wrap_narrower by (cbn; lia); reflexivity || exact Wide.
Qed.

Section Return.
Context {functions : FileCall.table} {result : FileCall.exit_contract}
  (md : Syntax.module) (c : function_call) {rt code} (a : addresses rt code)
  (ge : genv) (lo : layout) (rc : rctx) (f : func) (st : store) (locals : list (name * option oid))
  (b : name) (m : Memory.mem) (fuel : Z) (u : machine).
Let s := call_machine c.
Let e := view (lo_place lo f) st.

Lemma move_pointer post first last pc src x lw t tail : exit_area rc s t -> frame rc s t ->
  pair_input rc s t src x lw -> lreachable ge lo first last ->
  (forall next, fragment result a c ge lo post tail next last (loaded x lw t)) ->
  fragment result a c ge lo post (pointer rc src ++ tail) pc first t.
Proof.
  intros Area Frame Input Path End.
  destruct (pair_loads a c lo rc t first src x lw Area (proj1 Frame) Input)
    as [(op & suf & args & Load & Safe & Step) (op' & suf' & args' & Lower & Safe' & Step')].
  unfold pointer. rewrite Load,Lower. split; [exact Safe|]. intro h. rewrite Step. exists first.
  split; [apply rt_refl|]. left. split; [reflexivity|]. split; [exact Safe'|]. intro h'. rewrite Step'.
  exists last. split; [exact Path|]. left. split; [reflexivity|apply End].
Qed.

Context (Area : exit_area rc s u) (Frame : frame rc s u) (Entry : call_function c = f)
  (External : returns_outside a c) (K : SelectFootprint.tracked) (ro : oid -> bool) (arrays : oid -> Z)
  (Heap : private_heap s K m ro arrays u).

(** The IR reads both operands before the frame disappears. The machine
    can load them one at a time because neither writes an operand home. *)
Lemma pointer_lane prefix front half src z x lw cap y :
  let k := kind half in let j := JRets (order front src z) in
  let first := at_inst f st locals [] b prefix j m fuel in let last := at_inst f st locals [] b [] j m fuel in
  let p := mkPtr (wrap S64 x) cap in let o := Rets (order front (WPtr p) (WInt (bits k y))) in
  (exists m', invalidate_locals locals m = Some m') -> fn_ret f = RTuple (order front P k) ->
  pair_input rc s u src x lw -> value_x ge e P src = Some (WPtr p) -> wrap S64 lw = lw ->
  input_word (short k) rc s u e z y -> lreachable ge lo first last ->
  (forall v, private_change s u v -> lower_on K m ro v lw cap) ->
  (match cap with Fn n => functions n = Some lw | OpaqueFn b => lw = b | Special _ i => lw = Values.addr i | _ => True end) ->
  reports functions result ge lo c last u K ro o lw ->
  implements result md c a ge lo (rejump_lines rc b None (EJumpPlain (PReturnTyped (order front P k) (order front src z))))
    first u (fun _ _ => False).
Proof.
  intros k j first last p o [after Free] Sig Pair Value Wide Number Path Root Pin Report _ _ post.
  assert (N : numeric k = true) by (destruct half; reflexivity).
  set (t := final_state front k x lw y u).
  destruct (result_words front half x lw y u Wide) as (Addr & Low & Lane). fold k t in Addr,Low,Lane.
  assert (End : forall pc, fragment result a c ge lo post (rframe_pop rc ++ rsuccess rc Registers) pc last t).
  { intro pc. refine (epilogue (functions:=functions) a c ge lo post last rc t _ pc last o K ro arrays External _
      (rt_refl _ _ _) _ _ I _ _ _).
    - destruct Area. destruct front,half; constructor; assumption.
    - destruct front; [apply intact,pointer_frame|apply pointer_frame,intact]; exact Frame.
    - exists st. split; [apply loses_same|].
      change (Semantics.step ge (mkConfig (Semantics.mkFrame f e locals None (Exec b [] j)) [] m fuel) = Done o).
      pose proof (read_number _ _ _ ge _ _ _ _ N Number) as Float.
      destruct front; cbn -[value_x e] in Value,Float |- *; rewrite Sig; cbn -[value_x e]; rewrite Value,Float;
        unfold return_step; cbn -[invalidate_locals]; now rewrite Free.
    - destruct front,half; exact Heap.
    - intros v Change Flag D C X. rewrite Entry,Sig. rewrite Addr in D. rewrite Low in C.
      assert (Lw : lower_on K m ro v lw cap) by (apply Root; destruct front,half; exact Change).
      destruct front,half; cbn [o order k kind p FileCall.registers]; unfold FileCall.pointer_lane;
        rewrite D,C,X; repeat split; try reflexivity; assumption.
    - rewrite Low. destruct front; exact Pin.
    - rewrite Low. intros v Final Exit M Same. apply Report; try assumption; destruct front,half; assumption. }
  unfold k. rewrite emitted. fold k.
  assert (Run : forall pc, fragment result a c ge lo post
    (if front then pointer rc src ++ (lines rc k z false false ++ (rframe_pop rc ++ rsuccess rc Registers))
     else lines rc k z false false ++ (pointer rc src ++ (rframe_pop rc ++ rsuccess rc Registers))) pc first u).
  { intro pc. destruct front.
    - refine (move_pointer post first first pc src x lw u _ Area Frame Pair (rt_refl _ _ _) _).
      intro next. exact (move_number c a ge lo rc f st post first last next k z y false false _ _ N
        (number_after _ _ _ _ _ _ x lw _ Number) (proj1 Frame) Path End).
    - refine (move_number c a ge lo rc f st post first first pc k z y false false u _ N Number (proj1 Frame) (rt_refl _ _ _) _).
      intro next. refine (move_pointer post first last next src x lw _ _ _ (intact _ _ _ _ _ _ _ Frame)
        (pointer_after _ _ _ _ _ _ half y Pair) Path End). destruct Area. destruct half; constructor; assumption. }
  cbn zeta. match goal with |- match ?ls with _ => _ end => destruct ls eqn:Lines end.
  - destruct front; apply app_eq_nil in Lines as [_ Lines]; apply app_eq_nil in Lines as [_ Lines];
      apply app_eq_nil in Lines as [_ Lines]; discriminate.
  - intros pc _. exact (Run pc).
Qed.
End Return.

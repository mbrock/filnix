(** A function that returns two numbers assigns each to the next free
    register of its kind. A double followed by a long uses XMM0 and
    RDX. Two doubles use XMM0 and XMM1. Neither move changes a home
    that the second operand might read. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AllocatedHome
  Amd64Xmm Amd64File Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectCopy SelectMoves SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition numeric k := match k with L | Single | Double => true | _ => false end.
Definition short k := class_eqb k Single.
Definition bits k x := wrap (width (short k)) x.

Definition lines rc k src (g lane : bool) := match k with
  | L => rload rc src L (if g then "c" else "d")
  | _ => rload rc src k "a" ++ to_xmm k "a" (if lane then "xmm1" else "xmm0") end.

Definition put k x (g lane : bool) u := match k with
  | L => set_reg S64 (if g then RCX else RDX) (bits k x) u
  | _ => xmm_step (ToXmm (width (short k)) RAX (if lane then XMM1 else XMM0))
           (set_reg S64 RAX (bits k x) u) end.

(** The emitter builds the moves in reverse order. The final reversal
    restores both the operand order and the load before each transfer. *)
Lemma emitted rc b k h v z : numeric k = true -> numeric h = true ->
  rejump_lines rc b None (EJumpPlain (PReturnTyped [k;h] [v;z])) =
  lines rc k v false false ++ (lines rc h z (class_eqb k L) (negb (class_eqb k L)) ++
    (rframe_pop rc ++ rsuccess rc Registers)).
Proof.
  destruct k,h; try discriminate; intros;
    lazy -[rev' rev_append rload to_xmm app rframe_pop rsuccess];
    unfold rev'; rewrite !rev_append_rev, !app_nil_r, !rev_app_distr, !rev_involutive, <- !app_assoc; reflexivity.
Qed.

Lemma read_number rc s u ge e src x k : numeric k = true -> input_word (short k) rc s u e src x ->
  value_x ge e k src = Some (WInt (bits k x)).
Proof.
  intros Kind Input. pose proof (input_value _ _ _ ge _ _ _ _ Input) as Read. unfold value_x in *.
  destruct src as [n| |]; [destruct (lookup n e) as [[i| |]|]| |contradiction]; destruct k; discriminate || exact Read.
Qed.

Lemma still_readable rc s u e src y half k x : numeric k = true -> input_word half rc s u e src y ->
  input_word half rc s (put k x false false u) e src y.
Proof.
  intros Kind Input. destruct src as [n| |]; [|exact Input|exact Input].
  destruct Input as [Value Loc]. split; [exact Value|].
  destruct (nm_find n _) as [r|]; [destruct r,k; discriminate || exact Loc|].
  destruct Loc as (off & Slot & Ok & ->). exists off. split; [exact Slot|].
  destruct k; try discriminate; (split; [destruct Ok; constructor; assumption|reflexivity]).
Qed.

Lemma intact rc s t k x g lane : frame rc s t -> frame rc s (put k x g lane t).
Proof.
  intros (BP & SP & TP & Regs & Words). destruct k,g;
    (split; [exact BP|]; split; [exact SP|]; split; [exact TP|]; split; [|exact Words]);
    intros r CS Miss; specialize (Regs r CS Miss); destruct r; exact Regs.
Qed.

Definition both k h x y u := put h y (class_eqb k L) (negb (class_eqb k L)) (put k x false false u).

Lemma delivered K ro m pc k h x y u t : numeric k = true -> numeric h = true ->
  get_reg S64 RAX t = 0 -> get_reg S64 RDX t = get_reg S64 RDX (both k h x y u) ->
  get_reg S64 RCX t = get_reg S64 RCX (both k h x y u) -> xmm_bits t = xmm_bits (both k h x y u) ->
  FileCall.registers K ro m (RTuple [k;h]) pc t (Rets [WInt (bits k x); WInt (bits h y)]).
Proof.
  intros A B Flag D C X. destruct k,h; try discriminate;
    (split; [exact Flag|]); cbn [FileCall.numeric_word]; rewrite ?D,?C,?X;
    unfold both; cbn [put class_eqb negb xmm_step]; unfold bits,short,get_reg;
    cbn [set_reg regs set_xmm xmm_bits width class_eqb gpr_eqb gpr_index Z.eqb Pos.eqb merge_reg]; split;
    repeat match goal with |- context [if xmm_eq ?a ?b then _ else _] => destruct (xmm_eq a b); try congruence end;
    repeat rewrite wrap_narrower by (cbn; lia); reflexivity.
Qed.

Section Return.
Context {functions : FileCall.table} {result : FileCall.exit_contract}
  (md : Syntax.module) (c : function_call) {rt code} (a : addresses rt code)
  (ge : genv) (lo : layout) (rc : rctx) (f : func) (st : store) (locals : list (name * option oid))
  (b : name) (m : Memory.mem) (fuel : Z) (u : machine).
Let s := call_machine c.
Let e := view (lo_place lo f) st.

Lemma move_number post first last pc k src x g lane t tail : numeric k = true ->
  input_word (short k) rc s t e src x -> get_reg S64 RBP t = stack s - 8 ->
  lreachable ge lo first last ->
  (forall next, fragment result a c ge lo post tail next last (put k x g lane t)) ->
  fragment result a c ge lo post (lines rc k src g lane ++ tail) pc first t.
Proof.
  intros Kind Input BP Path End.
  destruct k; try discriminate.
  { destruct (return_load a c lo first rc t e src x false (if g then "c" else "d") (if g then RCX else RDX)
      ltac:(destruct g; auto) Input BP) as (op & suf & args & Load & Safe & Step).
    cbn [lines]. rewrite Load. split; [exact Safe|]. intro h. rewrite Step. exists last.
    split; [exact Path|]. left. split; [reflexivity|apply End]. }
  all: match goal with Input : input_word (short ?k) _ _ _ _ _ _ |- _ =>
    destruct (return_load a c lo first rc t e src x (short k) "a" RAX (or_intror (or_intror (conj eq_refl eq_refl))) Input BP)
      as (op & suf & args & Load & Safe & Step);
    change (rload rc src k "a" = [Ins op suf args]) in Load;
    set (line := ins0 (Layout.xmm_move k) [reg (reg_name "a" (short k));reg (if lane then "xmm1" else "xmm0")]);
    assert (Decode : file_decode code line = Some (Extra (Scalar (ToXmm (width (short k)) RAX (if lane then XMM1 else XMM0)))))
      by (destruct lane; reflexivity);
    cbn [lines]; rewrite Load; split; [exact Safe|]; intro h; rewrite Step; exists first;
    split; [apply rt_refl|]; left; split; [reflexivity|]; split;
    [eexists; split; [exact Decode|intros; discriminate]|intro h'; rewrite (proj1 (scalar_progress a h' (S pc) _ _ _ Decode));
      exists last; split; [exact Path|]; left; split; [reflexivity|apply End]]
  end.
Qed.

Context (Area : exit_area rc s u) (Frame : frame rc s u) (Entry : call_function c = f)
  (External : returns_outside a c) (K : SelectFootprint.tracked) (ro : oid -> bool) (arrays : oid -> Z)
  (Heap : private_heap s K m ro arrays u).

Lemma numbers prefix k h v z x y :
  let j := JRets [v;z] in let first := at_inst f st locals [] b prefix j m fuel in
  let last := at_inst f st locals [] b [] j m fuel in
  (exists m', invalidate_locals locals m = Some m') -> numeric k = true -> numeric h = true ->
  fn_ret f = RTuple [k;h] -> input_word (short k) rc s u e v x -> input_word (short h) rc s u e z y ->
  lreachable ge lo first last ->
  reports functions result ge lo c last u K ro (Rets [WInt (bits k x);WInt (bits h y)]) 0 ->
  implements result md c a ge lo (rejump_lines rc b None (EJumpPlain (PReturnTyped [k;h] [v;z])))
    first u (fun _ _ => False).
Proof.
  intros j first last [after Free] A B Sig Left Right Path Report _ _ post. rewrite emitted by assumption.
  destruct (lines rc k v false false) eqn:Head.
  { destruct k; try discriminate; cbn [lines] in Head; unfold rload,with_slot,load_const_reg in Head;
      repeat match goal with Head : context [match ?t with _ => _ end] |- _ => destruct t end; discriminate. }
  intros pc Here. rewrite <- Head.
  refine (move_number post first first pc k v x false false u _ A Left (proj1 Frame) (rt_refl _ _ _) _).
  intro next. refine (move_number post first last next h z y _ _ _ _ B
    (still_readable _ _ _ _ _ _ _ _ _ A Right) (proj1 (intact _ _ _ _ _ _ _ Frame)) Path _).
  intro endpc. set (t := both k h x y u).
  refine (epilogue (functions:=functions) a c ge lo post last rc t _ endpc last
    (Rets [WInt (bits k x);WInt (bits h y)]) K ro arrays External (intact _ _ _ _ _ _ _ (intact _ _ _ _ _ _ _ Frame))
    (rt_refl _ _ _) _ _ I _ I _).
  - destruct Area. destruct k,h; try discriminate; constructor; assumption.
  - exists st. split; [apply loses_same|].
    change (Semantics.step ge (mkConfig (Semantics.mkFrame f e locals None (Exec b [] j)) [] m fuel) =
      Done (Rets [WInt (bits k x); WInt (bits h y)])).
    pose proof (read_number _ _ _ ge _ _ _ _ A Left) as V. pose proof (read_number _ _ _ ge _ _ _ _ B Right) as Z0.
    cbn -[value_x e] in V,Z0 |- *. rewrite Sig. cbn -[value_x e]. rewrite V,Z0.
    unfold return_step. cbn -[invalidate_locals]. now rewrite Free.
  - destruct k,h; discriminate || exact Heap.
  - intros r _ Flag D C X. rewrite Entry,Sig. exact (delivered _ _ _ _ k h x y u r A B Flag D C X).
  - intros r Final Exit M Same. apply Report; try assumption; destruct k,h; discriminate || assumption.
Qed.
End Return.

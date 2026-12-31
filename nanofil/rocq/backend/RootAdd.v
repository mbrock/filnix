(** The [[fast-generic-convention|adapter]] keeps the public heap when
    an addition updates a private register. Both operand widths use
    the same rule for advancing to the next cut. *)
From Stdlib Require Import List String ZArith Relations Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditCompiler
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectFlight SelectDriver SelectInv SelectCompare
  Fuse Amd64Compiled LocatedAllocation LocatedTyped SelectLet Amd64EmitEffective Amd64EmitStack SelectSpill
  SelectRouting SelectArith.
From Backend Require AdapterCases.
From Backend Require Import RootLet.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Theorem run_add_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  handles (OutsideStep:=OutsideStep) w md outputs a ge result route fam_add.
Proof.
  intros V Plain Keep Built. apply run_let_by.
  { apply let_stays. intros rc d k op args Ok.
    destruct (add_shape _ _ _ _ _ Ok) as (half & n & y & x & dst & arg & src & -> & -> & -> & _).
    destruct half; reflexivity. }
  - apply (integer_sites_by w md outputs a ge route _ V Plain Keep Built).
    intros item ord eb off idx d k o args Act Ok.
    destruct (add_shape _ _ _ _ _ Ok) as (half & n & y & x & dst & arg & src & -> & -> & -> & X & D & Y & Nz).
    split; [destruct half; auto|]. split.
    + intros f Valid t Use. destruct half; cbn [int_class Validate.valid_inst op_arg_classes combine forallb fst snd] in Valid;
        repeat rewrite andb_true_iff in Valid; destruct Valid as [_ [_ [A [B _]]]];
        destruct Use as [Eq|[Eq|[]]]; [injection Eq as <-|subst y|injection Eq as <-|subst y];
        eapply integer_use; [|exact A| |exact B| |exact A| |exact B]; unfold operand_class; cbn; auto.
    + destruct (add_lines a _ _ (eb_label eb) idx _ _ _ _ _ _ _ X D Y Nz) as (op & suf & operands & effect & Lines & No & _).
      unfold resumes,emitted. rewrite Act,Lines. unfold numbered. now rewrite (uninterrupted_line _ md _ No).
  - intros contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (add_shape _ _ _ _ _ Ok) as (half & n & y & x & dst & arg & src & -> & -> & -> & X & D & Y & Nz).
    destruct (add_lines a _ _ b idx _ _ _ _ _ _ _ X D Y Nz) as (op & suf & operands & effect & Lines & _ & Line & Run).
    cbn zeta. rewrite Lines. split; [discriminate|]. intros _ Rep post pc _. split; [apply Line|].
    intro h. rewrite (proj1 (proj2 Line h pc u)).
    replace (operand_class Add (int_class half)) with (int_class half) in Input by (destruct half; reflexivity).
    replace (integer_size (int_class half)) with (width half) in Input by (destruct half; reflexivity).
    pose proof (Input n (or_introl eq_refl) x X) as Left.
    destruct (direct_rhs rc half y arg src ge (view pm st) u Y
      (fun t Eq => Input t (or_intror (or_introl Eq)))) as (_ & Right & _).
    set (v := wrap (width half) (get_reg (width half) (home_register x) u + source_value (width half) src u)).
    set (i := Let d (int_class half) Add [Tmp n;y]).
    assert (Eval : inst_step ge (frame_of lo (mkLFrame f st locals None (Exec b (i::locs ++ rest) j))) m i =
        Some (IContinue (put d (WInt v) (view pm st)) locals m)).
    { unfold i,pm in *. destruct half; cbn -[value_x view lo_place get_reg source_value] in Left,Right |- *;
        rewrite Left,Right; reflexivity. }
    destruct (Home dst D) as [Place Saved].
    assert (Finish : forall t, bytes t = bytes u -> mapped t = mapped u ->
      (forall s, body pm rc s st u -> body pm rc s st t) -> exists next,
      lreachable ge lo (cursor f st locals cs b (i::locs ++ rest) j m fuel) next /\
      post None next (set_reg S64 (home_register dst) v t)).
    { intros t Bytes Map Body. exact (write_result md entry ge f pl rc st locals cs b locs rest j m fuel d (int_class half)
        Add [Tmp n;y] u t dst v Skip Plan Context ltac:(destruct half; auto) Member Unique Place Saved Rep Bytes Map Body
        ltac:(unfold v; destruct half; apply wrap_wrap) Eval). }
    destruct (Run h u) as [->|[eff ->]].
    + destruct (Finish u eq_refl eq_refl (fun _ H => H)) as (next & Path & End).
      exists next. split; [exact Path|]. left. split; [reflexivity|exact End].
    + destruct (Finish (set_flags h eff u) eq_refl eq_refl (fun _ H => flags_body _ _ _ _ _ _ _ H)) as (next & Path & End).
      exists next. split; [exact Path|]. left. split; [reflexivity|exact End].
Qed.
Theorem row E w md os {rt} (a : addresses rt (output_lines os)) ge (m : routing a) c :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some os -> SelectRuntime.origin_links w rt -> PacketRoot.adapter c = true ->
  AdapterCases.handles E w md os a ge m c [] (fun x _ => fam_add x = true).
Proof.
  intros Valid Plain Reads Built Links Test x l pc u inner Site Cut _ Ok Current Path Account.
  refine (run_add_by (OutsideStep:=E) w md os a ge m Valid Plain Reads Built Links x c inner _ l pc u _
    Test Ok Site Cut Current Path Account _).
  intros next j v At After Reach Bank. split; [reflexivity|]. split; [exact At|]. left. now exists inner.
Qed.
Print Assumptions row.

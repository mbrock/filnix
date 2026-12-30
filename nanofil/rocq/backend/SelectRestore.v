(** The compiler uses two XMM registers to convert a floating-point
    value to an unsigned long. It compares the input in XMM0 with
    the signed limit in XMM1. Only the subtraction path needs to
    complement the top bit of the integer result. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ieee Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Text Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64Xmm
  Amd64StaticUsesLines Amd64File Located LocatedFloat SelectRep SelectFile SelectMoves SelectLet
  SelectCompare SelectALU SelectSpill SelectScratch SelectLanes SelectSplit SelectLimit
  Amd64AuditEffect Amd64LoopGuard Amd64Labels Gimso SelectFragment Amd64ProcedureLoop
  SelectSplitLet SelectRoutes SelectInv SelectDriver LocatedAllocation LocatedTyped Fuse Amd64Compiled Amd64AuditCompiler.
From Backend Require Import SelectRouting SelectLetRoute.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition threshold p := if short p then single_two63 else double_two63.
Definition compare_code rc p arg := rload rc arg (int_class (short p)) "a" ++
  to_xmm (floating p) "a" "xmm0" ++ load (rc_cx rc) (Const (threshold p)) (floating p) "a" ++
  (to_xmm (floating p) "a" "xmm1" ++ [ins0 (if short p then "ucomiss" else "ucomisd") [reg "xmm1";reg "xmm0"]]).
Definition adjust_code p := ([ins "sub" (if short p then "ss" else "sd") [reg "xmm1";reg "xmm0"]] ++
  truncate_float (floating p) L) ++ [ins "btc" "q" [imm 63;reg "rax"]].
Definition restore_code rc b idx p arg :=
  let site := local_label (rc_cx rc) b idx in
  split_code (compare_code rc p arg) "jb" (site "small") (adjust_code p) (truncate_float (floating p) L) (site "converted").

Lemma restore_emitted rc b idx p arg d :
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d L (FloatToInt (floating p) Unsigned) [arg])))) =
    restore_code rc b (decimal idx) p arg ++ rstore_key rc "rax" (KTmp d).
Proof.
  destruct p; cbv beta iota zeta delta [reinst_lines rpinst_lines rlet_lines x87_op float_compute
    rfloat_op rfloat_load sse_class floating short int_class restore_code split_code compare_code];
    rewrite <- !app_assoc; reflexivity.
Qed.

Definition compared u p x v := unchanged u v RAX /\ read_lane p XMM0 v = x /\
  read_lane p XMM1 v = limit (format_of p) /\ flags v CF = below (format_of p) x.

Section Traces.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma compare_trace rc p arg src u : locate rc arg = Some src -> allowed rc c (lc_mem l) u (lane p) src ->
  trace a c lo l (compare_code rc p arg) u (compared u p (read_input (lane p) src u)).
Proof.
  intros X Access. assert (Size : width (short p) = lane p) by (destruct p; reflexivity).
  pose proof (stage_operand a c lo l rc arg src (short p) "a" RAX u X) as Load. rewrite Size in Load.
  specialize (Load Access (or_introl (conj eq_refl eq_refl))). unfold compare_code.
  set (x := read_input (lane p) src u) in *.
  eapply trace_app with (mid:=eq (set_reg S64 RAX x u)); [eapply trace_move; [exact Load|reflexivity]|]. intros v <-.
  set (t := xmm_step (ToXmm (lane p) RAX XMM0) (set_reg S64 RAX x u)).
  eapply trace_app with (mid:=eq t); [eapply scalar_trace with (ops:=[ToXmm (lane p) RAX XMM0]);
    [destruct p; repeat constructor|reflexivity]|]. intros v <-.
  set (w := set_reg (lane p) RAX (threshold p) t).
  eapply trace_app with (mid:=eq w).
  - eapply trace_move with (v:=w); [|reflexivity].
    destruct p.
    + eapply decoded_move with (i:=IMov S32 (SImm single_two63) RAX); [auto|reflexivity|intros; discriminate|reflexivity].
    + eapply decoded_move with (i:=IMov S64 (SImm double_two63) RAX); [auto|reflexivity|intros; discriminate|reflexivity].
  - intros v <-. eapply scalar_trace with (ops:=[ToXmm (lane p) RAX XMM1;CompareLane p XMM1 XMM0]);
      [destruct p; repeat constructor|]. cbn [fold_left].
    set (z := xmm_step (ToXmm (lane p) RAX XMM1) w).
    assert (Input : read_lane p XMM0 z = x).
    { change (read_lane p XMM0 t = x). apply lane_input,input_range. }
    assert (Constant : read_lane p XMM1 z = limit (format_of p)).
    { unfold z,w,read_lane. cbn [xmm_step set_xmm xmm_bits]. rewrite get_set_reg_same by lia.
      destruct (xmm_eq XMM1 XMM1); [destruct p; reflexivity|contradiction]. }
    split.
    + split; [reflexivity|]. split; [reflexivity|]. intros r Obs Ne.
      change (get_reg S64 r w = get_reg S64 r u). unfold w. rewrite get_set_reg_other by assumption.
      change (get_reg S64 r (set_reg S64 RAX x u) = get_reg S64 r u). now rewrite get_set_reg_other.
    + split; [exact Input|]. split; [exact Constant|]. cbn [xmm_step compare_lane flags]. now rewrite Input,Constant.
Qed.

Lemma trunc_value k x : truncate_lane k S64 x = trunc k x.
Proof. unfold truncate_lane,trunc,signed_truncation. destruct (ieee_to_int k x); reflexivity. Qed.

Lemma adjust_trace u p x v : compared u p x v -> fits (format_of p) x ->
  trace a c lo l (adjust_code p) v (delivered u RAX (restore (trunc (format_of p)
    (ieee_binary (format_of p) FSub x (limit (format_of p)))))).
Proof.
  intros [(B & M & Keep) [Input [Constant _]]] Fit.
  set (y := ieee_binary (format_of p) FSub x (limit (format_of p))).
  assert (Small : wrap (lane p) y = y).
  { apply wrap_small. assert (F : fits (format_of p) y).
    { unfold y. apply ieee_binary_fits; [exact Fit|]. unfold limit,ieee_from_int. apply ratio_fits; [destruct (_ <? _)| |]; lia. }
    destruct p; exact F. }
  unfold adjust_code. eapply trace_app with (mid:=fun t => delivered u RAX (wrap S64 (trunc (format_of p) y)) t).
  - eapply scalar_trace with (ops:=[BinaryLane FSub p XMM1 XMM0;ToInteger p S64 XMM0 RAX]);
      [destruct p; repeat constructor|]. cbn [fold_left xmm_step]. rewrite Input,Constant,lane_written. fold y. rewrite Small,trunc_value.
    split; [split; [exact B|split; [exact M|intros; rewrite get_set_reg_other by assumption; now apply Keep]]|].
    now rewrite get_set_reg_same by easy.
  - intros t [[B' [M' Other]] Value]. split.
    + exists (Extra (Btc 63 RAX)). split; [reflexivity|intros; discriminate].
    + intros h pc. exists (btc_step h 63 RAX t). split; [reflexivity|]. split.
      * split; [exact B'|]. split; [exact M'|]. intros r Obs Ne. unfold btc_step,get_reg. rewrite regs_set_flags,regs_set_reg_other by exact Ne. now apply Other.
      * unfold btc_step. rewrite Value. unfold get_reg. rewrite regs_set_flags,regs_set_reg_64,wrap_wrap. reflexivity.
Qed.
End Traces.

Definition restore_ok rc d k o args := match k,o,args with
  | L,FloatToInt (Single|Double) Unsigned,[arg] => negb (temp_is_w rc d) && has_location rc d &&
      match locate rc arg with Some _ => true | None => false end
  | _,_,_ => false end.
Definition fam_restore := let_family restore_ok.

Lemma restore_shape rc d k o args : restore_ok rc d k o args = true ->
  exists p arg src, k = L /\ o = FloatToInt (floating p) Unsigned /\ args = [arg] /\
    temp_is_w rc d = false /\ has_location rc d = true /\ locate rc arg = Some src.
Proof.
  unfold restore_ok. destruct k,o; try discriminate; destruct args as [|arg [|]]; try discriminate;
    repeat match goal with |- context [match ?t with _ => _ end] => destruct t eqn:?; try discriminate end;
    rewrite !andb_true_iff,negb_true_iff; intros [[W H] Found]; try discriminate; [exists SingleLane|exists DoubleLane];
    do 2 eexists; repeat split; eassumption.
Qed.

Theorem run_restore_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md os a ge allow_locals route (result:=result) fam_restore.
Proof.
  intros V Plain Keep Built Labels Typed. apply (run_split_let w md os a ge route _ V Plain Keep Built Typed).
  - intros item ord eb off idx d k o args Act Ok.
    destruct (restore_shape _ _ _ _ _ Ok) as (p & arg & src & -> & -> & -> & _).
    split; [left; auto|]. apply no_resumes. unfold emitted. rewrite Act,restore_emitted.
    unfold restore_code,split_code,compare_code,rstore_key,slot_store,with_slot. rewrite !Forall_app.
    split; [split; [split; [apply stage_form|destruct p; repeat constructor]|destruct p; repeat constructor]|].
    destruct (nm_find _ _); [|destruct (slot _ _)]; repeat constructor.
  - intros c entry rc idx f st locals cs b locs rest j m fuel d k o args u pm i l Ok Input.
    destruct (restore_shape _ _ _ _ _ Ok) as (p & arg & src & -> & -> & -> & Width & Loc & X).
    split; [exact Loc|]. split; [auto|].
    assert (K : scalar_class (floating p)) by (right; destruct p; auto).
    destruct (scalar_operand rc arg src ge pm st c entry m u _ K X) as [Access Value].
    { intros n E. subst arg. apply Input. exists [floating p]. split; [destruct p; reflexivity|]. split; [now left|exact K]. }
    replace (integer_size (floating p)) with (lane p) in Access,Value by (destruct p; reflexivity).
    set (x := read_input (lane p) src u) in *.
    assert (Fit : fits (format_of p) x).
    { pose proof (wrap_range (lane p) x) as R. unfold x in R. rewrite input_range in R. destruct p; exact R. }
    exists (restore_code rc b (decimal idx) p arg),(wrap S64 (sse_integer (format_of p) Unsigned L x (2^64))).
    split; [apply restore_emitted|].
    assert (Nonempty : compare_code rc p arg <> []) by
      (intro E; apply app_eq_nil in E as [_ E]; destruct p; discriminate).
    split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|]. split; [apply wrap_wrap|]. split.
    + unfold l,i. unfold pm in Value. destruct p; cbn -[value_x view lo_place op_res sse_integer wrap] in Value |- *;
        rewrite Value; reflexivity.
    + intros pc last Here Open End. set (site := local_label (rc_cx rc) b (decimal idx)).
      refine (split_run a c ge (layout_of md) l route (cuts os md) (region_post m (rep os md (inv_by w md os a ge allow_locals route))) pc u
        (compare_code rc p arg) "jb" (site "small") (adjust_code p) (truncate_float (floating p) L) (site "converted")
        CondB (compared u p x) _ Labels Here Open Nonempty ltac:(destruct p; discriminate) ltac:(discriminate)
        ltac:(discriminate) _ _ _
        eq_refl (fun _ _ _ => eq_refl) (compare_trace a c _ l rc p arg src u X Access) _ End).
      all: try solve [destruct p; try unfold compare_code; repeat first [apply append_stays | apply load_stays | apply ins_stays; [discriminate|] | solve [intros line []]]].
      intros v C. pose proof C as [[B [M Other]] [A [T Flag]]].
      cbn [condition_holds]. rewrite Flag, <- (unsigned_agrees (format_of p) x ltac:(destruct p; reflexivity) Fit).
      destruct (below _ _); [|now apply adjust_trace].
      eapply scalar_trace with (ops:=[ToInteger p S64 XMM0 RAX]); [destruct p; repeat constructor|].
      cbn [fold_left xmm_step]. rewrite A,trunc_value. split.
      * split; [exact B|]. split; [exact M|]. intros r Obs Ne. rewrite get_set_reg_other by exact Ne. now apply Other.
      * now rewrite get_set_reg_same by easy.
Qed.

Theorem run_restore {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md os a ge allow_locals hs (result:=result) fam_restore.
Proof. exact (run_restore_by w md os a ge (FileRun a hs)). Qed.

Import IRNotation.
Example unsigned_outputs : let file := [IFunc ir_fn{ "export" "truncate"(L %"x") -> (RClass L) {
  @"entry": %"d" : Double = Cast %"x";
            %"s" : Single = Truncd %"d";
            %"a" : L = (FloatToInt Double Unsigned) %"d";
            %"b" : L = (FloatToInt Single Unsigned) %"s";
            %"r" : L = Xor %"a", %"b" => ret %"r"
} }] in Validate.valid file = Some true /\
  match force_pieces (module_code_allocated file) with Some _ => True | None => False end /\
  List.length (filter fam_restore (items file)) = 2%nat.
Proof. vm_compute. auto. Qed.
End CallerMode.

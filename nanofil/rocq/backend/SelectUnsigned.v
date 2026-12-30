(** SSE reads a long as a signed integer. The compiler tests the sign
    bit before conversion. When the bit is set, it shifts the operand
    into range and doubles the rounded result in XMM0. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ieee Ops Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64Xmm
  Amd64StaticUsesLines Amd64File Located LocatedFloat SelectRep SelectFile SelectMoves SelectLet
  SelectCompare SelectALU SelectSpill SelectScratch SelectLanes SelectSticky SelectSplit
  Amd64AuditEffect Amd64LoopGuard Amd64Labels Gimso SelectFragment Amd64ProcedureLoop
  SelectSplitLet SelectRoutes SelectInv SelectDriver LocatedAllocation LocatedTyped Fuse Amd64Compiled Amd64AuditCompiler.
From Nanofil Require Validate IRNotation.
From Backend Require Import SelectRouting SelectLetRoute.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition halve := [ins "mov" "q" [reg "rax";reg "rcx"];ins "and" "l" [imm 1;reg "ecx"];
  ins "shr" "q" [imm 1;reg "rax"];ins "or" "q" [reg "rcx";reg "rax"]].

Lemma halve_bits x : 2^63 <= x < 2^64 ->
  signed_at S64 (Z.lor (wrap S64 (Z.shiftr x 1)) (wrap S32 (Z.land (wrap S32 x) 1))) = sticky x.
Proof.
  intro X. assert (Low : wrap S32 (Z.land (wrap S32 x) 1) = Z.land x 1).
  { change 1 with (Z.ones 1). rewrite !Z.land_ones by lia. change (2^1) with 2.
    unfold wrap. rewrite (Z.mod_mod_divide x (size_modulus S32) 2) by (apply Z.mod_divide; cbn; congruence).
    apply Z.mod_small. pose proof (Z.mod_pos_bound x 2 ltac:(lia)). cbn; lia. }
  rewrite Low,(wrap_small S64 (Z.shiftr x 1)).
  2: { rewrite Z.shiftr_div_pow2 by lia. change (0 <= x / 2 < 2^64).
       split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia. }
  fold (sticky x). pose proof (sticky_range x X). unfold signed_at,sign_bit.
  rewrite wrap_small by (cbn; lia). rewrite (proj2 (Z.leb_gt (size_modulus S64 / 2) (sticky x)) ltac:(cbn; lia)). reflexivity.
Qed.

Definition lane_ready u p y v := unchanged u v RAX /\ read_lane p XMM0 v = y.
Definition signed_ready u x v := unchanged u v RAX /\ signed_at S64 (regs v RAX) = x.

Section Convert.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma halve_trace u v x : delivered u RAX x v -> 2^63 <= x < 2^64 ->
  trace a c lo l halve v (signed_ready u (sticky x)).
Proof.
  intros [[B [M Keep]] A] X. unfold halve,ins.
  repeat match goal with
  | |- trace _ _ _ _ (Ins _ _ _ :: _) _ _ =>
    split; [eexists; split; [reflexivity|intros p n r E; rewrite file_attempted_basic in E; discriminate]|
      let h := fresh "h" in let pc := fresh "pc" in intros h pc; eexists; split; [reflexivity|]]
  end.
  split.
  - split; [exact B|]. split; [exact M|]. intros r Obs Ne.
    assert (C : r <> RCX) by (destruct Obs as [->|[->|[q ->]]]; try destruct q; discriminate).
    unfold get_reg. cbn [binary_writes]. repeat first [rewrite (regs_set_flags _ _ _ r)|rewrite (regs_set_reg_other _ _ r) by assumption]. now apply Keep.
  - cbn [set_flags regs binary_writes source_value binary_value]. unfold get_reg in A |- *.
    repeat first [rewrite regs_set_flags|rewrite regs_set_reg_64|rewrite regs_set_reg_32|rewrite regs_set_reg_other by discriminate].
    rewrite signed_at_wrap,!wrap_wrap,wrap_wider,A by (cbn; lia).
    apply halve_bits,X.
Qed.

Lemma rounded p x : wrap (lane p) (ieee_from_int (format_of p) x) = ieee_from_int (format_of p) x.
Proof.
  apply wrap_small. assert (F : fits (format_of p) (ieee_from_int (format_of p) x)).
  { unfold ieee_from_int. apply ratio_fits; [destruct (_ <? _); lia|lia|lia]. }
  destruct p; exact F.
Qed.

Definition direct p := convert_integer L (floating p).
Definition twice p := direct p ++ [ins "add" (if short p then "ss" else "sd") [reg "xmm0";reg "xmm0"]].

Lemma upper_trace u p x v : delivered u RAX x v -> 2^63 <= x < 2^64 ->
  trace a c lo l (halve ++ twice p) v (lane_ready u p (ieee_from_int (format_of p) x)).
Proof.
  intros A X. eapply trace_app; [exact (halve_trace _ _ _ A X)|]. intros t [Keep Value].
  eapply scalar_trace with (ops:=[FromInteger p S64 RAX XMM0;BinaryLane FAdd p XMM0 XMM0]);
    [destruct p; repeat constructor|]. split; [exact Keep|]. cbn [fold_left xmm_step].
  rewrite Value,!lane_written,rounded,sticky_agrees by (try exact X; destruct p; reflexivity). apply rounded.
Qed.

Definition test := [ins "test" "q" [reg "rax";reg "rax"]].
Definition tested u x v := delivered u RAX x v /\ flags v SF = sign_bit S64 x.

Lemma test_trace u v x : delivered u RAX x v -> trace a c lo l test v (tested u x).
Proof.
  intros [Keep A]. split.
  - eexists. split; [reflexivity|]. intros p n r E. rewrite file_attempted_basic in E. discriminate.
  - intros h pc. eexists. split; [reflexivity|]. split; [exact (conj Keep A)|].
    change (sign_bit S64 (Z.land (get_reg S64 RAX v) (get_reg S64 RAX v)) = sign_bit S64 x).
    now rewrite A,Z.land_diag.
Qed.

Definition paths small done p := split_code test "jns" small (halve ++ twice p) (direct p) done.

Lemma unsigned_run {result : FileCall.exit_contract} ge (route : routing a) cut rep small done p pc u v x :
  let lines := paths small done p in let last := (pc + List.length lines)%nat in
  let run := run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  unique_labels code = true -> placed_at code pc lines -> (forall j, (pc < j < last)%nat -> cut j = false) ->
  delivered u RAX x v -> (forall t, lane_ready u p (ieee_from_int (format_of p) x) t -> run (cut last) l last t) ->
  run false l pc v.
Proof.
  intros lines last run Unique Here Open A End.
  refine (split_run a c ge lo l route cut rep pc v test "jns" small (halve ++ twice p) (direct p) done CondNS
    (tested u x) _ Unique Here Open ltac:(discriminate) ltac:(destruct p; discriminate) ltac:(discriminate)
    ltac:(discriminate) _ _ _
    eq_refl (fun _ _ _ => eq_refl) (test_trace _ _ _ A) _ End).
  all: try solve [destruct p; repeat first [apply append_stays | apply ins_stays; [discriminate|] | solve [intros line []]]].
  intros t [[Keep Value] Flag]. cbn [condition_holds]. rewrite Flag.
  pose proof (get_reg_range S64 RAX t) as R. rewrite Value in R.
  unfold sign_bit. rewrite wrap_small by exact R. destruct (Z.leb_spec (size_modulus S64 / 2) x).
  - apply upper_trace; [now split|cbn in R; cbn in *; lia].
  - eapply scalar_trace with (ops:=[FromInteger p S64 RAX XMM0]); [destruct p; repeat constructor|].
    split; [exact Keep|]. cbn [fold_left xmm_step]. rewrite lane_written,rounded.
    unfold signed_at,sign_bit. unfold get_reg in Value. rewrite Value,(proj2 (Z.leb_gt _ _) ltac:(eassumption)). reflexivity.
Qed.

Lemma extract_trace u p y v : lane_ready u p y v ->
  trace a c lo l (from_xmm (floating p) "xmm0" "a") v (delivered u RAX y).
Proof.
  intros [[B [M Keep]] Value]. eapply scalar_trace with (ops:=[FromXmm (lane p) XMM0 RAX]);
    [destruct p; repeat constructor|]. cbn [fold_left xmm_step]. split.
  - split; [exact B|]. split; [exact M|]. intros r Obs Ne. rewrite get_set_reg_other by exact Ne. now apply Keep.
  - unfold get_reg. destruct p; cbn [lane]; rewrite ?regs_set_reg_32,?regs_set_reg_64,wrap_wider by (cbn; lia); exact Value.
Qed.
End Convert.

Definition unsigned_ok rc d k o args := match k,o,args with
  | (Single|Double),IntToFloat L Unsigned,[arg] => match nm_find d (rc_reg rc),locate rc arg with
    | None,Some _ => has_location rc d | _,_ => false end
  | _,_,_ => false end.
Definition fam_unsigned := let_family unsigned_ok.

Lemma unsigned_shape rc d k o args : unsigned_ok rc d k o args = true ->
  exists p arg src, k = floating p /\ o = IntToFloat L Unsigned /\ args = [arg] /\
    nm_find d (rc_reg rc) = None /\ locate rc arg = Some src /\ has_location rc d = true.
Proof.
  unfold unsigned_ok. destruct k,o; try discriminate; destruct args as [|arg [|]]; try discriminate;
    repeat match goal with |- context [match ?t with _ => _ end] => destruct t eqn:?; try discriminate end;
    intro Loc; [exists SingleLane|exists DoubleLane]; do 2 eexists; repeat split; eassumption.
Qed.

Definition unsigned_lines rc b idx p arg :=
  let site := local_label (rc_cx rc) b idx in
  rload rc arg L "a" ++ paths (site "small") (site "converted") p ++ from_xmm (floating p) "xmm0" "a".

Lemma unsigned_emitted rc b idx p arg d :
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (floating p) (IntToFloat L Unsigned) [arg])))) =
    unsigned_lines rc b (Text.decimal idx) p arg ++ rstore_key rc "rax" (KTmp d).
Proof. destruct p; reflexivity. Qed.

Theorem run_unsigned_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md os a ge allow_locals route (result:=result) fam_unsigned.
Proof.
  intros V Plain Keep Built Labels Typed. apply (run_split_let w md os a ge route _ V Plain Keep Built Typed).
  - intros item ord eb off idx d k o args Act Ok.
    destruct (unsigned_shape _ _ _ _ _ Ok) as (p & arg & src & -> & -> & -> & Dest & _).
    split; [right; destruct p; auto|]. apply no_resumes. unfold emitted. rewrite Act,unsigned_emitted.
    unfold unsigned_lines,rstore_key,slot_store,with_slot. rewrite Dest. rewrite !Forall_app.
    split; [split; [exact (stage_form _ _ _ false _)|destruct p; repeat constructor]|destruct (slot _ _); repeat constructor].
  - intros c entry rc idx f st locals cs b locs rest j m fuel d k o args u pm i l Ok Input.
    destruct (unsigned_shape _ _ _ _ _ Ok) as (p & arg & src & -> & -> & -> & Dest & X & Loc).
    split; [exact Loc|]. split; [congruence|].
    destruct (scalar_operand rc arg src ge pm st c entry m u L (or_introl (or_intror eq_refl)) X) as [Access Value].
    { intros n E. subst arg. apply Input. exists [L]. split; [destruct p; reflexivity|]. split; [now left|left;auto]. }
    set (x := read_input S64 src u). set (site := local_label (rc_cx rc) b (Text.decimal idx)).
    pose proof (stage_operand a c (layout_of md) l rc arg src false "a" RAX u X Access (or_introl (conj eq_refl eq_refl))) as Load.
    change (moves a c (layout_of md) l u (rload rc arg L "a") (set_reg S64 RAX x u)) in Load.
    assert (Nonempty : rload rc arg L "a" <> []) by (destruct Load as (op & suf & args & Eq & _); congruence).
    exists (unsigned_lines rc b (Text.decimal idx) p arg),(ieee_from_int (format_of p) x).
    split; [apply unsigned_emitted|]. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    split; [destruct p; [apply (rounded SingleLane)|apply (rounded DoubleLane)]|]. split.
    + change (value_x ge (view pm st) L arg = Some (WInt x)) in Value.
      unfold l,i. unfold pm in Value. destruct p; cbn -[value_x view lo_place op_res ieee_from_int] in Value |- *;
        rewrite Value; reflexivity.
    + intros pc last Here Open End. unfold unsigned_lines in Here. fold site in Here.
      destruct (placed_split _ _ _ _ Here) as [Start Tail]. destruct (placed_split _ _ _ _ Tail) as [Body Stop].
      set (first := (pc + List.length (rload rc arg L "a"))%nat) in *.
      set (mid := (first + List.length (paths (site "small") (site "converted") p))%nat) in *.
      assert (Len : last = S mid) by (unfold last,unsigned_lines,mid,first,site; rewrite !length_app;
        destruct p; cbn [from_xmm floating List.length]; lia).
      assert (Less : (pc < first < mid)%nat).
      { split; [unfold first; destruct (rload _ _ _ _); [contradiction|cbn; lia]|unfold mid; destruct p; cbn; lia]. }
      assert (Pre : trace a c (layout_of md) l (rload rc arg L "a") u (delivered u RAX x)).
      { eapply trace_move; [exact Load|]. split; [split; [reflexivity|split; [reflexivity|]]|].
        - intros r Obs Ne. now rewrite get_set_reg_other by assumption.
        - rewrite get_set_reg_same by easy. apply input_range. }
      pose proof (straight (result:=result) a c ge (layout_of md) l route (cuts os md) (region_post m (rep os md (inv_by w md os a ge allow_locals route)))
        _ _ _ _ Start ltac:(intros; apply Open; lia) (load_stays route rc arg L "a") Pre) as Head.
      fold first in Head. rewrite Open in Head by lia.
      replace false with (match rload rc arg L "a" with [] => cuts os md pc | _ => false end)
        by (destruct (rload _ _ _ _); contradiction || reflexivity). apply Head. intros v A.
      eapply unsigned_run; [exact Labels|exact Body|intros; apply Open; lia|exact A|].
      fold mid. intros t Lane. rewrite Open by lia.
      assert (Size : last = (mid + List.length (from_xmm (floating p) "xmm0" "a"))%nat)
        by (destruct p; cbn; lia).
      rewrite Size in End. pose proof (straight (result:=result) a c ge (layout_of md) l route (cuts os md) (region_post m (rep os md (inv_by w md os a ge allow_locals route)))
        _ _ _ _ Stop ltac:(intros; apply Open; lia) ltac:(destruct p; (apply ins_stays; [discriminate|intros line []])) (extract_trace a c _ _ _ _ _ _ Lane) End) as Done.
      destruct p; exact Done.
Qed.

Theorem run_unsigned {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md os a ge allow_locals hs (result:=result) fam_unsigned.
Proof. exact (run_unsigned_by w md os a ge (FileRun a hs)). Qed.

Import IRNotation.
Example unsigned_inputs : let file := [IFunc ir_fn{ "export" "round"(L %"x") -> (RClass L) {
  @"entry": %"s" : Single = (IntToFloat L Unsigned) %"x";
            %"d" : Double = (IntToFloat L Unsigned) #18446744073709551615;
            %"a" : Double = (ExtF Single) %"s";
            %"b" : Double = Add %"a", %"d";
            %"r" : L = Cast %"b" => ret %"r"
} }] in Validate.valid file = Some true /\
  match force_pieces (module_code_allocated file) with Some _ => True | None => False end /\
  List.length (filter fam_unsigned (items file)) = 2%nat.
Proof. vm_compute. auto. Qed.
End CallerMode.

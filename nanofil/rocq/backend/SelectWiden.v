(** For a literal or a stack operand, the compiler loads a word into
    EAX before it extends the low byte, halfword or word.
    The same register can hold the result until the processor writes
    it to a spill slot. Neither move changes a live [[capability]]. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64StaticUsesLines Amd64AuditDecode Amd64AuditCompiler Amd64File Located
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectDriver SelectInv SelectCompare
  Fuse Amd64Compiled LocatedAllocation LocatedTyped SelectLet SelectALU SelectSpill SelectScratch SelectExtend.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition source_name t (src : option hreg) := match src with
  | Some r => hreg_ext_from r t | None => ext_from t end.
Definition widen_line t op suf to_a src dst := ins op suf [reg (source_name t src);
  reg (if String.eqb to_a "eax" then target_low dst else target_full dst)].

Lemma widen_register {rt code} (a : addresses rt code) t half op suf to_a src dst :
  ext_op t (int_class half) = Some (op,suf,to_a) ->
  register_line a (widen_line t op suf to_a src dst)
    (fun _ u => set_reg S64 (target_reg dst)
      (wrap (width half) (extension t (get_reg S32 (target_reg src) u))) u).
Proof.
  intro Form. apply ordinary_register with (i:=extending t half (target_reg src) (target_reg dst));
    try reflexivity; try (intros; eapply extend_step; exact Form);
    destruct t,half; try discriminate; injection Form as <- <- <-; try reflexivity;
    destruct src as [[]|],dst as [[]|]; reflexivity.
Qed.

Lemma widen_last {rt code} (a : addresses rt code) t half op suf to_a src dst u v x :
  ext_op t (int_class half) = Some (op,suf,to_a) -> unchanged u v RAX ->
  get_reg S32 (target_reg src) v = x ->
  sequence a [widen_line t op suf to_a src dst] v
    (delivered u (target_reg dst) (wrap (width half) (extension t x))).
Proof.
  intros Form (Bytes & Map & Other) <-. split.
  - destruct t,half; try discriminate; injection Form as <- <- <-; reflexivity.
  - eexists. split; [exact (widen_register a t half op suf to_a src dst Form)|].
    intro h. split.
    + split; [exact Bytes|]. split; [exact Map|]. intros r Obs Ne. rewrite get_set_reg_other by exact Ne.
      apply Other; [exact Obs|]. destruct Obs as [->|[->|[q ->]]]; [discriminate|discriminate|destruct q; discriminate].
    + rewrite get_set_reg_same by easy. destruct half; apply wrap_wider; cbn; lia.
Qed.

(** The first move keeps only the low 32 bits, even for a negative
    literal. The extension then interprets the selected bits with
    the signedness of the operation. *)
Lemma widen_trace {rt code} (a : addresses rt code) c lo l rc t half op suf to_a arg src dst u :
  ext_op t (int_class half) = Some (op,suf,to_a) -> locate rc arg = Some src ->
  allowed rc c (lc_mem l) u S32 src ->
  let lines := rext_into rc t (int_class half) arg (target_full dst) (target_low dst) in
  lines <> [] /\ trace a c lo l lines u
    (delivered u (target_reg dst) (wrap (width half) (extension t (read_input S32 src u)))).
Proof.
  intros Form Loc Access. cbn zeta. unfold rext_into. rewrite Form.
  assert (Stage : trace a c lo l (rload rc arg W "a" ++ [widen_line t op suf to_a None dst]) u
    (delivered u (target_reg dst) (wrap (width half) (extension t (read_input S32 src u))))).
  {
    eapply trace_app with (mid:=eq (set_reg S64 RAX (read_input S32 src u) u)).
    { eapply trace_move; [exact (stage_operand a c lo l rc arg src true "a" RAX u Loc Access (or_introl (conj eq_refl eq_refl)))|reflexivity]. }
    intros v Eq. subst v. apply trace_register. eapply (widen_last a t half op suf to_a None dst u _ _ Form).
    + split; [reflexivity|]. split; [reflexivity|]. intros. now apply get_set_reg_other.
    + cbn [target_reg]. rewrite get_set_reg_same by (cbn; lia). apply input_range. }
  destruct arg as [n|z|g]; try discriminate.
  - unfold locate in Loc. destruct (nm_find n _) as [r|].
    + injection Loc as <-. split; [discriminate|]. apply trace_register.
      exact (widen_last a t half op suf to_a (Some r) dst u u _ Form (conj eq_refl (conj eq_refl (fun _ _ _ => eq_refl))) eq_refl).
    + split; [intro Empty; apply app_eq_nil in Empty as [_ Bad]; discriminate|exact Stage].
  - split; [intro Empty; apply app_eq_nil in Empty as [_ Bad]; discriminate|exact Stage].
Qed.

Definition widen_ok rc d k o args := match k,o,args with
  | (W|L),Ext t,[arg] => match ext_op t k, locate rc arg with
    | Some _,Some _ => has_location rc d && negb (extend_ok rc d k o args)
    | _,_ => false end
  | _,_,_ => false end.
Definition fam_widen := let_family widen_ok.

Lemma widen_shape rc d k o args : widen_ok rc d k o args = true ->
  exists half t arg src op suf to_a, k = int_class half /\ o = Ext t /\ args = [arg] /\
    ext_op t (int_class half) = Some (op,suf,to_a) /\ locate rc arg = Some src /\ has_location rc d = true.
Proof.
  destruct k; try discriminate; destruct o; try discriminate; destruct args as [|arg [|]]; try discriminate.
  all: unfold widen_ok; match goal with |- context [ext_op ?t ?k] => destruct (ext_op t k) as [[[op suf] to_a]|] eqn:F end;
    try discriminate; destruct (locate rc arg) as [src|] eqn:X; try discriminate;
    rewrite andb_true_iff; intros [Home _].
  - exists true. cbn [int_class]. eauto 12.
  - exists false. cbn [int_class]. eauto 12.
Qed.

Lemma widen_code rc b idx d half t arg : let dst := nm_find d (rc_reg rc) in
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (int_class half) (Ext t) [arg])))) =
  rext_into rc t (int_class half) arg (target_full dst) (target_low dst) ++ write_back rc d dst.
Proof.
  cbn zeta. unfold reinst_lines,rpinst_lines,rlet_lines.
  destruct (nm_find d _); [rewrite app_nil_r|]; destruct half; reflexivity.
Qed.

Lemma widen_form code rc t half op suf to_a arg dst low :
  ext_op t (int_class half) = Some (op,suf,to_a) ->
  Forall (fun line => uninterrupted (outside_code code) line = true)
    (rext_into rc t (int_class half) arg dst low).
Proof.
  intro Form. unfold rext_into. rewrite Form. destruct arg as [n|z|g]; try destruct (nm_find n _);
    try (apply Forall_app; split; [apply (stage_form _ _ _ true)|]);
    destruct t,half; try discriminate; injection Form as <- <- <-; repeat constructor.
Qed.

Theorem run_widen_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md os a ge allow_locals route (result:=result) fam_widen.
Proof.
  intros V Plain Keep Built Typed. apply (run_let_homes_by w md os a ge route _); [|exact V|exact Plain|exact Keep|exact Built|exact Typed| |].
  { apply let_stays. intros rc d k o args Ok.
    destruct (widen_shape _ _ _ _ _ Ok) as (half & t & n & src & op & suf & to_a & -> & -> & -> & _).
    destruct half; reflexivity. }
  - intros x ord eb off idx d k o args Act Ok.
    destruct (widen_shape _ _ _ _ _ Ok) as (half & t & n & src & op & suf & to_a & -> & -> & -> & Form & _).
    split; [left; destruct half; auto|]. apply no_resumes. unfold emitted. rewrite Act,widen_code,Forall_app. split.
    + exact (widen_form _ _ _ _ _ _ _ _ _ _ Form).
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Ctx Member Unique Home Input.
    destruct (widen_shape _ _ _ _ _ Ok) as (half & t & n & src & op & suf & to_a & -> & -> & -> & Form & Loc & Dest).
    destruct (operand_value rc n src ge pm st c entry m u true Loc) as [Access Value].
    { intros q E. subst n. exact (Input [W] q W eq_refl (or_introl eq_refl) (or_introl (or_introl eq_refl))). }
    destruct (widen_trace a c lo (cursor f st locals cs b (Let d (int_class half) (Ext t) [n]::locs ++ rest) j m fuel)
      rc t half op suf to_a n src (nm_find d (rc_reg rc)) u Form Loc Access) as [NE Run].
    cbn zeta. rewrite widen_code. split; [intro E; apply app_eq_nil in E; exact (NE (proj1 E))|].
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d (int_class half) _ _ u _ _
      Skip Plan Ctx (or_introl _) Member Unique (Home Dest) _ _ NE Run).
    + destruct half; auto.
    + destruct half; apply wrap_wrap.
    + unfold pm,lo in Value. destruct half; cbn -[value_x view lo_place read_input] in Value |- *; rewrite Value; reflexivity.
Qed.

Theorem run_widen {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md os a ge allow_locals hs (result:=result) fam_widen.
Proof. exact (run_widen_by w md os a ge (FileRun a hs)). Qed.

Import IRNotation.

(** Seven other values occupy the registers while the function
    extends a byte and then a word. Both results go to the stack. *)
Definition widen_example := [IFunc ir_fn{ "export" "widen"() -> (RClass L) {
  @"start": %"a" : L = Copy #1; %"b" : L = Copy #2; %"c" : L = Copy #3;
    %"d" : L = Copy #4; %"e" : L = Copy #5; %"f" : L = Copy #6;
    %"g" : L = Copy #7; %"h" : W = Copy #129;
    %"x" : W = (Ext Sb) %"h"; %"y" : L = (Ext Uw) %"x";
    %"i" : L = Add %"a", %"b"; %"j" : L = Add %"i", %"c";
    %"k" : L = Add %"j", %"d"; %"l" : L = Add %"k", %"e";
    %"m" : L = Add %"l", %"f"; %"n" : L = Add %"m", %"g";
    %"r" : L = Add %"n", %"y" => ret %"r"
} }].

Example selected_widen : validated widen_example /\
  match force_pieces (module_code_allocated widen_example) with
  | Some _ => List.length (filter fam_widen (items widen_example)) = 2%nat
  | None => False end.
Proof. vm_compute. now split. Qed.
End CallerMode.

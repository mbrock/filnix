(** Which [Let] instructions reach the integer and SSE selectors?
    Fusion consumes the checks and raw accesses. ABI lowering either
    drops an unused [[limit]] or rejects a use of its opaque result.
    The encoder rejects the placeholder for an invalid conversion. *)
From Stdlib Require Import List String Bool PeanoNat.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps Regs Amd64Survives
  Amd64StaticUsesLines Amd64Lowering Amd64Compiled Amd64AuditCompiler SelectDriver
  SelectLayout SelectWindows.
From Backend Require Encode SelectOrigin SelectObligations SelectIntToFloatItems SelectFloatItems.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** A plain instruction survived both decisions as itself. In particular,
    the ABI did not replace it with an empty list of actions. *)
Lemma survived sy f pl eb idx i : lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PInst (FPlain i))) (eb_insts eb) ->
  exists rest symbols payload reads take, fused_inst i rest = Some (FPlain i,take) /\
    lower_inst symbols payload reads (FPlain i) = Some (PInst (FPlain i)).
Proof.
  intros Low B Op. destruct (SelectOrigin.block_source _ _ _ _ Low B) as (b & gs & _ & _ & _ & _ & Code & _ & _ & Groups).
  rewrite Code in Op. pose proof (intervals_cover gs Groups) as Cover.
  assert (Chunk : selected_chunk [i] (EPlain idx (PInst (FPlain i)))).
  { clear -Cover Op. induction Cover as [|xs y rest ys Pick More IH]; [contradiction|].
    destruct Op as [->|InTail]; [|exact (IH InTail)]. now rewrite (plain_chunk _ _ _ Pick) in Pick. }
  inversion Chunk as [xs j p Plan|xs ys reads j p q e A B' Flight]; subst.
  - destruct Plan as (fi & symbols & payload & reads & F & L).
    assert (Fi : fi = FPlain i).
    { unfold lower_inst in L. repeat match type of L with
      | (match ?v with _ => _ end) = _ => destruct v
      end; try discriminate; injection L as <-; reflexivity. }
    subst fi. inversion F as [single pr src rest inst take Step]; subst.
    unfold fused_step in Step. match type of Step with
    | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] end.
    + destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
    + exists rest,symbols,payload,reads,take. now split.
  - unfold try_fuse_flight in Flight. repeat match type of Flight with
    | (match ?v with _ => _ end) = _ => destruct v end; discriminate.
Qed.

Lemma source md sy f pl eb idx d k o args : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> In eb (allocated_blocks pl) ->
  In (EPlain idx (PInst (FPlain (Let d k o args)))) (eb_insts eb) ->
  valid_inst md (temp_defs f) (Let d k o args) = true /\ k <> A.
Proof.
  intros V M Low B I. destruct (survived _ _ _ _ _ _ Low B I) as (rest & sy' & payload & reads & take & F & _).
  assert (NotA : k <> A).
  { intros ->. cbn [fused_inst] in F. repeat match type of F with
    | (match ?v with _ => _ end) = _ => destruct v end; discriminate. }
  split; [|exact NotA].
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low B I) as (b & raw & Here & Src & Eq).
  assert (Raw : raw = Let d k o args).
  { unfold prepared_check in Eq. repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v end; congruence. }
  subst raw. exact (validated_inst _ _ _ _ V M Here Src).
Qed.

Theorem no_limit md sy f pl eb idx d k size args : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> In eb (allocated_blocks pl) ->
  ~ In (EPlain idx (PInst (FPlain (Let d k (Limit size) args)))) (eb_insts eb).
Proof.
  intros V M Low B I. destruct (source _ _ _ _ _ _ _ _ _ _ V M Low B I) as [U _].
  destruct (survived _ _ _ _ _ _ Low B I) as (rest & sy' & payload & reads & take & _ & L).
  destruct k; cbn [valid_inst op_arg_classes] in U; rewrite !andb_true_iff in U;
    destruct U as [[[_ K] _] [Arity _]]; try discriminate.
  destruct args as [|v [|]]; try discriminate.
  cbn [lower_inst] in L. destruct (nm_mem d reads); discriminate.
Qed.

(** When selecting a comparison, the compiler uses the [[class]] of
    its operands rather than the class of its result. *)
Definition simple k o := match o with
  | SpanTest _ _ | Select | Sar | Shr | Shl | Ext _ | Ptoi | Itop | Udiv | Rem | Urem | Alloc _ => true
  | IntToFloat _ _ => match k with Single | Double => true | _ => false end
  | FloatToInt (Single | Double) _ => true
  | Add | Sub | Mul | Div | Neg | Copy => match k with W | L | Single | Double => true | _ => false end
  | Cmp _ h => match h with W | L | Single | Double => true | _ => false end
  | And | Or | Xor => match k with W | L => true | _ => false end
  | _ => SelectFloatItems.ordinary k o end.

Lemma classes md defs d k o args : valid_inst md defs (Let d k o args) = true ->
  valid_op o = true /\ op_result_ok o k = true /\
  exists cs, op_arg_classes o k = Some cs /\ List.length cs = List.length args.
Proof.
  intros U. destruct (op_arg_classes o k) as [cs|] eqn:C.
  - enough (H : valid_op o = true /\ op_result_ok o k = true /\ Nat.eqb (List.length cs) (List.length args) = true).
    { destruct H as [V [K E]]. split; [exact V|]. split; [exact K|]. exists cs. now rewrite Nat.eqb_eq in E. }
    destruct k; cbn [valid_inst] in U; try solve [rewrite C in U; rewrite !andb_true_iff in U; tauto];
      destruct o; try solve [rewrite C in U; rewrite !andb_true_iff in U; tauto];
      destruct args as [|[n|z|g] [|v args]]; try solve [rewrite C in U; rewrite !andb_true_iff in U; tauto];
      inversion C; repeat split.
  - destruct k; cbn [valid_inst] in U; try solve [rewrite C,andb_false_r in U; discriminate].
    destruct o; rewrite C,andb_false_r in U; discriminate.
Qed.

Lemma classify md sy f pl eb idx d k o args rc :
  let op := EPlain idx (PInst (FPlain (Let d k o args))) in
  valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> In op (eb_insts eb) ->
  ~ In (ins0 todo_op [sym "int op"]) (reinst_lines rc (eb_label eb) op) ->
  simple k o = negb (x87_op o k).
Proof.
  intros op V M Low B I Done. unfold op in *.
  destruct (source _ _ _ _ _ _ _ _ _ _ V M Low B I) as [U NotA].
  destruct (survived _ _ _ _ _ _ Low B I) as (rest & sy' & payload & reads & take & Fused & Lower).
  destruct (classes _ _ _ _ _ _ U) as (Valid & Result & cs & C & Arity).
  destruct o; try solve [destruct k; reflexivity || discriminate || contradiction].
  - destruct k; try reflexivity; try discriminate. inversion C; subst cs. destruct args as [|[t|z|g] [|]]; discriminate.
  - destruct k0; try solve [destruct c; discriminate]. destruct k; reflexivity || discriminate.
    all: destruct k; reflexivity || discriminate.
  - destruct k,t; reflexivity || discriminate.
  - destruct k,k0; reflexivity || discriminate.
  - destruct k; try discriminate. all: destruct k0; try reflexivity;
      exfalso; apply Done; unfold reinst_lines,rpinst_lines,rlet_lines; destruct (nm_find d _); now left.
  - exfalso. exact (no_limit _ _ _ _ _ _ _ _ _ _ V M Low B I).
  - destruct k; try discriminate. inversion C; subst cs. destruct args as [|v [|]]; try discriminate.
    cbn [fused_inst] in Fused. repeat match type of Fused with
      | (match ?v with _ => _ end) = _ => destruct v end; discriminate.
  - destruct k; try discriminate. inversion C; subst cs. destruct args as [|[t|z|g] [|]]; discriminate.
  - destruct k; try discriminate; inversion C; subst cs; destruct args as [|v [|]]; discriminate.
  - destruct k; try discriminate. inversion C; subst cs. destruct args as [|v [|w [|]]]; discriminate.
Qed.

Theorem enumerated md os pad obj x n eb off idx d k o args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj -> In x (items md) ->
  action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  simple k o = negb (x87_op o k).
Proof.
  intros V Built Enc Member Act. apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & a & At & _ & Low & C & Emit & Piece & -> & Need).
  cbn [action] in Act. subst a.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Inst & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-. apply nth_error_In in Block,Inst.
  exact (classify md _ f pl eb idx d k o args rc V (nth_error_In _ _ At) Low Block Inst
    (SelectIntToFloatItems.finished _ _ _ _ _ _ _ _ _ _ _ Enc Piece Emit C Block Inst)).
Qed.

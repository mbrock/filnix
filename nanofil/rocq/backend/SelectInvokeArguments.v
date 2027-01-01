(** A direct call reads its operands even when the caller ignores
    the result. We trace those reads through the plan to show that
    every argument still has a home when the caller builds the packet. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Lowering Amd64Compiled Located LocatedAllocation
  SelectLayout SelectDriver SelectOperands SelectFamilies.
From Backend Require SelectInvokeItems SelectInvokeSource SelectDirectPlan SelectDirect
  SelectJumpInput SelectFusedChecks SelectObligations SelectPacket LocatedAbi LocatedBindings MarkCall.
Import ListNotations.

Local Lemma material sy f pl eb idx acts t q args n h d : lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PAbi acts)) (eb_insts eb) ->
  In (AInvoke t q (fast_args args)) acts -> SelectPacket.unpack (fast_args args) = Some args ->
  lower_inst sy [] nm_empty (FPlain (Call d (Global (MarkCall.symbol t)) args)) = Some (PAbi acts) ->
  In (Tmp n) (map arg_value args) -> In (n,h) (function_temps f) -> proof_class h = false ->
  In n (materialized f (allocated_blocks pl)).
Proof.
  intros Low B I Inv U Plan Arg Def Class.
  assert (Read : In n (value_temps (map arg_value args))).
  { apply in_flat_map. exists (Tmp n). split; [exact Arg|now left]. }
  pose proof B as Block. rewrite allocated_blocks_map in Block. apply in_map_iff in Block as (pb & E & Member).
  pose proof I as Inst. rewrite <- E in Inst. pose proof (proj1 (block_bound n _ pb nm_empty) idx _ Inst) as Op.
  apply (SelectFusedChecks.material_plan _ _ _ n h _ _ Low Member Op); [| |exact Def|exact Class].
  - intros payload reads fi L.
    destruct (SelectDirectPlan.origin _ _ _ _ _ _ _ _ L Inv) as (r & xs & sig & c & -> & S & _ & _ & W & _).
    pose proof (SelectInvokeItems.unpack _ _ _ S) as X. rewrite W,U in X. injection X as <-. exact Read.
  - apply (retained_definition n _ _ _ _ B I).
    exact (proj2 (proj2 (LocatedAbi.direct_preserves _ _ _ _ _ _ _ Plan)) n Read).
Qed.

Local Lemma digit d args sig a : call_symbol_signature d args = Some sig -> In a args ->
  exists z, class_digit (arg_class a) = Some z.
Proof.
  unfold call_symbol_signature,call_signature,signature,word_codes.
  destruct (ret_kinds _); [|discriminate]. destruct (all_some _ _); [|discriminate].
  destruct (all_some class_digit (map arg_class args)) eqn:D; [|discriminate].
  intros _ I. destruct (all_some_in _ _ _ _ D (in_map arg_class _ _ I)) as (z & Z & _). now exists z.
Qed.

Lemma site md x j eb off op : In x (items md) -> action x = Instruction j eb off op ->
  lower_function (module_symbols md) (fn x) = Some (lowered x) /\
  In eb (allocated_blocks (lowered x)) /\ In op (eb_insts eb).
Proof.
  intros M A. apply item_origin in M as (i & g & pl & rc & At & _ & Low & _ & Here).
  apply SelectObligations.actions in Here as (a & -> & Need). cbn [action] in A. subst a.
  destruct Need as [E|[[_ E]|(k & block & B & [[_ E]|[(l & inst & Op & E)|E]])]]; try discriminate.
  injection E as <- <- <- <-. exact (conj Low (conj (nth_error_In _ _ B) (nth_error_In _ _ Op))).
Qed.

(** The check accepts a long temporary at word width. It also accepts
    a spilled pointer because the allocation keeps its lower word. *)
Theorem arguments md x j eb off idx acts t q ws :
  valid md = Some true -> In x (items md) ->
  action x = Instruction j eb off (EPlain idx (PAbi acts)) -> In (AInvoke t q ws) acts ->
  exists args, SelectPacket.unpack ws = Some args /\ forallb (mixed_argument x) args = true.
Proof.
  intros V M A Inv.
  destruct (SelectInvokeItems.source_at _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (F & C & _ & _ & b & d & args & sig & c & rest & _ & _ & _ & Ok & S & _ & _ & W & U & _ & Plan).
  exists args. split; [exact U|]. subst ws.
  destruct (site _ _ _ _ _ _ M A) as (Low & B & I). apply andb_true_iff in Ok as [_ Uses].
  apply forallb_forall. intros [k v] ArgIn. destruct (digit _ _ _ _ S ArgIn) as [z K].
  apply forallb_forall with (x:=Arg k v) in Uses; [|exact ArgIn]. cbn [arg_class arg_value] in K,Uses.
  destruct v as [n|a|g]; [|destruct k; discriminate || reflexivity|discriminate].
  unfold valid_use in Uses. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (a & Name & Def). apply name_eqb_true in Name. subst a.
  assert (Class : proof_class h = false) by (destruct k,h; discriminate || reflexivity).
  assert (Arg : In (Tmp n) (map arg_value args)) by exact (in_map arg_value _ _ ArgIn).
  pose proof (material _ _ _ _ _ _ _ _ _ _ _ _ Low B I Inv U (Plan [] nm_empty) Arg
    (LocatedBindings.inventory_in _ _ Def) Class) as Keep.
  destruct (SelectJumpInput.home _ _ x V F Low C _ _ Def Class Keep) as [Word Root].
  destruct k,h; try discriminate; cbn [mixed_argument argument_ok]; unfold integer_source,pointer_source;
    rewrite Word; try reflexivity.
  - apply orb_true_iff. now right.
  - now rewrite (Root eq_refl).
Qed.

(** In either call family, the source condition alone now decides
    whether the decoder, source comparison and argument checks pass. *)
Theorem source md x j eb off idx acts t q ws :
  valid md = Some true -> In x (items md) ->
  action x = Instruction j eb off (EPlain idx (PAbi acts)) -> In (AInvoke t q ws) acts ->
  let op := EPlain idx (PAbi acts) in
  exists b d args rest,
    nth_error (fn_blocks (fn x)) j = Some b /\
    SelectDirect.call_suffix b eb off = Call d (Global (MarkCall.symbol t)) args :: rest /\
    SelectPacket.unpack ws = Some args /\ forallb (mixed_argument x) args = true /\
    (SelectInvokeSource.accepts t rest d <-> exists out,
      match t with
      | TImplementation n s => SelectInvoke.decode_scalar op = Some (idx,out,n,s,args) /\
          ScalarSaved.direct_source (SelectDirect.call_suffix b eb off) (context x) out n args = true
      | TEntry n tag => SelectInvoke.decode_named (unmark op) = Some (idx,out,TEntry n tag,args) /\
          SelectInvoke.source_ok (SelectDirect.call_suffix b eb off) (SelectImportLane.binding_of (context x) out) n args = true end).
Proof.
  intros V M A Inv op.
  destruct (SelectInvokeSource.source _ _ _ _ _ _ _ _ _ _ V M A Inv) as (b & d & args & rest & B & S & _ & Test).
  destruct (SelectInvokeItems.source_at _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (_ & _ & _ & _ & b' & d' & xs & sig & c & tail & B' & S' & _ & _ & _ & _ & _ & _ & U & _).
  rewrite B in B'. injection B' as <-. rewrite S in S'. injection S' as _ <- _.
  destruct (arguments _ _ _ _ _ _ _ _ _ _ V M A Inv) as (ys & Y & Mixed). rewrite U in Y. injection Y as <-.
  exists b,d,args,rest. exact (conj B (conj S (conj U (conj Mixed Test)))).
Qed.

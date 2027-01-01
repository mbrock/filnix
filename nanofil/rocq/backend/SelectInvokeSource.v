(** The return channel decides whether a caller can cross a source
    location marker. We describe the accepted calls in terms of their
    original result and the next instruction in the source block. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitInst Regs Amd64StaticUsesLines
  Amd64Survives Amd64EmitAllocation Amd64Compiled LocatedBranch SelectDriver SelectLayout
  SelectAccessSource SelectFamilies SelectImportLane SelectInvoke SelectWindows.
From Backend Require SelectInvokeItems ScalarSaved SelectDirect SelectPacket MarkCall
  LocatedSlots Amd64WordCompiler Amd64EmitFrame SelectObligations SelectResult SelectCall Amd64Xmm.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition plain_tail t rest := match t with
  | TImplementation _ _ => True | TEntry _ _ => real_head rest end.

Inductive accepts (t : call_target) (rest : list inst) : call_result -> Prop :=
| void : plain_tail t rest -> accepts t rest CVoid
| word n : plain_tail t rest -> accepts t rest (CResult n W)
| long n : plain_tail t rest -> accepts t rest (CResult n L)
| pointer n : real_head rest -> accepts t rest (CResult n P)
| single n : real_head rest -> accepts t rest (CResult n Single)
| double n : real_head rest -> accepts t rest (CResult n Double)
| longs n m : real_head rest -> (exists f s, t = TImplementation f s) ->
    accepts t rest (CTuple [(n,L);(m,L)]).

Local Lemma arguments args : same_args args args = true.
Proof.
  induction args as [|[k v] args IH]; [reflexivity|]. cbn [same_args]. rewrite IH.
  assert (K : class_eqb k k = true) by now destruct k.
  rewrite K. destruct v; cbn [Validate.value_eqb]; unfold name_eqb; now rewrite ?term_eqb_refl,?Z.eqb_refl.
Qed.

Local Lemma width md x b n k f args : valid md = Some true -> In x (items md) ->
  In b (fn_blocks (fn x)) -> In (Call (CResult n k) (Global f) args) (b_insts b) ->
  proof_class k = false -> nm_find n (rc_class (context x)) = Some k.
Proof.
  intros V M. apply item_origin in M as (i & g & pl & rc & At & _ & Low & C & Here).
  apply SelectObligations.actions in Here as (a & -> & _). cbn [fn context]. intros B I K.
  assert (Def : In (n,k) (temp_defs g)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists (Call (CResult n k) (Global f) args). split; [exact I|now left]. }
  destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & Numbers & _ & Pass & Eq).
  rewrite Eq. exact (proj1 (Amd64EmitFrame.assigned_home _ _ _ _ _ _ _ _ _ (rc_framed rc) n k
    V (nth_error_In _ _ At) Low Numbers Pass Def K)).
Qed.

Local Lemma bare sy payload reads n d args sig s acts : call_symbol_signature d args = Some sig ->
  direct_target sy n sig = Some (TImplementation n s) ->
  lower_inst sy payload reads (FPlain (Call d (Global n) args)) = Some (PAbi acts) ->
  forall idx, unmark (EPlain idx (PAbi acts)) = EPlain idx (PAbi acts).
Proof.
  intros S T L idx. cbn [lower_inst] in L. rewrite S,T in L.
  unfold direct_target in T. destruct (nm_find n (sy_funcs sy)) eqn:F; [|discriminate].
  assert (No : small_copy sy n d args = None).
  { unfold small_copy,nm_mem. rewrite F.
    repeat match goal with |- context [match ?e with _ => _ end] => is_var e; destruct e; try reflexivity end;
      cbn [negb]; now rewrite !andb_false_r. }
  destruct (Abi.fast_result d) as [[q c]|]; [|discriminate]. cbv beta iota zeta in L.
  rewrite No in L. injection L as <-. reflexivity.
Qed.

Local Definition test t xs rc out args := match t with
  | TImplementation n _ => ScalarSaved.direct_source xs rc out n args
  | TEntry n _ => source_ok xs (binding_of rc out) n args end.

Local Lemma necessary t idx op rc d args rest out :
  decode_named op = Some (idx,out,t,args) ->
  test t (Call d (Global (MarkCall.symbol t)) args :: rest) rc out args = true -> accepts t rest d.
Proof.
  intros Dec Check.
  assert (Facts : d = binding_of rc out /\ (real_head rest \/
    (exists dest, out = General (SelectResult.Plain dest)) /\ (exists n s, t = TImplementation n s))).
  { destruct t; cbn [test MarkCall.symbol] in Check.
    - apply ScalarSaved.direct_source_spec in Check as (raw & E & H). injection E as -> ->. intuition eauto.
    - apply source_spec in Check as (raw & E & H). injection E as -> ->. auto. }
  destruct Facts as [-> H]. destruct out as [[[n|]|n]|[|] n|n m].
  - cbn [binding_of SelectResult.result_binding SelectCall.destination_result].
    destruct (temp_is_w rc n); [apply word|apply long]; destruct t; try exact I;
      destruct H as [H|[_ [? [? E]]]]; solve [exact H|discriminate].
  - constructor. destruct t; [exact I|]. destruct H as [H|[_ [? [? E]]]]; [exact H|discriminate].
  - constructor. destruct H as [H|[[a E] _]]; [exact H|discriminate].
  - constructor. destruct H as [H|[[a E] _]]; [exact H|discriminate].
  - constructor. destruct H as [H|[[a E] _]]; [exact H|discriminate].
  - rewrite (named_spec _ _ _ _ _ Dec) in Dec. cbn [decode_named named_op channels_of] in Dec.
    destruct t; [|discriminate].
    destruct H as [H|[[a Bad] _]]; [|discriminate].
    constructor; [exact H|eauto].
Qed.

Local Lemma distinct md f b n m g args : valid md = Some true -> In (IFunc f) md ->
  In b (fn_blocks f) -> In (Call (CTuple [(n,L);(m,L)]) g args) (b_insts b) -> name_eqb n m = false.
Proof.
  intros V F B I. pose proof (valid_temp_names _ _ V F) as D.
  apply in_split in B as (pre & post & B). apply in_split in I as (xs & ys & I).
  unfold temp_defs in D. rewrite B,flat_map_app,map_app,map_app in D.
  apply NoDup_app_remove_l,NoDup_app_remove_l in D. cbn [flat_map] in D.
  rewrite map_app in D. apply NoDup_app_remove_r in D. rewrite map_app in D. apply NoDup_app_remove_l in D.
  rewrite I,flat_map_app,map_app in D. apply NoDup_app_remove_l in D.
  cbn [flat_map inst_temp_defs app map fst] in D. apply NoDup_cons_iff in D as [Not _].
  destruct (name_eqb n m) eqn:E; [|reflexivity]. apply name_eqb_true in E. exfalso. apply Not. now left.
Qed.

Local Lemma head rest : real_head rest -> match rest with Loc _ _ :: _ => false | _ => true end = true.
Proof. destruct rest as [|i rest]; [reflexivity|]. destruct i; reflexivity || contradiction. Qed.

Local Lemma sufficient md x b idx t d args rest q c : valid md = Some true -> In x (items md) -> In (IFunc (fn x)) md ->
  In b (fn_blocks (fn x)) -> In (Call d (Global (MarkCall.symbol t)) args) (b_insts b) ->
  Abi.fast_result d = Some (q,c) -> SelectPacket.unpack (fast_args args) = Some args ->
  accepts t rest d -> exists out,
    decode_named (EPlain idx (PAbi (MarkCall.invokes t q (fast_args args) c))) = Some (idx,out,t,args) /\
    test t (Call d (Global (MarkCall.symbol t)) args :: rest) (context x) out args = true.
Proof.
  intros V M F B I R U A. destruct A as [H|n H|n H|n H|n H|n H|n m H [f [s ->]]].
  2,3: pose proof (width _ _ _ _ _ _ _ V M B I eq_refl) as K.
  7: pose proof (distinct _ _ _ _ _ _ _ V F B I) as E.
  all: cbv [Abi.fast_result result_ret return_protocol ret_kinds all_some map snd fst returned_float flat_map existsb fold_left app] in R; injection R as <- <-.
  all: eexists; split; [cbn [decode_named MarkCall.invokes]; rewrite ?E,?U; unfold name_eqb; rewrite ?term_eqb_refl,?U; reflexivity|].
  all: try destruct t; cbn [plain_tail] in H;
    cbn [test ScalarSaved.direct_source firstn source_ok MarkCall.symbol binding_of SelectResult.result_binding
      SelectCall.destination_result lane_class]; try unfold temp_is_w; rewrite ?K; cbn [same_result class_eqb];
    unfold name_eqb; rewrite !term_eqb_refl,arguments; try reflexivity; now apply head.
Qed.

(** The implementation path decodes the plan as it stands. The entry
    path first removes any markers that bracket a short copy. Neither
    path needs a separate hypothesis about names, widths or arguments. *)
Theorem source md x j eb off idx acts t q ws :
  valid md = Some true -> In x (items md) ->
  action x = Instruction j eb off (EPlain idx (PAbi acts)) -> In (AInvoke t q ws) acts ->
  let op := EPlain idx (PAbi acts) in
  exists b d args rest,
    nth_error (fn_blocks (fn x)) j = Some b /\
    SelectDirect.call_suffix b eb off = Call d (Global (MarkCall.symbol t)) args :: rest /\
    fast_args args = ws /\
    (accepts t rest d <-> exists out,
      match t with
      | TImplementation n s => decode_scalar op = Some (idx,out,n,s,args) /\
          ScalarSaved.direct_source (SelectDirect.call_suffix b eb off) (context x) out n args = true
      | TEntry n tag => decode_named (unmark op) = Some (idx,out,TEntry n tag,args) /\
          source_ok (SelectDirect.call_suffix b eb off) (binding_of (context x) out) n args = true end).
Proof.
  intros V M A Inv op.
  destruct (SelectInvokeItems.source_at _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (F & _ & _ & _ & b & d & args & sig & c & rest & B & S & I & _ & G & T & R & W & U & P & L).
  exists b,d,args,rest. split; [exact B|]. split; [exact S|]. split; [exact W|].
  rewrite S. subst ws. fold op in P. split.
  - intro Accept. destruct (sufficient _ _ _ idx _ _ _ _ _ _ V M F (nth_error_In _ _ B) I R U Accept)
      as (out & Dec & Check). exists out. rewrite <- P in Dec. destruct t as [n s|n tag]; split; try exact Check; try exact Dec.
    assert (Bare : unmark op = op) by exact (bare _ _ _ _ _ _ _ _ _ G T (L [] nm_empty) idx).
    rewrite Bare in Dec. unfold decode_scalar. now rewrite Dec.
  - intros [out H]. destruct t as [n s|n tag]; destruct H as [D Check].
    + eapply (necessary (TImplementation n s) idx op (context x) d args rest out); [|exact Check].
      unfold decode_scalar in D. destruct (decode_named op) as [[[[i dst] target] actual]|]; [|discriminate].
      destruct target; [|discriminate]. now injection D as -> -> -> -> ->.
    + exact (necessary _ _ _ (context x) d _ rest _ D Check).
Qed.

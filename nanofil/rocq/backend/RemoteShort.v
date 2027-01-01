(** A variadic adapter saves three registers before it checks the
    packet size. A short packet reaches the reporter without making
    a snapshot or entering the private body. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout EmitObject Amd64Word Amd64Machine Amd64Memory Amd64Step Amd64Asm
 Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditDecode Amd64AuditEffect Amd64AuditDecodeProof
 Amd64LoopGuard Gimso SelectRep SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews
 SelectStubFrame SelectRoutes PointerPath PointerStop.
From Backend Require Refusal SelectVariadicSave SelectVariadicRoute SelectGenericPosition SelectDynamicForm
 SelectVariadicDepth SelectExternal GenericMiss BackingStep FromMiss ImageRoutes ImagePolicy BufferEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable rel : id -> string -> option Z.
Variable j : id.
Variable c : function_call.
Let B := files j.
Let s := call_machine c.
Let safe := path files locate rel j c.

Lemma save pc u name r :
  let x := ins "push" "q" [reg name] in
  nth_error (code B) pc = Some x -> file_decode (code B) x = Some (Extra (PushReg r)) ->
  foreign files locate rel j x u = None -> routed_line files locate rel j x = x ->
  8 <= stack u <= stack s -> limit s - stack_slack <= stack u - 8 -> accessible S64 (stack u-8) u = true ->
  (forall v, stack v = stack u - 8 -> mapped v = mapped u -> get_reg S64 RDX v = get_reg S64 RDX u -> safe (S pc) v) -> safe pc u.
Proof.
  intros x At Dec Stay Same Range Floor Map Next.
  eapply silent; [exact At|exact Dec|eapply access; [exact At|exact Dec|apply write;assumption]|].
  intro h. exists (S pc),(pushed u (stack u-8) (get_reg S64 r u)).
  assert (SP : wrap S64 (stack u-8) = stack u-8) by
    (apply wrap_small; pose proof (get_reg_range S64 RSP u); unfold stack in *; lia).
  split.
  - unfold FunctionImage.step. unfold x,ins in *. rewrite Stay,Same. cbn zeta. fold B.
    rewrite (extra_decoded _ _ _ _ _ _ Dec). cbn [extra_step]. fold (stack u). now rewrite SP,Map.
  - apply Next; [|reflexivity|reflexivity]. change (wrap S64 (wrap S64 (stack u-8)) = stack u-8). now rewrite SP.
Qed.

Lemma compare pc u fail need dst :
  nth_error (code B) pc = Some (ins "cmp" "q" [imm need;reg "rdx"]) ->
  nth_error (code B) (S pc) = Some (ins0 "jb" [sym fail]) ->
  label_pc (code B) fail = Some dst -> placed_at (code B) dst (tl (short_args fail need)) ->
  0 <= need < 2147483648 -> get_reg S64 RDX u < need -> 8 <= stack u <= stack s ->
  limit s - stack_slack <= stack u - 8 -> label_pc (code B) "filc_cc_args_check_failure" = None ->
  (forall r v, nth_error (code B) r = Some Refusal.reporter -> foreign files locate rel j Refusal.reporter v = None) -> safe pc u.
Proof.
  intros Cmp Branch Label End Small Few Range Floor External Stay.
  assert (Fits : fits_signed S32 need = true) by (apply fits_signed_iff; change (-2147483648 <= need < 2147483648);lia).
  assert (Dec : audit_decode (ins "cmp" "q" [imm need;reg "rdx"]) = Some (Ordinary (IBinary BCmp S64 (SImm need) RDX))).
  { lazy -[fits_signed]. now rewrite Fits. }
  unfold ins in Dec. eapply basic with (e:=Ordinary (IBinary BCmp S64 (SImm need) RDX)); [exact Cmp| | |reflexivity|].
  - unfold file_decode. cbn [local_call helper_form extra_decode ins]. now rewrite Dec.
  - unfold foreign,destination. fold B. unfold file_decode. cbn [helper_form local_call extra_decode ins]. rewrite Dec. now split.
  - intro h. set (v := set_flags h (binary_flags BCmp S64 (get_reg S64 RDX u) need) u).
    exists (S pc),v. split.
    { unfold file_step. cbn [ins local_call extra_decode helper_form is_ret]. rewrite (audit_decode_sound _ _ _ _ _ Dec).
      cbn [audit_step Amd64Step.step source_value]. now rewrite (wrap_small S64 need ltac:(change (0 <= need < 2^64); lia)). }
    eapply basic; [exact Branch|reflexivity|split;reflexivity|reflexivity|]. intro h2.
    exists dst,v. split.
    + change (option_map (fun z => (Go z,v)) (resume_pc (code B) (S (S pc)) (if get_reg S64 RDX u <? need then Some fail else None)) = Some (Go dst,v)).
      unfold resume_pc. now rewrite (proj2 (Z.ltb_lt _ _) Few),Label.
    + exact (PointerStop.tail files locate rel j c dst v fail need End Small Range Floor External Stay).
Qed.

Theorem short pc u name need ws res :
  placed_at (code B) pc (tl (tl (tl (variadic_adapter name (name ++ ".body")%string need ws res)))) ->
  Amd64Labels.unique_labels (code B) = true -> 0 <= need < 2147483648 -> get_reg S64 RDX u < need ->
  32 <= stack u <= stack s -> limit s - stack_slack <= stack u - 32 ->
  (forall p, stack u-24 <= p <= stack u-8 -> accessible S64 p u = true) ->
  label_pc (code B) "filc_cc_args_check_failure" = None ->
  (forall r v, nth_error (code B) r = Some Refusal.reporter -> foreign files locate rel j Refusal.reporter v = None) -> safe pc u.
Proof.
  intros Lines Unique Small Few Range Floor Map External Stay.
  destruct (SelectVariadicRoute.split_adapter name need ws res) as [Split [mid Tail]].
  rewrite Split in Lines. destruct (placed_split _ _ _ _ Lines) as [Head More].
  destruct (placed_cons _ _ _ _ More) as [_ Rest]. rewrite Tail in Rest.
  destruct (placed_split _ _ _ _ Rest) as [_ Report]. destruct (placed_cons _ _ _ _ Report) as [Mark End].
  pose proof (local_target _ _ _ Unique Mark) as Label.
  cbn [SelectVariadicSave.check SelectVariadicSave.saves app] in Head.
  destruct (placed_cons _ _ _ _ Head) as [X T]. destruct (placed_cons _ _ _ _ T) as [Y T1].
  destruct (placed_cons _ _ _ _ T1) as [Z T2]. destruct (placed_cons _ _ _ _ T2) as [Cmp T3].
  destruct (placed_cons _ _ _ _ T3) as [Branch _].
  eapply save with (r:=RBX); [exact X|reflexivity|reflexivity|reflexivity|lia|lia|apply Map;lia|].
  intros v V M R. eapply save with (r:=R12); [exact Y|reflexivity|reflexivity|reflexivity|lia|lia| |].
  { unfold accessible. rewrite M. apply Map. lia. }
  intros t Tsp N S0. eapply save with (r:=R13); [exact Z|reflexivity|reflexivity|reflexivity|lia|lia| |].
  { unfold accessible. rewrite N,M. apply Map. lia. }
  intros w W _ R0. eapply compare; [exact Cmp|exact Branch|exact Label|exact End|exact Small|lia|lia|lia|exact External|exact Stay].
Qed.

(** The machine checks the byte count at the public label. The
    caller's loan covers the three saves and the reporter call. *)
Theorem refused {extra} units V L i p u q D how d a site cfg F tag result :
  image_linked files locate units rel -> direct_services files locate V -> built B ->
  BackingStep.stack_backed c ->
  GenericMiss.generic_entry_roots files locate rel V L extra i p u j q D c how d a site cfg F ->
  (forall t need ws res, Abi.public_object (call_function a) = Some (FastAndGeneric t need ws res) -> t <> tag) ->
  SelectDynamicForm.path_facts (program B) tag (site_args site) result (site_name site) (call_function a) ->
  (List.length (site_args site) < List.length (fn_params (call_function a)))%nat -> safe q (call_machine a).
Proof.
  intros Linked Services (_ & _ & Built & Env) Backing Ask Miss Facts Short.
  assert (Checked : SelectFunctionGet.function_ok (program B) (site_name site) = true /\
    exists need ws res, need = 8 * Z.of_nat (List.length (fn_params (call_function a))) /\ need < 2147483648 /\
    (Abi.public_object (call_function a) = Some (GenericOnly need ws res) \/
     exists t, Abi.public_object (call_function a) = Some (FastAndGeneric t need ws res))).
  { destruct Facts as [(need & ws & res & Obj & _ & _ & Ok & Cases)|(t & need & ws & res & pl & Obj & _ & Cases)].
    - destruct Cases as [(_ & Fits & _)|(pl & rc & im & _ & _ & _ & _ & Len & _)]; [|lia].
      split; [exact Ok|]. exists need,ws,res. split; [|auto].
      unfold Abi.public_object in Obj. destruct (Abi.adapter_return _); [|discriminate].
      destruct (variadic_func _); [injection Obj as <- _ _; now rewrite Zlength_correct,length_map|].
      destruct (Abi.signature _ _) as [sg|]; [|discriminate]. destruct (Z.eqb sg Abi.never_signature); [|discriminate].
      injection Obj as <- _ _. now rewrite Zlength_correct,length_map.
    - rewrite (proj2 (Z.eqb_neq _ _) (Miss _ _ _ _ Obj)) in Cases.
      destruct Cases as (rc & _ & _ & Ok & _ & _ & Fits & _). split; [exact Ok|]. exists need,ws,res.
      assert (Size : need = 8 * Z.of_nat (List.length (fn_params (call_function a)))).
      { unfold Abi.public_object in Obj. destruct (Abi.adapter_return _); [|discriminate].
        destruct (variadic_func _); [discriminate|]. destruct (Abi.signature _ _) as [sg|]; [|discriminate].
        destruct (Z.eqb sg Abi.never_signature); [discriminate|]. injection Obj as _ <- _ _. now rewrite Zlength_correct,length_map. }
      split; [exact Size|]. split; [destruct Fits as [[_ H]|[H _]];lia|right;now exists t]. }
  destruct Checked as (Ok & need & ws & res & Size & Fits & Obj).
  destruct Ask as (_ & _ & _ & (_ & Push & _) & _ & xs & f & label & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & Found & Name & _ & Label & Pc & Raw & _ & _ & Generic & Enter & _ & Floor).
  assert (Fn : call_function a = f) by now rewrite Raw. rewrite Fn in Size,Obj,Short.
  assert (Outside : label_pc (code B) "filc_cc_args_check_failure" = None) by (eapply SelectExternal.compiled_external; [exact Built|reflexivity]).
  destruct Built as (os & Emit & Eq & Unique).
  unfold find_fn in Found. fold B in Found,Pc. rewrite (proj1 (Gimso.environment_base _ _ _ Env)) in Found.
  assert (Direct : find_direct (site_name site) (program B) = Some (Semantics.Defined f)).
  { unfold SelectFunctionGet.function_ok in Ok. destruct (Abi.getter_target _ _); try discriminate.
    destruct (find_direct _ _); [exact Found|discriminate]. }
  pose proof Unique as Uniq. rewrite Eq in Uniq.
  destruct (BackingStep.push _ _ _ _ _ _ _ Backing Generic Enter) as (Low & Sep & Map).
  destruct Generic as [(_ & _ & Base & _ & Less & _) _].
  destruct Enter as (_ & Above & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Len & Rdx & _).
  rewrite Base in Lim. unfold buffer_args in Len,Rdx. rewrite length_map in Len,Rdx.
  pose proof (proj2 (proj2 (SelectVariadicDepth.mixed_depth _ Len))) as Depth.
  assert (Same : limit (call_machine a) = limit u).
  { rewrite Raw in Above,Sep |- *. exact (proj2 (FromMiss.pushed _ _ Push Above Sep)). }
  change (0 <= limit (call_machine a) - stack_slack) in Low.
  unfold stack_slack in Low.
  assert (Pages : forall h, stack (call_machine a)-24 <= h <= stack (call_machine a)-8 -> accessible S64 h (call_machine a) = true).
  { intros h Range. apply all_mapped_spec. intros z Z. change (0 <= z < 8) in Z. apply Map. left.
    change (limit (call_machine a) - stack_slack <= h + z < stack (call_machine a) + 8). unfold stack_slack. lia.
  }
  assert (Local : forall r v, nth_error (code B) r = Some Refusal.reporter -> foreign files locate rel j Refusal.reporter v = None).
  { intros r v Call. pose proof (ImageRoutes.runtime files locate units rel V j Linked (Services j) r _ v Call Outside eq_refl) as Stay.
    unfold ImagePolicy.leaves in Stay. unfold Refusal.reporter. destruct (foreign _ _ _ _ _ _); [discriminate|reflexivity]. }
  unfold BufferEntry.label in Label. destruct Obj as [Obj|[t Obj]]; rewrite Obj,Name in Label; injection Label as <-.
  - destruct (SelectGenericPosition.variadic_position os _ _ _ _ _ _ Emit Uniq Ok Direct Obj) as (_ & pos & At & Lines & _).
    rewrite <- Eq in At,Lines. assert (pos = q) by (injection (eq_trans (eq_sym At) Pc); auto). subst pos.
    refine (short q (call_machine a) _ need ws res Lines Unique _ _ _ _ Pages Outside Local); unfold s,stack_slack; lia.
  - destruct (SelectGenericPosition.position os _ _ _ _ _ _ _ Emit Uniq Ok Direct Obj) as (_ & pos & At & Lines & _).
    rewrite <- Eq in At,Lines. assert (pos = q) by (injection (eq_trans (eq_sym At) Pc); auto). subst pos.
    refine (PointerStop.short files locate rel j c q (call_machine a) _ need ws res Lines Unique _ _ _ _ (Pages _ _) Outside Local); unfold stack_slack; lia.
Qed.
End Image.

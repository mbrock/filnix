(** The adapter writes the result into the thread buffer. The thunk
    checks the size before it reads either half. A void caller skips
    both the size check and the loads. *)
From Backend Require BufferedBase BufferedPins BufferedSegment FixedSender BufferedOrigin SelectResult
  SelectIndirectLink BufferEntry RootSegment EmitThunk.
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitThunk Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditEffect Amd64AuditDecodeProof Amd64AllocatedHome Amd64StaticUsesLines Amd64File
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectCall
  SelectPanic SelectInline SelectSpanGuard SelectJump SelectPacket SelectGenericRead
  Amd64Labels Amd64LoopGuard SelectRoutes EmitObject.
From Backend Require Import SelectRouting SelectInv SelectThunkRead.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Section Tail.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code}
  (a : addresses rt code) (route : routing a) (c : function_call) (ge : genv)
  (lo : layout) (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (l : lconfig).
Context (public : function_call) (apc : nat) (Local : local_exit result) (Pair : BufferedBase.root public c)
  (Addr : line_at a (caller_pc (call_machine c)) = Some apc).
Let run := run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep public.
Let s := call_machine c.
Lemma place (post : option target -> lconfig -> machine -> Prop) last start
  (exit_at : forall dst l v j, lreachable ge lo start l -> post dst l v -> SelectFragment.destination code last dst j -> run (cut j) l j v)
  lines pc here u : stays_on route lines -> lreachable ge lo start here -> placed_at code pc lines -> pc + List.length lines = last ->
  (forall j, pc < j < last -> cut j = false) -> fragment result a c ge lo post lines pc here u ->
  run (match lines with [] => cut pc | _ => false end) here pc u.
Proof.
  intros Stay Reach At Len Inside F.
  exact (RootSegment.placed_local route public ge lo cut rep post last start exit_at lines pc here u Stay Reach At Len Inside
    (BufferedSegment.adapter_fragment Local public c a ge lo post lines pc here u apc Pair Addr F)).
Qed.

(** The jump target follows the label at the end of the size check.
    Uniqueness rules out an earlier label with the same name. *)
Lemma checked_words pc v out retok dst (pair : bool) x low :
  let prefix := [ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym out]] ++ rets_check 8 retok in
  let tail := thunk_reg_loads (if pair then [128%Z;384%Z] else [128%Z]) ["rdx";"rcx"] ++ finish out in
  unique_labels code = true -> placed_at code pc (prefix ++ tail) ->
  (forall j, pc <= j < pc + List.length (prefix ++ tail) -> cut j = false) ->
  inline_space c -> backed c v -> get_reg S64 RBX v = tls s -> label_pc code out = Some dst ->
  Z.land (get_reg S8 RAX v) 1 = 0%Z -> (8 <= get_reg S64 RDX v < 2^64)%Z ->
  read_at S64 (bytes v) (tls s + offset false 0)%Z = x ->
  read_at S64 (bytes v) (tls s + offset true 0)%Z = low ->
  (forall h g k, run (cut dst) l dst (cleared k (words pair x low
    (set_flags g (binary_flags BCmp S64 (get_reg S64 RDX v) 8) (tested h v))))) -> run (cut pc) l pc v.
Proof.
  intros prefix tail Unique Here Inside Space Back Base Exit Clear Size Data Shadow Done.
  destruct (placed_split _ _ _ _ Here) as [First Rest].
  assert (Label : label_pc code retok = Some (pc + List.length prefix)).
  { assert (E : exists pre, prefix = pre ++ [label retok]).
    { exists (firstn 9 prefix). reflexivity. }
    destruct E as [pre E]. rewrite E in First |- *.
    destruct (placed_split _ _ _ _ First) as [_ Last].
    destruct (placed_cons _ _ _ _ Last) as [At _].
    rewrite length_app. cbn [List.length]. rewrite Nat.add_1_r,Nat.add_succ_r. now apply local_target. }
  rewrite length_app,Nat.add_assoc in Inside.
  rewrite Inside by (change (List.length prefix) with 10; lia).
  destruct (placed_split code pc (firstn 4 prefix) (skipn 4 prefix) First) as [Check _].
  refine (place _ _ l _ _ _ _ _
    _ (rt_refl _ _ _) Check eq_refl _ (checked_size a c ge lo l pc v out retok _ Clear Size Label)).
  - intros t q u j _ (-> & -> & h & g & ->) Eq. cbn in Eq. rewrite Label in Eq. injection Eq as <-.
    set (z := set_flags g (binary_flags BCmp S64 (get_reg S64 RDX v) 8) (tested h v)).
    change (run (cut (pc + List.length prefix)) l (pc + List.length prefix) z).
    replace (cut (pc + List.length prefix)) with (match tail with [] => cut (pc + List.length prefix) | _ => false end)
      by (destruct tail; [reflexivity|symmetry; apply Inside; cbn [List.length]; lia]).
    refine (place _ _ l _ _ _ _ _
      _ (rt_refl _ _ _) Rest eq_refl _ (read_words a c ge lo l _ z out dst pair x low Space Back Base Exit Data Shadow)).
    + intros t q u j _ (-> & -> & k & ->) Eq. cbn in Eq. rewrite Exit in Eq. injection Eq as <-. apply Done.
    + destruct pair; intros i Member u;
        repeat (destruct Member as [<-|Member]; [apply ordinary_here; discriminate|]); contradiction.
    + intros. apply Inside. lia.
  - intros i [<-|[<-|[<-|[<-|[]]]]] u; apply ordinary_here; discriminate.
  - intros. apply Inside. cbn [prefix firstn rets_check app List.length] in *. lia.
Qed.

(** The thunk returns each half in its usual register. The caller
    will release its outgoing arguments before copying either half. *)
Theorem thunk_result pc v out retok exc dst caller d res srcs x low :
  let need := fst (Abi.generic_result (SelectResult.result_binding caller d)) in
  let lines := [ins "test" "b" [imm 1;reg "al"]] ++
    thunk_generic_return Plan.Registers (ar_channel res) need srcs out retok exc in
  Abi.adapter_return (SelectResult.result_type caller d) = Some res ->
  channel_offsets (ar_copies res) = Some srcs -> unique_labels code = true ->
  placed_at code pc lines -> (forall j, pc <= j < pc + List.length lines -> cut j = false) ->
  inline_space c -> backed c v -> get_reg S64 RBX v = tls s -> label_pc code out = Some dst ->
  Z.land (get_reg S8 RAX v) 1 = 0%Z -> SelectIndirectLink.result_space (SelectResult.result_binding caller d) v ->
  read_at S64 (bytes v) (tls s + offset false 0)%Z = x ->
  read_at S64 (bytes v) (tls s + offset true 0)%Z = low ->
  (forall t, bytes t = bytes v -> mapped t = mapped v -> get_reg S64 RBP t = get_reg S64 RBP v ->
    (forall r, In r [R13;R14;R15;RBX;R12] -> get_reg S64 r t = get_reg S64 r v) ->
    get_reg S64 RAX t = 0%Z ->
    (match d with SelectResult.Plain None => True
     | SelectResult.Plain (Some _) => get_reg S64 RDX t = wrap S64 x
     | SelectResult.Pair _ => get_reg S64 RDX t = wrap S64 x /\ get_reg S64 RCX t = wrap S64 low end) ->
    run (cut dst) l dst t) -> run (cut pc) l pc v.
Proof.
  intros need lines Res Offsets Unique Here Inside Space Back Base Exit Clear Size Data Shadow Done.
  unfold lines,need,SelectResult.result_type,SelectResult.result_binding,destination_type,destination_result in *.
  destruct d as [[n|]|n].
  - destruct (temp_is_w caller n); injection Res as <-; injection Offsets as <-;
      refine (checked_words pc v out retok dst false x low Unique Here Inside Space Back Base Exit Clear Size Data Shadow _);
      intros h g k; apply Done; try reflexivity; try solve [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity];
      unfold cleared,words; rewrite get_reg_set_flags,get_set_reg_other,get_set_reg_same by easy; reflexivity.
  - injection Res as <-. injection Offsets as <-.
    assert (Run : fragment result a c ge lo
      (fun t next u => t = Some (Named out) /\ next = l /\ exists h k, u = cleared k (tested h v))
      ([ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym out]] ++ finish out) pc l v).
    { apply result_test; [exact Clear|]. intro h. apply success_flag. intro k.
      eapply jump_line; [now exists dst|apply rt_refl|]. split; [reflexivity|]. split; [reflexivity|now exists h,k]. }
    rewrite Inside by (cbn; lia).
    refine (place _ _ l _ _ _ _ _
      _ (rt_refl _ _ _) Here eq_refl _ Run).
    + intros t q u j _ (-> & -> & h & k & ->) Eq. cbn in Eq. rewrite Exit in Eq. injection Eq as <-.
      apply Done; try reflexivity; try exact I; intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity.
    + intros i [<-|[<-|[<-|[<-|[]]]]] u; apply ordinary_here; discriminate.
    + intros. apply Inside. lia.
  - injection Res as <-. injection Offsets as <-.
    refine (checked_words pc v out retok dst true x low Unique Here Inside Space Back Base Exit Clear Size Data Shadow _).
    intros h g k. apply Done; try reflexivity; try solve [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity].
    unfold cleared,words. split; rewrite get_reg_set_flags; repeat rewrite get_set_reg_other by discriminate;
      now rewrite get_set_reg_same by easy.
Qed.
End Tail.
From Backend Require Import Asm Plan Abi Layout Regs EmitObject Amd64Word Amd64Machine Amd64File
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Gimso SelectRep SelectReturn SelectDriver
  SelectOutsideForm SelectImportSegment SelectImportPacket SelectNamedSpan SelectLibrary SelectImportResult.
From Backend Require Import SelectIndirectLink SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Theorem receive {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) (mode : SelectRouting.routing a) c ge rep l pc v exit (label : string) rc d res srcs inner K m ro o k :
  forall public apc original, local_exit result -> BufferedBase.setup original md public c -> line_at a (caller_pc (call_machine c)) = Some apc ->
  let cut := cuts os md in let run := SelectRouting.run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) cut rep public in
  Abi.adapter_return (SelectResult.result_type rc d) = Some res -> channel_offsets (ar_copies res) = Some srcs ->
  unique_labels (output_lines os) = true -> label_pc (output_lines os) (label ++ ".out") = Some exit ->
  straight md os pc (returning_at label (SelectResult.result_binding rc d) res srcs) ->
  FixedSender.backed public v -> get_reg S64 RBX v = tls (call_machine public) ->
  tls (call_machine inner) = tls (call_machine public) -> fn_ret (call_function inner) = SelectResult.result_type rc d ->
  Z.land (get_reg S8 RAX v) 1 = 0%Z ->
  (exists body, library_payload w K m ro inner v (SelectResult.result_binding rc d) body o) ->
  (forall t, bytes t = bytes v -> mapped t = mapped v -> get_reg S64 RBP t = get_reg S64 RBP v ->
    (forall r, In r [R13;R14;R15;RBX;R12] -> get_reg S64 r t = get_reg S64 r v) ->
    caller_registers m t K ro (SelectResult.result_type rc d) k o ->
    (forall p, o = Ret (WPtr p) -> home_lower w K m ro t (get_reg S64 RCX t) (ptr_cap p)) ->
    run (cut exit) l exit t) -> run (cut pc) l pc v.
Proof.
  intros public apc original Local Start Addr cut run Res Off Unique Exit [Here Inside] Mapped BX TLS Kind
    Clear (body & Size & x & low & cap & [Data Shadow] & Root & Raw & Value) Done.
  pose proof (BufferedBase.private_root _ _ _ _ Start) as Pair.
  pose proof (BufferedPins.backing _ _ _ _ Start v Mapped) as Back.
  pose proof Pair as (_ & _ & T & Lim & _).
  assert (Space : inline_space c).
  { pose proof (proj1 Pair) as Below.
    destruct (proj1 (proj2 (proj2 (proj2 (proj2 (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Start))))))) as [Top Pages].
    unfold inline_space,cc. rewrite T,Lim. split; [exact Top|]. intros i X.
    destruct (Pages i X) as [Page Apart]. split; [|lia].
    rewrite (BufferedBase.loan _ _ _ _ Start i ltac:(unfold BufferedOrigin.lent; rewrite (proj1 (BufferedBase.public _ _ _ _ Start)); right; now right)). exact Page. }
  rewrite <- T in BX,TLS.
  rewrite TLS in Data,Shadow.
  refine (thunk_result a mode c ge (layout_of md) cut rep l public apc Local Pair Addr pc v (label ++ ".out")%string (label ++ ".retok")%string
    (label ++ ".exc")%string exit rc d res srcs x low Res Off Unique Here Inside Space Back BX Exit Clear Size Data Shadow _).
  intros t Bytes Map BP Regs Zero Words.
  assert (Home : home_lower w K m ro t low cap).
  { eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|]. intros p _. now rewrite Bytes,Map. }
  assert (X : wrap S64 x = x) by (rewrite <- Data; apply wrap_small,read_at_range).
  assert (Lw : wrap S64 low = low) by (rewrite <- Shadow; apply wrap_small,read_at_range).
  destruct d as [[q|]|q]; cbn [SelectResult.result_binding destination_result] in Value; subst o;
    apply (Done t Bytes Map BP Regs).
  - cbn [SelectResult.result_type destination_type]. destruct (temp_is_w rc q).
    + right. split; [reflexivity|]. split; [exact Zero|]. rewrite X in Words. rewrite <- Words.
      cbn [SelectAdapterStep.receive]. unfold get_reg. now rewrite wrap_narrower by (cbn; lia).
    + left. exact (conj Zero Words).
  - intros p. destruct (temp_is_w rc q); discriminate.
  - now left.
  - discriminate.
  - rewrite X,Lw in Words. destruct Words as [A B]. rewrite <- B in Home.
    left. exact (conj Zero (conj A (proj1 (SelectRetained.home_evidence _ _ _ _ _ _ _ Home)))).
  - intros p [= <-]. rewrite Lw in Words. now rewrite (proj2 Words).
Qed.

(** The IR needs an address for its copy of the arguments. Only the
    runtime can supply it. We follow the processor to the call that
    makes the copy before we advance the IR. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard
  Amd64AuditCompiler Amd64Compiled Located Gimso SelectRep SelectStack SelectFile SelectDriver
  SelectFragment SelectRuntime SelectImport SelectRoutes SelectPacket SelectGenericPosition
  SelectFunctionGet SelectGenericSend SelectGenericSetup SelectStubPrefix SelectNamedGetter
  SelectNamedSend SelectVariadicSave SelectRouting SelectLayout SelectThunkPacket SelectAdapterCall.
From Backend Require SelectPromotion SelectTrace SelectInv SelectPair SelectImportRun ImageLibraryLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition helper := ins0 "call" [plt SelectPromotion.helper].
Definition rest name need ws res := skipn 11 (variadic_adapter name (name ++ ".body") need ws res).

Lemma split_adapter name need ws res :
  let start := check (name ++ ".short") need in
  let body := variadic_adapter name (name ++ ".body") need ws res in
  tl (tl (tl body)) = start ++ helper :: rest name need ws res /\
  exists middle, rest name need ws res = middle ++ short_args (name ++ ".short") need.
Proof.
  unfold rest,variadic_adapter. cbn zeta. destruct (typed_locations _ _) as [[ls ns] nx]. split; [reflexivity|].
  rewrite skipn_app. cbn [List.length Nat.sub skipn]. repeat rewrite app_assoc. eexists. reflexivity.
Qed.

Lemma to_helper {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) c ge (mode : routing a) rep l dst mid R args xs name need ws res :
  let lo := layout_of md in let code := output_lines os in let cut := cuts os md in let s := call_machine c in
  let run := run_by mode FileCall.owned result ge lo cut rep c in
  let tail := rest name need ws res in
  let body := tl (tl (tl (variadic_adapter name (name ++ ".body") need ws res))) in
  unique_labels code = true -> ready w md c -> backed c mid -> reaches mode c dst mid ->
  24 <= stack mid <= stack s -> limit s - stack_slack <= stack mid - 24 ->
  tls mid = tls s -> get_reg S64 RDX mid = 8 * Z.of_nat (List.length args) ->
  packet_at c R mid 0 args xs -> (List.length args <= 32)%nat -> 0 <= need <= 8 * Z.of_nat (List.length args) ->
  placed_at code dst body -> (forall j, (dst <= j < dst + List.length body)%nat -> cut j = false) ->
  (forall t at_call, protected mid t -> tls t = tls s -> get_reg S64 RBX t = tls s ->
    get_reg S64 RSI t = 8 * Z.of_nat (List.length args) -> packet_at c R t 0 args xs ->
    reaches mode c at_call t -> nth_error code at_call = Some helper ->
    placed_at code (S at_call) tail -> (forall j, (S at_call <= j < S at_call + List.length tail)%nat -> cut j = false) ->
    run false l at_call t) -> run (cut dst) l dst mid.
Proof.
  intros lo code cut s run tail body Unique Ready Map Path Range Low TLS Len Packet Count Enough Body Inside Next.
  unfold body in Body,Inside. destruct (split_adapter name need ws res) as [Split [middle Short]].
  rewrite Split in Body,Inside. fold tail in Body,Inside,Short. set (start := check (name ++ ".short") need) in *.
  destruct (placed_split _ _ _ _ Body) as [Prefix More]. destruct (placed_cons _ _ _ _ More) as [Call Rest].
  set (at_call := (dst + List.length start)%nat) in *. rewrite length_app in Inside. cbn [List.length] in Inside.
  assert (Fail : exists p, label_pc code (name ++ ".short") = Some p).
  { rewrite Short in Rest. destruct (placed_split _ _ _ _ Rest) as [_ Report].
    eexists. exact (local_target _ _ _ Unique (proj1 (placed_cons _ _ _ _ Report))). }
  destruct Fail as [failure Mark].
  set (post := fun (d : option target) next t => d = None /\ next = l /\ protected mid t /\ tls t = tls s /\
    get_reg S64 RBX t = tls s /\ get_reg S64 RSI t = 8 * Z.of_nat (List.length args)).
  assert (Check : fragment result a c ge lo post start dst l mid).
  { eapply checked; [fold s; lia|fold s; lia| |lia|lia|exact Mark|].
    - intros p P. apply (SelectTrace.stack_word _ _ _ _ _ Ready Map); fold s; lia.
    - intros t Saved T B I. unfold post. rewrite <- TLS,<- Len. exact (conj eq_refl (conj eq_refl (conj Saved (conj T (conj B I))))). }
  rewrite Inside by lia.
  assert (Stay : stays_on mode start) by (apply ImageLibraryLines.plain; reflexivity).
  refine (SelectInv.placed_local mode c ge lo cut rep _ at_call l _ _ dst l mid
    Stay (rt_refl _ _ _) Prefix eq_refl ltac:(intros; apply Inside; unfold at_call in *; lia)
    (SelectImportRun.follows_by md os a ge c (result:=result) mode post _ _ _ _ _ Stay Prefix eq_refl Path Check)).
  intros d next t j _ [[-> [-> (Saved & T & B & I)]] Reached] D. change (j = at_call) in D. subst j.
  rewrite Inside by (unfold at_call; lia).
  apply (Next t at_call Saved T B I); [|now apply Reached|exact Call|exact Rest|intros; apply Inside; unfold at_call in *; lia].
  eapply move_packet with (c:=c) (u:=mid); [reflexivity| |lia|lia|exact Packet].
  intros p Hit. apply (proj1 (proj2 (proj2 Saved))). pose proof (proj2 (proj2 (initial_cc _ _ _ Ready) p Hit)) as Away.
  fold s in Away. lia.
Qed.

Theorem route {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) c ge (mode : routing a) rep l pc entry alloc rc parent before e R args xs zs n g v need ws res :
  let lo := layout_of md in let code := output_lines os in let cut := cuts os md in let s := call_machine c in
  let run := run_by mode FileCall.owned result ge lo cut rep c in
  let name := impl_symbol 0 (name_text n) in let sp := stack entry in let bottom := sp-24-alloc in
  let last := (pc + List.length (lines args))%nat in let tail := rest name need ws res in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  honest w rt -> ready w md c -> variadic_link w md a n g -> variadic_site md n g ->
  function_ok md n = true -> Abi.public_object g = Some (GenericOnly need ws res) ->
  guarded w s entry bottom (lc_mem l) n zs v -> backed c entry ->
  8 + 8*Z.of_nat (List.length zs) <= alloc <= stack_slack ->
  32 <= bottom -> limit s - stack_slack <= bottom-32 -> sp+8 <= stack s ->
  packed rc parent before e R args xs zs -> (List.length args <= 32)%nat ->
  0 <= need <= 8 * Z.of_nat (List.length args) -> reaches mode c pc v ->
  placed_at code pc (lines args) -> (last < List.length code)%nat ->
  (forall j, (pc <= j < last)%nat -> cut j = false) ->
  (forall u dst, line_at a (word_at u (effective_address (mkAddress RSI 8) u)) = Some dst -> stays mode generic_line u) ->
  (forall mid t at_call, sent c entry alloc R args xs (address_of a last) mid ->
    protected mid t -> tls t = tls s -> get_reg S64 RBX t = tls s ->
    get_reg S64 RSI t = 8 * Z.of_nat (List.length args) -> packet_at c R t 0 args xs ->
    reaches mode c at_call t -> nth_error code at_call = Some helper ->
    placed_at code (S at_call) tail -> (forall j, (S at_call <= j < S at_call + List.length tail)%nat -> cut j = false) ->
    run false l at_call t) -> run (cut pc) l pc v.
Proof.
  intros lo code cut s run name sp bottom last tail Built Unique H Ready Links Site Ok Object Guard Back Fit Low Floor Top Pack Count Enough Reach Here Bound Clear LocalTarget Next.
  destruct (variadic_position _ _ _ _ _ _ _ Built Unique Ok (proj1 Site) Object) as (Used & dst & Label & Body & Inside).
  fold code name cut in Body,Inside,Label.
  assert (Index : (dst < List.length code)%nat).
  { rewrite (proj1 (split_adapter _ _ _ _)) in Body. destruct (placed_cons _ _ _ _ Body) as [First _].
    apply nth_error_Some. congruence. }
  assert (Size : (pc < last)%nat) by (unfold last,lines; rewrite length_app; cbn [List.length]; lia).
  assert (Nonempty : lines args <> []) by (intro E; unfold last in Size; rewrite E in Size; cbn in Size; lia).
  pose proof (send_run (result:=result) w md a c lo l ge pc entry alloc rc parent before e R args xs zs n g dst v
    H Ready Links Site Label Used Index Bound Guard Back Fit ltac:(lia) ltac:(fold s; lia) Top Pack Count) as Send.
  assert (End : (pc + List.length (setup args) < last)%nat) by (unfold last,lines; rewrite length_app; cbn [List.length]; lia).
  unfold lines in Here.
  destruct (placed_split _ _ _ _ Here) as [Init Rest]. destruct (placed_cons _ _ _ _ Rest) as [Call _].
  assert (Stay : stays_on mode (setup args)).
  { apply ImageLibraryLines.plain. unfold setup. rewrite ImageLibraryLines.append. split; [|reflexivity].
    clear - Pack Count. enough (forall i j, ImageLibraryLines.ordinary (send args i j) = true) by auto. clear Count. induction Pack; intros i j; [reflexivity| |].
    all: try destruct half; cbn [send map Validate.arg_class Abi.thunk_cells EmitThunk.saved_generic flat_map].
    all: apply ImageLibraryLines.append; split; [|apply IHPack].
    all: cbn [EmitThunk.saved_generic_cell EmitThunk.saved_operand]; destruct (i <? EmitInst.inline_cells) eqn:Inline; try unfold EmitInst.cell_stores; try rewrite Inline; reflexivity. }
  rewrite Clear by lia.
  refine (SelectPair.run_trace_from_by a mode ge lo cut rep c l pc v _ _ Stay Send Init ltac:(intros; apply Clear; lia) _).
  intros u [Target [Permit Go]] Arrive. pose proof (LocalTarget u dst Target) as Local.
  eapply routed_line; [exact Call|exact Local|exact Permit|].
  intro h. specialize (Go h). match goal with |- context[file_step _ _ ?index ?line _] =>
    change generic_line with line in Go,Local; destruct (file_step a h index line u) as [[[j|why] mid]|] eqn:Step; try exact Go end.
  destruct Go as (next & PathIR & [[_ [Bad _]]|(d & To & Eq & -> & Given)]); [discriminate|].
  injection Eq as ->. change (label_pc code name = Some j) in To. rewrite Label in To. injection To as <-.
  pose proof (reach_step mode c _ _ _ _ _ _ _ _ (Arrive Reach) Call Local Step) as Path.
  exists l. split; [exact PathIR|].
  pose proof Given as (SP & _ & _ & M & _ & _ & TLS & Len & Packet). fold sp in SP. fold s in TLS.
  assert (Map : backed c mid) by (unfold backed; now rewrite M).
  refine (to_helper w md os a c ge mode rep l dst mid R args xs name need ws res Unique Ready Map Path
    ltac:(fold s; lia) ltac:(fold s; lia) TLS Len Packet Count Enough Body Inside _).
  intros t at_call. exact (Next mid t at_call Given).
Qed.

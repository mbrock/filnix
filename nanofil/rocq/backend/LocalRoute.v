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
From Backend Require Import SelectVariadicRoute SelectSpill SelectReturn.
From Backend Require LocalNamedPath LocalPacket BufferedSegment BufferedBase BufferedBuffer BufferedPins FixedSender RootSegment BufferEntry.
Section Public.
Variable public : function_call.
Lemma to_helper {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) c ge (mode : routing a) rep l dst mid R args xs name need ws res :
  let lo := layout_of md in let code := output_lines os in let cut := cuts os md in let s := call_machine c in
  let run := run_by mode BufferEntry.owned result ge lo cut rep public in
  let tail := rest name need ws res in
  let body := tl (tl (tl (variadic_adapter name (name ++ ".body") need ws res))) in
  unique_labels code = true -> SelectCall.local_exit result -> (exists resume, line_at a (caller_pc s) = Some resume) -> BufferedBase.setup w md public c -> backed c mid -> reaches mode public dst mid ->
  24 <= stack mid <= stack s -> limit s - stack_slack <= stack mid - 24 ->
  tls mid = tls s -> get_reg S64 RDX mid = 8 * Z.of_nat (List.length args) ->
  SelectGenericSend.packet_at c R mid 0 args xs -> (List.length args <= 32)%nat -> 0 <= need <= 8 * Z.of_nat (List.length args) ->
  placed_at code dst body -> (forall j, (dst <= j < dst + List.length body)%nat -> cut j = false) ->
  (forall t at_call, protected mid t -> tls t = tls s -> get_reg S64 RBX t = tls s ->
    get_reg S64 RSI t = 8 * Z.of_nat (List.length args) -> SelectGenericSend.packet_at c R t 0 args xs ->
    reaches mode public at_call t -> nth_error code at_call = Some helper ->
    placed_at code (S at_call) tail -> (forall j, (S at_call <= j < S at_call + List.length tail)%nat -> cut j = false) ->
    run false l at_call t) -> run (cut dst) l dst mid.
Proof.
  intros lo code cut s run tail body Unique Exit [resume Return] Ready Map Path Range Low TLS Len Packet Count Enough Body Inside Next.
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
    - intros p P. apply (BufferedBuffer.word _ _ _ _ Ready _ _ Map); fold s; lia.
    - intros t Saved T B I. unfold post. rewrite <- TLS,<- Len. exact (conj eq_refl (conj eq_refl (conj Saved (conj T (conj B I))))). }
  rewrite Inside by lia.
  assert (Stay : stays_on mode start) by (apply ImageLibraryLines.plain; reflexivity).
  refine (RootSegment.placed_local mode public ge lo cut rep _ at_call l _ _ dst l mid
    Stay (rt_refl _ _ _) Prefix eq_refl ltac:(intros; apply Inside; unfold at_call in *; lia)
    (LocalNamedPath.follows_by a ge lo public (result:=result) mode post _ _ _ _ _ Stay Prefix eq_refl Path (BufferedSegment.adapter_fragment Exit public c a ge lo post _ _ _ _ resume (BufferedBase.private_root _ _ _ _ Ready) Return Check))).
  intros d next t j _ [[-> [-> (Saved & T & B & I)]] Reached] D. change (j = at_call) in D. subst j.
  rewrite Inside by (unfold at_call; lia).
  apply (Next t at_call Saved T B I); [|now apply Reached|exact Call|exact Rest|intros; apply Inside; unfold at_call in *; lia].
  eapply move_packet with (c:=c) (u:=mid); [reflexivity| |lia|lia|exact Packet].
  intros p Hit. apply (proj1 (proj2 (proj2 Saved))). pose proof (proj2 (proj2 (BufferedBuffer.space _ _ _ _ Ready) p Hit)) as Away.
  fold s in Away. lia.
Qed.

Theorem route {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) c ge (mode : routing a) rep l pc entry alloc rc parent before e R args xs zs n g v need ws res :
  let lo := layout_of md in let code := output_lines os in let cut := cuts os md in let s := call_machine c in
  let run := run_by mode BufferEntry.owned result ge lo cut rep public in
  let name := impl_symbol 0 (name_text n) in let sp := stack entry in let bottom := sp-24-alloc in
  let last := (pc + List.length (lines args))%nat in let tail := rest name need ws res in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  SelectCall.local_exit result -> (exists resume, line_at a (caller_pc s) = Some resume) -> honest w rt -> BufferedBase.setup w md public c -> variadic_link w md a n g -> variadic_site md n g ->
  function_ok md n = true -> Abi.public_object g = Some (GenericOnly need ws res) ->
  guarded w s entry bottom (lc_mem l) n zs v -> FixedSender.backed public entry ->
  8 + 8*Z.of_nat (List.length zs) <= alloc <= stack_slack ->
  32 <= bottom -> limit s - stack_slack <= bottom-32 -> sp+8 <= stack s ->
  packed rc parent before e R args xs zs -> (List.length args <= 32)%nat ->
  0 <= need <= 8 * Z.of_nat (List.length args) -> reaches mode public pc v ->
  placed_at code pc (lines args) -> (last < List.length code)%nat ->
  (forall j, (pc <= j < last)%nat -> cut j = false) ->
  (forall u dst, line_at a (word_at u (effective_address (mkAddress RSI 8) u)) = Some dst -> stays mode generic_line u) ->
  (forall mid t at_call, sent c entry alloc R args xs (address_of a last) mid ->
    protected mid t -> tls t = tls s -> get_reg S64 RBX t = tls s ->
    get_reg S64 RSI t = 8 * Z.of_nat (List.length args) -> SelectGenericSend.packet_at c R t 0 args xs ->
    reaches mode public at_call t -> nth_error code at_call = Some helper ->
    placed_at code (S at_call) tail -> (forall j, (S at_call <= j < S at_call + List.length tail)%nat -> cut j = false) ->
    run false l at_call t) -> run (cut pc) l pc v.
Proof.
  intros lo code cut s run name sp bottom last tail Built Unique Exit [resume Return] H Ready Links Site Ok Object Guard Back Fit Low Floor Top Pack Count Enough Reach Here Bound Clear LocalTarget Next.
  destruct (variadic_position _ _ _ _ _ _ _ Built Unique Ok (proj1 Site) Object) as (Used & dst & Label & Body & Inside).
  fold code name cut in Body,Inside,Label.
  assert (Index : (dst < List.length code)%nat).
  { rewrite (proj1 (split_adapter _ _ _ _)) in Body. destruct (placed_cons _ _ _ _ Body) as [First _].
    apply nth_error_Some. congruence. }
  assert (Size : (pc < last)%nat) by (unfold last,lines; rewrite length_app; cbn [List.length]; lia).
  assert (Nonempty : lines args <> []) by (intro E; unfold last in Size; rewrite E in Size; cbn in Size; lia).
  set (atpc := (pc + List.length (setup args))%nat).
  set (post := fun d next mid => d = Some (Named name) /\ next = l /\ sent c entry alloc R args xs (address_of a last) mid).
  set (accept := fun u => line_at a (word_at u (effective_address (mkAddress RSI 8) u)) = Some dst /\
    fragment_with BufferEntry.owned result a public ge lo post [generic_line] atpc l u).
  destruct Links as (b & body & adapter & Pin & [Max Read] & Address & _).
  assert (Send : trace a c lo l (setup args) v accept).
  { refine (LocalPacket.packet_trace public w md a c lo l pc entry alloc rc parent before e R args xs zs n b v accept
      Ready Pin Bound Guard Back Fit ltac:(lia) ltac:(fold s; lia) Top Pack Count _).
    intros u mid SU History Base SizeU Thread Given. fold last in mid.
    destruct (Read _ _ History) as (_ & _ & Access & Word).
    assert (Target : line_at a (word_at u (b+8)) = Some dst).
    { rewrite Word,(Address _ Label). exact (enters_at _ _ _ _ _ Label Index Used). }
    assert (End : S atpc = last) by (unfold atpc,last,lines; rewrite length_app; cbn [List.length]; lia).
    split.
    - unfold effective_address. cbn [address_base address_displacement]. pose proof (get_reg_range S64 RSI u).
      rewrite Base,wrap_small by lia. exact Target.
    - refine (BufferedSegment.adapter_fragment Exit public c a ge lo post _ _ _ _ resume (BufferedBase.private_root _ _ _ _ Ready) Return _).
      eapply (enter_generic w a c ge lo result _ _ n name b dst u l H Pin Max Access Target Base Label);
        [rewrite End; exact Bound|fold s; lia|fold s; lia| |rewrite End; exact (conj eq_refl (conj eq_refl Given))].
      apply (BufferedBuffer.word _ _ _ _ Ready); [|fold s; lia|fold s; lia].
      apply (BufferedPins.backing _ _ _ _ Ready). destruct Given as (_ & _ & _ & Map & _).
      change (mapped u = mapped entry) in Map. unfold FixedSender.backed. now rewrite Map. }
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
  set (done_at := fun d next u => d = (@None target) /\ next = l /\ accept u).
  assert (Steps : fragment result a c ge lo done_at (setup args) pc l v).
  { refine (trace_fragment a c lo l ge pc _ v accept done_at _ Send _).
    - unfold setup. intro Empty. apply app_eq_nil in Empty as [_ Bad]. discriminate.
    - intros u Accept. exists l. split; [apply rt_refl|exact (conj eq_refl (conj eq_refl Accept))]. }
  replace false with (match setup args with [] => cut pc | _ :: _ => false end) by (destruct (setup args); [apply Clear; lia|reflexivity]).
  refine (RootSegment.placed_local mode public ge lo cut rep _ atpc l _ _ pc l v Stay (rt_refl _ _ _) Init eq_refl
    ltac:(intros; apply Clear; unfold atpc in *; lia) (LocalNamedPath.follows_by a ge lo public (result:=result) mode done_at _ _ _ _ _ Stay Init eq_refl Reach
      (BufferedSegment.adapter_fragment Exit public c a ge lo done_at _ _ _ _ resume (BufferedBase.private_root _ _ _ _ Ready) Return Steps))).
  intros d next u j _ [[-> [-> [Target [Permit Go]]]] Reached] D. change (j = atpc) in D. subst j.
  pose proof (Reached atpc eq_refl) as Arrive. unfold atpc in *. rewrite Clear by lia. pose proof (LocalTarget u dst Target) as Local.
  eapply routed_line; [exact Call|exact Local|exact Permit|].
  intro h. specialize (Go h). match goal with |- context[file_step _ _ ?index ?line _] =>
    change generic_line with line in Go,Local; destruct (file_step a h index line u) as [[[j|why] mid]|] eqn:Step; try exact Go end.
  destruct Go as (next & PathIR & [[_ [Bad _]]|(d & To & Eq & -> & Given)]); [discriminate|].
  injection Eq as ->. change (label_pc code name = Some j) in To. rewrite Label in To. injection To as <-.
  pose proof (reach_step mode public _ _ _ _ _ _ _ _ Arrive Call Local Step) as Path.
  exists l. split; [exact PathIR|].
  pose proof Given as (SP & _ & _ & M & _ & _ & TLS & Len & Packet). fold sp in SP. fold s in TLS.
  assert (Map : backed c mid) by (apply (BufferedPins.backing _ _ _ _ Ready); unfold FixedSender.backed; now rewrite M).
  refine (to_helper w md os a c ge mode rep l dst mid R args xs name need ws res Unique Exit (ex_intro _ resume Return) Ready Map Path
    ltac:(fold s; lia) ltac:(fold s; lia) TLS Len Packet Count Enough Body Inside _).
  intros t at_call. exact (Next mid t at_call Given).
Qed.
End Public.

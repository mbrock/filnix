(** Once the caller fills the thread buffer, it calls through a word in
    the function object. We identify the file that receives the call
    and use its return to advance the caller's IR. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRuntime SelectImport SelectRep SelectFile
  SelectCrossEdge SelectIndirectLink FunctionImage ImageViews SelectContext FileCuts NextChoice Located OpenLocated SelectDriver.
From Backend Require NextBranch BufferedOrigin SelectRun SelectLibrarySpan SelectThunkPacket
  LinkedIR LinkedRows ExitHistory Ledger SelectCrossProtect PacketRoot ImagePolicy History.
From Backend Require LinkedExact LinkedPacket NextThrough ViewTransport SelectFramedSafety BufferEntry.
From Backend Require PacketManifest.
Import ListNotations.
Local Open Scope Z_scope.
Section Send.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Let E := LinkedIR.E_link L.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Let pol := PacketManifest.policy (extra:=nil) raw units V providers locate relocate i D.
Variable site : call_site.
Variable sig : sigref.
Let n := site_name site.
Let args := site_args site.
Let tag := sig.
Variable entry send : nat.
Let p := (send + List.length (SelectThunkPacket.setup args))%nat.
Let k := address_of (addr A) (S p).
Hypothesis Built : forall j, built (files j).
Hypothesis Check : NextChoice.check files provider locate relocate V i site sig = true.
Hypothesis Load : NextChoice.loader files provider locate relocate V i site sig.
Hypothesis At : label_pc (code A) (SelectLibrarySpan.symbol_for n tag) = Some entry.
Hypothesis Send : SelectLibrarySpan.send_pc (code A) n tag args entry = Some send.
Let static := NextBranch.static raw provider locate relocate V i site sig entry send Built Check At Send.

(** The adapter may promote trailing arguments. The stack calculation
    needs the provider's fixed parameter classes and the return type. *)
Lemma depth : exists j b, provider n = Some j /\ table A n = Some b /\ defines_packet (files j) site /\
  PacketRoot.prefix_ok (callee b) (buffer_args args) /\ fn_ret (callee b) = Abi.result_ret (site_result site).
Proof.
  destruct static as (j & b & q & r & base & Row & _ & _ & Owner & _ & _ & _ & Packet & _ & _ & _ & _ & Shape & _).
  unfold NextChoice.shape,NextChoice.allowed in Shape. rewrite !andb_true_iff in Shape.
  destruct Shape as [[[[[[_ _] Pre] _] _] _] _]. destruct (NextChoice.prefix_sound _ _ Pre) as [Ret Typed].
  exists j,b. auto.
Qed.

Variable origin : function_call.
Variable result : FileCall.exit_contract.
Variable cut : nat -> bool.
Variable rep : function_call -> lconfig -> nat -> machine -> Prop.
Let lo := layout_of (program A).
Let run := SelectRun.tree (addr A) E pol BufferEntry.owned result (env A) lo origin cut rep.

(** The caller can suspend only after it has room to push its return
    address. Its continuation must accept every return the callee permits. *)
Lemma transfer l u b xs m F thread childD :
  let c := invoke b xs m u k in let base := get_reg S64 RSI u in let s := call_machine origin in
  honest w (rt A) -> BufferedOrigin.generic_ask w (program A) (addr A) (table A)
    origin BufferedOrigin.ordinary site b xs m p u F thread childD ->
  (exists d, OpenIR.open_ir_reaches E (env A) origin d /\ c_mem d = m) ->
  pushable files i p u -> limit s - stack_slack <= stack u - 8 -> stack u <= stack s ->
  (forall j q v, foreign files locate relocate i generic_line u = Some (j,q) ->
    SelectCrossProtect.slots_at (BufferedOrigin.lender origin) v ->
    forall o t, PacketRoot.result E (active_world V j childD) (env (files j)) c (Returned k) v o t ->
    Ledger.account w m t -> ImagePolicy.prefix files locate relocate i origin (S p) v ->
    exists next, open_lreachable E (env A) lo l next /\ run (cut (S p)) next (S p) v) -> run false l p u.
Proof.
  intros c base s Honest Ask Offer Push Low High Resume.
  destruct Ask as (Row & _ & Member & Pin & Mem & Access & _ & Call & Test & Room & Cont & _ & Context & Source & Cells & Reg).
  destruct (NextBranch.request raw provider locate relocate V i site sig entry send Built Check Load At Send
    D origin u b xs m F thread childD Row Member Pin Mem Call Test Push Room Cont Context Source Cells Reg Offer)
    as (j & q & Away & Branch).
  eapply SelectRun.transfer; [exact Call| | | |].
  - pose proof (proj1 (linked_functions _ _ Honest _ _ Pin)) as Object.
    destruct static as (dst & binding & point & r & obj & _ & _ & Lower & Owner & _ & _ & _ & _ & (_ & _ & Found & Label & Pc) & _).
    rewrite Label in Pc. destruct (Load Check dst obj (callee binding) point Owner Lower Found Pc) as [[Bound _] _].
    change (function_lower w n = Some obj) in Lower. fold n in Pin. rewrite Pin in Lower. injection Lower as <-.
    assert (Addr : effective_address (mkAddress RSI 8) u = base+8).
    { unfold effective_address. cbn [address_base address_displacement]. apply wrap_small.
      unfold base. pose proof (get_reg_range S64 RSI u). lia. }
    assert (Decode : file_decode (code A) generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
    exists (Extra (Indirect (mkAddress RSI 8))). split; [exact Decode|]. intros a z rights [Read|[_ Write]].
    + injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists n,(base-16). split; [exact Object|]. cbn [access_address]. rewrite Addr. intuition lia.
    + change (Some (wrap S64 (stack u-8),8,Syntax.Write) = Some (a,z,rights)) in Write.
      rewrite wrap_small in Write by (destruct Push as [_ [P _]]; pose proof (get_reg_range S64 RSP u); unfold stack in *; lia).
      injection Write as <- <- <-. left. left. fold s. intuition lia.
  - change (ImagePolicy.leaves files locate relocate i generic_line u = true). unfold ImagePolicy.leaves. fold files in Away. now rewrite Away.
  - right. right. split; [reflexivity|exact Branch].
  - intros v [Slots (o & t & Done & Account)] Prefix. exact (Resume j q v Away Slots o t Done Account Prefix).
Qed.

(** The loaded address must select the provider named in the manifest.
    Its result and its final memory must account for the same IR step. *)
Lemma receive l u b xs m F thread childD first :
  let c := invoke b xs m u k in
  LinkedRows.environments L -> SelectCrossProtect.stack_space w (BufferedOrigin.lender origin) ->
  ExitHistory.trace w E first m -> honest w (rt A) ->
  BufferedOrigin.generic_ask w (program A) (addr A) (table A)
    origin BufferedOrigin.ordinary site b xs m p u F thread childD ->
  (exists d, OpenIR.open_ir_reaches E (env A) origin d /\ c_mem d = m) ->
  pushable files i p u -> limit (call_machine origin) - stack_slack <= stack u - 8 -> stack u <= stack (call_machine origin) ->
  (forall j v o t, provider n = Some j ->
    PacketRoot.packet_delivery E (fun K => SelectFramedSafety.returned_slots (rebind w childD) F c v K t)
      F (rebind w childD) (env (files j)) c k v o t ->
    LinkedIR.accepted E (env A) site xs m o t -> History.paid w m t -> ExitHistory.trace w E first t ->
    ImagePolicy.prefix files locate relocate i origin (S p) v ->
    exists next, open_lreachable E (env A) lo l next /\ run (cut (S p)) next (S p) v) -> run false l p u.
Proof.
  intros c Envs Space Before Honest Ask Offer Push Low High Resume.
  refine (transfer l u b xs m F thread childD Honest Ask Offer Push Low High _).
  intros j q v Away Slots o t Done Account Prefix.
  destruct Ask as (Row & _ & Member & Pin & Mem & Access & _ & Call & Test & Room & Cont & _ & Valid &
    ((_ & Ready & Base & Loan & _ & Survive & _ & _) & Cells) & Enter & Reg).
  destruct static as (dst & binding & point & r & obj & Hit & _ & Lower & Owner & Miss & Located & _ & _ &
    (Link & _ & Found & Label & Pc) & (_ & _ & _ & _ & Name & _) & _ & _ & Shape & _ & _ & _ & _ & _ & _ & _ & _ & Code).
  change (table A n = Some binding) in Hit. fold n in Row. rewrite Row in Hit. injection Hit as <-. rewrite Label in Pc.
  destruct (Load Check dst obj (callee b) point Owner Lower Found Pc) as [[Bound Read] _].
  change (function_lower w n = Some obj) in Lower. fold n in Pin. rewrite Pin in Lower. injection Lower as <-.
  destruct (Read _ _ Mem) as (_ & _ & Acc & Word).
  unfold foreign in Away. change (match (if accessible S64 (effective_address (mkAddress RSI 8) u) u then
    FunctionImage.lookup files locate i (word_at u (effective_address (mkAddress RSI 8) u)) else None) with
    | Some (a,z) => if Fin.eq_dec i a then None else Some (a,z) | None => None end = Some (j,q)) in Away.
  unfold effective_address in Away. cbn [address_base address_displacement] in Away.
  rewrite wrap_small in Away by (pose proof (get_reg_range S64 RSI u); lia).
  unfold FunctionImage.lookup in Away. fold A in Away. fold files A in Miss,Located. rewrite Acc,Word,Miss,Located in Away.
  destruct (Fin.eq_dec i dst); [discriminate|]. injection Away as <- <-.
  unfold NextChoice.shape,NextChoice.allowed in Shape. rewrite !andb_true_iff in Shape.
  destruct Shape as [[[[[[Var _] Pre] _] _] _] _].
  destruct (NextChoice.prefix_sound _ _ Pre) as [Ret [[Len _] [Same _]]].
  assert (Adapter : PacketRoot.adapter c = true).
  { change (variadic_func (callee b) && String.eqb (symbol_name b) (impl_symbol 0 (name_text (fn_name (callee b)))) = true).
    now rewrite Var,Name,Label,String.eqb_refl. }
  pose proof (ViewTransport.packet_returned V childD dst i _ _ _ _ _ _ _ Done) as Report.
  unfold PacketRoot.result in Report. fold c in Report. rewrite Adapter in Report.
  unfold buffer_args in Len. rewrite length_map in Len.
  unfold Abi.call_symbol_signature in Code.
  destruct (Abi.call_signature _ _) as [z|] eqn:Result; [|discriminate].
  pose proof (LinkedExact.converted _ _ _ _ _ Len (LinkedExact.equal_result _ _ _ Ret Result)
    (LinkedPacket.wire _ _ _ _ _ _ _ Same Cells)) as Conv.
  destruct (NextThrough.through L w (program A) origin c F thread childD (env A) (env (files dst)) site k v o t first _
    Envs Link Name Found Ret Conv Ready Space Slots Base Loan Valid Enter Survive Reg Before Account Report)
    as (Delivered & Accepted & Paid & Trace).
  exact (Resume dst v o t Owner Delivered Accepted Paid Trace Prefix).
Qed.
End Send.

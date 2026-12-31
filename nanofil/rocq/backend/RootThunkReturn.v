(** The adapter writes the result into the thread buffer. The thunk
    checks the size before it reads either half. A void caller skips
    both the size check and the loads. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitThunk Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditEffect Amd64AuditDecodeProof Amd64AllocatedHome Amd64StaticUsesLines Amd64File
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectCall
  SelectPanic SelectInline SelectSpanGuard SelectJump SelectPacket SelectGenericRead
  Amd64Labels Amd64LoopGuard SelectRoutes EmitObject.
From Backend Require SelectResult SelectIndirectLink.
From Backend Require Import SelectRouting SelectInv SelectThunkRead.
From Backend Require BufferEntry RootSegment ProviderRoot PacketRoot RootSaved.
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
Context (public : function_call) (apc : nat) (Local : local_exit result) (Pair : ProviderRoot.root public c)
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
    (RootSegment.adapter_fragment Local public c a ge lo post lines pc here u apc Pair Addr F)).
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
From Backend Require SelectNamedSend SelectStubPrefix SelectResult SelectThunkExit EmitThunk EmitInst SelectThunkPacket.
From Backend Require Import SelectIndirectLink SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Theorem receive {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt}
    (a : addresses rt (output_lines os)) (mode : SelectRouting.routing a) c ge rep l pc v exit (label : string) rc d res srcs inner K m ro o k :
  forall public apc original, local_exit result -> RootSaved.setup original md public c -> line_at a (caller_pc (call_machine c)) = Some apc ->
  let cut := cuts os md in let run := SelectRouting.run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) cut rep public in
  Abi.adapter_return (SelectResult.result_type rc d) = Some res -> channel_offsets (ar_copies res) = Some srcs ->
  unique_labels (output_lines os) = true -> label_pc (output_lines os) (label ++ ".out") = Some exit ->
  straight md os pc (returning_at label (SelectResult.result_binding rc d) res srcs) ->
  PacketRoot.backed public v -> get_reg S64 RBX v = tls (call_machine public) ->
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
  pose proof (RootSaved.root _ _ _ _ Start) as Pair.
  pose proof (RootSaved.backing _ _ _ _ Start v Mapped) as Back.
  pose proof Pair as (_ & (_ & _ & _ & _ & T & Lim & _) & _).
  assert (Space : inline_space c).
  { pose proof (ProviderRoot.below _ _ Pair) as Below.
    destruct (PacketRoot.Generic.initial_cc _ _ _ (RootSaved.ready _ _ _ _ Start)) as [Top Pages].
    unfold inline_space,cc. rewrite T,Lim. split; [exact Top|]. intros i X.
    destruct (Pages i X) as [Page Apart]. split; [|lia].
    rewrite (RootSaved.loan _ _ _ _ Start i (or_intror (or_intror X))). exact Page. }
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

(** The callee and the caller must agree on which return took place.
    The callee supplies one memory after releasing its local objects.
    We use that memory both to recover the saved [[root]] words and
    to advance the caller's IR. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectMoves SelectResult
  SelectRetained SelectProjection SelectInvoke OpenIR OpenLocated OpenReplay SelectImportRoots SelectThunkExit
  SelectImportFrame SelectImport SelectImportEntry SelectImportResume SelectImportResult SelectReservation SelectRelease SelectImportPacket SelectImportLane.
From Backend Require SelectRuntime SelectFramed SelectContext SelectFramedSafety SelectRebind SelectMapChain SelectMapOuter SelectMapLocal SelectStubRoots SelectAuxDelivery.
From Backend Require SelectLocalState SelectLocalPrefix SelectLibraryRoom SelectLibraryLocals InitialCaps SelectBank.
Import ListNotations.
Local Open Scope Z_scope.
(** A library routine and a compiled function restore the same registers
    and stack links. Each must separately account for the caller's local
    objects, the rows in older frames and the space for future allocations. *)
From Backend Require RootSaved ProviderRoot PacketRoot ImageOrigin RootRestore RootDelivery RootMoves ColdOrigin History.
Lemma restore_delivery {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c root l site b xs o m u entry parent before
    pl rc ls K ro arrays channel k pc v y (loan : Z -> Prop) K' ro' arrays' :
  let dest := General channel in let private := call_machine root in
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in let pm := lo_place (layout_of md) f in
  let inner := SelectImport.invoke b xs (lc_mem l) u k in let child := call_machine inner in
  let links := frame_link rc parent :: ls in let F := SelectContext.Context base (ImageOrigin.lent c) k links (local_projection md (waiting_calls l site) links (lc_mem l) base child) K ro arrays (SelectRep.args_of (callee b)) in
  let pop := import_pop (site_args site) in
  let D := SelectStubRoots.snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) loan K in
  let W := SelectRuntime.rebind w D in
  program_ok md ge -> RootSaved.setup w md c root -> callers_linked w private child child -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> balance w false c lf (lc_callers l) (lc_mem l) -> local_objects f = [] ->
  external_site ge (config_of (layout_of md) l) site ->
  map_option (arg_x ge (view pm (lf_store lf))) (site_args site) = Some xs -> LinkedIR.accepted OutsideStep ge site xs (lc_mem l) o m ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> home_of pm rc dest ->
  site_result site = binding_of rc dest ->
  active_frame w md os a root parent l before -> PacketRoot.backed c before ->
  suspended md private (lc_callers l) parent before ls rc entry entry ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc -> 0 <= pop <= stack_slack - 16 ->
  thunk_saves entry child -> tls child = tls base -> top_link base child = top_link entry entry ->
  chain md private (waiting_calls l site) entry child links ->
  (chain md private (lc_callers l) parent before ls /\ waiting_all w md K (lc_mem l) ro before (lc_callers l) ls /\ SelectRuntime.metadata_kept w base before) ->
  retained_on w md c l child K ro arrays -> SelectRuntime.origin_links w rt ->
  (forall x, stack entry - 24 <= x < stack base + 8 -> ~ loan x) ->
  SelectFramedSafety.valid_context w F inner ->
  bytes y = bytes v -> mapped y = mapped v -> get_reg S64 RBP y = get_reg S64 RBP child ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) y = get_reg S64 (home_register r) child) ->
  top_link child v = top_link child child -> callers_linked W base child v ->
  caller_registers m y K' ro' (type_of rc dest) k o ->
  (forall p, o = Ret (WPtr p) -> SelectRuntime.home_lower W K' m ro' y (get_reg S64 RCX y) (ptr_cap p)) ->
  SelectContext.retained W base m v K' ro' arrays' -> SelectRuntime.lock_state W (bytes v) (tls base) = SelectRuntime.released ->
  PacketRoot.backed c v -> SelectRuntime.word_at v (tls base) = limit base ->
  SelectFramedSafety.returned_slots W F inner v K' m -> holds D W inner m v K' ro' arrays' ->
  History.paid w (lc_mem l) m ->
  saved_words entry y /\ RootDelivery.adapter_back_at (OutsideStep:=OutsideStep) (result:=result) w md os a ge c root parent rc dest pop pc l site (unwind entry y) m child.
Proof.
  intros dest private base lf f pm inner child links F pop D W Program Start PrivateLinks Reach Replay Control Bank Empty Site Args Safe Plan Ctx Framed NZ Home Res
    State Map Suspended SP Room Saves TLS Head Chain (PriorChain & Waiting & Images) Prior Origins Away Context BY MY BP Regs Top
    Child Words Root Heap Lock Back Limit [[Shape Slots] More] Held Paid.
  pose proof (RootSaved.ready _ _ _ _ Start) as Ready.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Start)) as Less. fold private base in Less.
  destruct (RootSaved.root _ _ _ _ Start) as (Adapter & (_ & _ & _ & _ & Tls0 & Lim0 & Top0 & _) & _). fold private base in Tls0,Lim0,Top0.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & plan & ctx & k0 & flags & _ & _ & _ & _ & _ & _ & _ & Roots & _).
  pose proof (proj1 (proj1 (proj1 (SelectMap.import_map _ _ _ _) Roots))) as Shape0.
  pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. rewrite <- Head in Prefix.
  replace (top_link base child) with (top_link child child) in Prefix by (unfold top_link; now rewrite TLS).
  pose proof Saves as (_ & Low & _). pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as Hi.
  replace (top_link private private) with (SelectRuntime.top base) in Prefix by (unfold top_link;rewrite Tls0;now symmetry).
  pose proof (RootRestore.adapter_older_holds w md c inner (waiting_calls l site) ls (frame_link rc parent) v K _ _ _ _ _ _
    loan Ready ltac:(change (stack child <= stack base); lia) (metadata_at _ _ _ _ _ _ _ _ Prior)
    (outside_at _ _ _ _ _ _ _ _ Prior) Prefix Held) as Old.
  destruct Held as [Private Typed _ Survive _ Rows]. fold child in BP,Regs,Top,Child,Private.
  assert (Scan : SelectMap.mapped_slots w base K' m v).
  { split.
    2: { split; [exact Slots|]. refine (SelectAuxDelivery.resume_arrays w base child K (lc_mem l) v K' m _ TLS _ Survive
           (metadata_at _ _ _ _ _ _ _ _ Prior) (SelectContext.metadata_intact _ _ _ _ _ _ _ Heap) (proj2 (proj2 (proj2 Context))) _ More).
         - fold base in Hi. lia.
         - unfold top_link in Top |- *. now rewrite TLS in Top. }
    refine (SelectMapOuter.returned_outer w base child v (frame_link rc parent) ls Shape0
      (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Prior)) Prefix Survive _
      (SelectContext.metadata_intact _ _ _ _ _ _ _ Heap) Shape).
    unfold top_link in Top |- *. rewrite TLS in Top at 1. exact Top. }
  assert (Same : forall x, stack entry - 24 <= x < stack base + 8 -> bytes v x = bytes child x /\ mapped v x = mapped child x).
  { intros x X. apply Private. right. split; [change (stack child + 8 <= x < stack base + 8); lia|now apply Away]. }
  split; [apply (saved_after _ _ _ Saves BP); intros; rewrite BY,MY; apply Same; lia|].
  unfold RootDelivery.adapter_back_at.
  rewrite <- (app_nil_r (release pop)).
  apply release_step; [exact Room|]. intro h. split; [reflexivity|]. split; [reflexivity|].
  set (t := released pop h (unwind entry y)).
  destruct (unwind_saved _ _ _ Saves Regs) as (Base & Kept & Stack).
  assert (Floor : 0 <= get_reg S64 RBP entry - depth rc < size_modulus S64).
  { destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
    change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
    pose proof Suspended as (_ & _ & _ & _ & _ & _ & _ & Base' & _).
    destruct (body_frame _ _ _ _ _ Body) as (Frame & At & _).
    rewrite Base',Frame. unfold at_slot in At. rewrite <- At. apply get_reg_range. }
  pose proof (released_floor _ h _ _ _ (proj1 Room) Stack SP Floor) as Finished. fold t in Finished.
  assert (Image : bytes t = bytes v /\ mapped t = mapped v /\ forall r, r <> RSP -> get_reg S64 r t = get_reg S64 r (unwind entry y)).
  { unfold t. rewrite released_bytes,released_map. split; [exact BY|]. split; [exact MY|]. intros. now apply released_reg. }
  destruct Image as (B & M & Read).
  assert (Frame : get_reg S64 RBP t = get_reg S64 RBP entry) by (now rewrite Read by discriminate).
  assert (Saved : forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) t = get_reg S64 (home_register r) entry).
  { intros r InR. rewrite Read by (destruct r; discriminate). now apply Kept. }
  assert (Bytes : forall x, stack entry + 8 <= x < stack private + 8 -> bytes t x = bytes entry x).
  { intros x X. rewrite B,(proj1 (Same x ltac:(lia))).
    exact (suspended_stack _ _ _ _ _ _ _ _ Chain x X). }
  pose proof Suspended as (Tail & _ & LowEntry & _ & _ & Thread & Link & _).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (High & _ & Thread').
  assert (Top' : top_link entry t = top_link entry entry).
  { unfold top_link in Top,Head |- *. rewrite B. rewrite TLS in Top. rewrite Thread,Thread',Tls0 in Head |- *. exact (eq_trans Top Head). }
  assert (Change : private_change base v t) by (intros x _; now rewrite B,M).
  assert (Meta : SelectRuntime.metadata_kept w v t) by (intros x _; now rewrite B,M).
  assert (New : callers_linked w private child t).
  { eapply keep_nodes_metadata with (u:=v) (c:=root); [exact Meta| |intros;now rewrite B].
    refine (RootRestore.survive_links w root child v _ Survive PrivateLinks). intros x X.
    destruct (metadata_at _ _ _ _ _ _ _ _ Prior x X) as [P Q], (SelectContext.metadata_intact _ _ _ _ _ _ _ Heap x X) as [R S].
    exact (conj (eq_trans R (eq_sym P)) (eq_trans S (eq_sym Q))). }
  assert (Mapped : PacketRoot.backed c t) by (unfold PacketRoot.backed; now rewrite M).
  pose proof (restored_frame w md os a root l parent before ls pl rc entry child t State (RootSaved.backing _ _ _ _ Start _ Map) (RootSaved.backing _ _ _ _ Start _ Mapped) Plan Ctx Framed NZ Suspended
    ltac:(intros; apply Bytes; unfold private in *; lia) Frame Top' Saved ltac:(now rewrite Finished,Frame) New ltac:(fold private;congruence)
    ltac:(unfold top_link in Head,Link |- *; rewrite Thread,Thread',Tls0 in Head; fold private; rewrite Thread',Tls0 in Link |- *; congruence)
    ltac:(fold private;rewrite Tls0,Lim0;unfold SelectRuntime.word_at; rewrite B; exact Limit)) as Restored.
  assert (Older : chain md private (lc_callers l) parent t ls) by (eapply chain_above; [exact Tail|intros; apply Bytes; lia]).
  assert (Size : waiting_all w md K' m ro' t (lc_callers l) ls).
  { refine (SelectLibraryLocals.restore_older_scoped _ _ _ _ _ _ _ _ _ _ _ _ _ child _
      (resume_frame_at site lf (lf_store lf),mkPending (site_result site) None) (frame_link rc parent) PriorChain Waiting _ _ _ _ _).
    - intros x X. destruct (Images x X) as [A C], (SelectContext.metadata_intact _ _ _ _ _ _ _ Heap x X) as [E G].
      rewrite B,M. exact (conj (eq_trans E (eq_sym A)) (eq_trans G (eq_sym C))).
    - intros x X. rewrite Bytes by (fold base in X; lia). apply (proj1 (proj2 (proj2 (proj2 Suspended)))).
      destruct (here _ _ _ _ _ _ _ _ State) as (p & q & A & C & Body).
      change (Abi.lower_function (Abi.module_symbols md) f = Some p) in A. rewrite Plan in A. injection A as <-.
      change (allocated_context (Abi.module_symbols md) f pl = Some q) in C. rewrite Ctx in C. injection C as <-.
      destruct Suspended as (_ & _ & _ & _ & Bounds & _). pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ Body) Bounds). fold base in X. lia.
    - intros x cap Slot. unfold SelectRuntime.word_at. rewrite B.
      eapply home_change; [exact (Typed x cap (or_intror Slot))|reflexivity|auto|auto|auto|exact Meta].
    - intros d H. exact (Rows d (or_intror H)).
    - intros i n Row. contradiction (no_saved _ (proj1 Bank) i Row). }
  split.
  { intros [Flat Spare]. split; [exact Flat|]. rewrite (proj1 (proj2 Control) Empty) in Spare.
    assert (Reserve : SelectRuntime.preserves w (lc_mem l) m).
    { apply (SelectBank.refund w inner [] m m); [|reflexivity].
      intros H S n N R. rewrite (surjective_pairing (SelectRuntime.local_space w)) in R.
      refine (proj2 Paid inner [] ltac:(intros obj Hit;contradiction) _ H S _ _ (Z.le_refl _) N R).
      intros _ _ lo n0 _ _ (P & A & B0 & F0 & C0). repeat split;auto. }
    exact (SelectBank.resume _ _ _ _ (SelectBank.chain _ _ _ _ (SelectBank.refund w c [] _ _ Spare eq_refl) Reserve)). }
  enough (Out : exists st, let next := resume_at l site m st in open_lstep OutsideStep ge (layout_of md) l next /\ open_reached LinkedIR.E_boundary md ge c next /\ open_replay LinkedIR.E_boundary md ge c next /\ frame_ready next /\ fragment result a root ge (layout_of md) (RootMoves.resumed w md os a c root t parent next) (rfast_result rc Registers (channels_of dest)) (pc+length (release pop))%nat next t).
  { destruct Out as (st & Step & Path & Replay2 & Control2 & Run). exists st. refine (conj Step (conj Path (conj Replay2 (conj Control2 _)))).
    rewrite app_nil_r. eapply conclude; [exact Run|]. intros dst last z Post. split; [exact Post|]. intros x X. rewrite (proj1 (proj2 (proj2 Post)) x X),B. unfold RootSaved.window in X. fold private base in X. exact (proj1 (Same x ltac:(lia))). }
  refine (RootMoves.resume_import w md os a ge c root l site xs o m t child parent pl rc ls K' ro' arrays' channel k _ Program Start Reach Replay
    Control _ (or_introl Site) Args Safe Plan Ctx Framed Home Res Restored Mapped Older Size _ _ Origins
    (SelectMapLocal.same_words _ _ _ _ _ _ B M Scan) ltac:(rewrite B; exact Lock) _ _).
  - intro st. split; [intros Bad; now elim (Bad Empty)|now apply empty_locals].
  - intros x cap Slot. unfold SelectRuntime.word_at. rewrite B.
    eapply home_change; [exact (Typed x cap (or_intror (or_introl Slot)))|reflexivity|auto|auto|auto|exact Meta].
  - set (last := mkLConfig lf (lc_callers l) m (lc_fuel l)).
    assert (World : retained_on w md c last v K' ro' arrays').
    { destruct Heap as [Hist Locks Caches Storage Data Apart Shadows Info].
      constructor; [exact Hist|exact Locks|exact Caches|exact Storage|exact Data| | |exact Info|exact Old|].
      - exact (proj2 (SelectRebind.apart_same w _ _ _ _ _ _) Apart).
      - exact (proj2 (SelectRebind.rules_same w _ _ _ _ _ _) Shadows).
      - intros d D0. destruct (hidden_at _ _ _ _ _ _ _ _ Prior d D0) as [e F0]. exists e.
        assert (Ok : regions_ok (lc_mem l)) by exact (conj (proj1 Replay) (proj1 (proj2 Replay))).
        pose proof (proj2 Safe Ok) as Boundary.
        apply (proj1 (LinkedIR.lifetimes site (lc_mem l) o m Boundary) d _ F0). left. discriminate. }
    exists last. split; [reflexivity|exact (retained_change_by _ _ _ _ _ t _ _ _ (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) World M Change)].
  - destruct Words as [Words|[Width [Clear Value]]].
    2: { right. split; [exact Width|]. split; [now rewrite Read by discriminate|].
         rewrite Value. unfold t. now rewrite released_reg by discriminate. }
    left.
    unfold dest in Words |- *. cbn [type_of] in Words |- *.
    assert (Normal : exit_registers K' ro' m (Returned k) y o).
    { destruct channel as [[d|]|d]; cbn [result_type destination_type] in Words; try destruct (temp_is_w rc d); exact Words. }
    assert (After : exit_registers K' ro' m (Returned k) t o).
    { destruct o as [[x|p|q z]| | | | | | | |]; cbn [exit_registers]; repeat rewrite Read by discriminate; try exact Normal.
      destruct Normal as (Clear & Addr & _). split; [exact Clear|]. split; [exact Addr|].
      refine (proj1 (home_evidence w K' m ro' t (get_reg S64 RCX y) (ptr_cap p) _)).
      eapply home_change; [exact (Root p eq_refl)|reflexivity|auto|auto|auto|]. intros i _. now rewrite B,M,BY,MY. }
    destruct channel as [[d|]|d]; cbn [result_type destination_type]; try destruct (temp_is_w rc d); exact After.
  - intros p Eq. rewrite Read by discriminate. eapply home_change; [exact (Root p Eq)|reflexivity|auto|auto|auto|].
    intros i _. now rewrite B,M,BY,MY.
Qed.

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Machine Amd64Memory Amd64Word Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectLayout
  Amd64File SelectFile SelectFragment SelectDriver SelectInv SelectRoutes SelectResult SelectReservation
  OpenIR OpenLocated SelectImport SelectThunkExit SelectImportExit SelectImportResume SelectImportResult SelectOutsideCall SelectImportLane
  SelectRouting SelectStack SelectRelease SelectCall SelectReturn SelectMoves SelectThunkExit.
From Backend Require SelectRuntime SelectRetained SelectRun SelectImportSegment BufferEntry RootSegment RootSaved RootKind RootCut ProviderRoot RootCarry ImageOrigin PacketRoot RootDelivery RootMoves Ledger History.
Import ListNotations.
Local Open Scope nat_scope.
Section Return.
Context {E : OpenIR.effect} {result : FileCall.exit_contract} (Local : local_exit result).
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c root : function_call).
Theorem leave mode parent rc channel pop resume l call exit y start u m entry child :
  let dest := General channel in
  let last := resume + length (release pop ++ rfast_result rc Registers (channels_of dest)) in
  let rel := rep os md (RootDelivery.indexed w md os a ge root E mode) in
  forall test : PacketRoot.adapter c = true, RootDelivery.indexed w md os a ge root E mode c l start u -> History.paid w (lc_mem l) m ->
  (forall x, RootSaved.window c root x -> bytes child x = bytes u x) ->
  SelectImportSegment.straight md os resume (release pop ++ rfast_result rc Registers (channels_of dest)) ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  SelectImportSegment.straight md os exit epilogue ->
  (24 <= stack entry)%Z -> (limit (call_machine root) - stack_slack + 24 <= stack entry <= stack (call_machine root))%Z ->
  line_at a (caller_pc entry) = Some resume ->
  saved_words entry y /\ RootDelivery.adapter_back_at (OutsideStep:=E) (result:=result) w md os a ge c root parent rc dest pop resume l call (unwind entry y) m child ->
  RootDelivery.calls E w md os a mode ge c result (RootKind.Adapter root test) (cuts os md exit) l exit y.
Proof.
  intros dest last rel Adapter Inv Paid Same Straight Cut Site [At Quiet] Low Range Addr [Saved Done].
  apply RootDelivery.adapter.
  pose proof (proj1 Inv) as [Ready _ _ _ _ _ _ Anchor _ _ _ _ _].
  pose proof (RootCarry.setup _ _ _ _ _ _ Adapter _ Ready Anchor) as Setup.
  destruct (RootCarry.lookup _ _ _ _ _ _ Adapter _ Anchor) as (apc & PC & Here).
  pose proof (return_to_caller (result:=result) a root ge (layout_of md) l exit resume entry y Low Range Saved Addr) as Ret.
  pose proof (RootSegment.adapter_fragment Local c root a ge (layout_of md) _ _ _ _ _ apc (RootSaved.root _ _ _ _ Setup) ltac:(now rewrite PC) Ret) as Run.
  refine (RootDelivery.before_result_by (OutsideStep:=E) a c ge (layout_of md) (cuts os md) rel result mode epilogue exit l y _ _ _ At Quiet Run _).
  - intros line [<-|[<-|[<-|[<-|[<-|[]]]]]] v; apply ordinary_here; discriminate.
  - unfold epilogue. repeat constructor.
  - intros dst mid r j (-> & -> & ->) To. change (j = resume) in To. subst j.
    exact (RootDelivery.resume Local w md os a ge c root mode parent rc pop resume l call _ start u m child channel Adapter Inv Paid Same Straight Cut Site Done).
Qed.
End Return.

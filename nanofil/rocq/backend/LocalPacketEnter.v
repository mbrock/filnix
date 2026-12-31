(** The processor must have permission to read the arguments it
    just copied. We first let the IR make its [[snapshot]]. Its
    pointer to the copy then authorizes those reads. *)

From Stdlib Require Import List String ZArith Lia.
From Backend Require SelectLocalStart.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectRouting Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditInterface Amd64StaticUsesLines Amd64AuditWorld Amd64File Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64Labels Located LocatedAllocation Gimso SelectRep SelectStack SelectDriver SelectCall SelectPacket
  SelectFile SelectRoutes SelectRetained SelectGenericWords SelectHomes SelectVariadicStep SelectVariadicRoute
  SelectSnapshotAccess SelectSnapshotArgs SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout
  SelectSnapshotStage SelectSnapshotReceive SelectSnapshotPredict SelectSnapshotPacket SelectSnapshotRun
  SelectSnapshotLines SelectSnapshotSeed SelectSnapshotLive.
From Backend Require SelectRuntime SelectInv LocatedReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require BufferedBase BufferedLoan BufferedScan FixedSender PacketTransfer BufferEntry ProviderLoan SelectSnapshotEnter SelectRun.
From Backend Require Import SelectFootprint.
Section Public.
Variable public : function_call.
Theorem enter {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) (mode : routing a) ge cut rep c pc v K ro arrays l callers m fuel e args g xs prefix_values first b
    rc parent before R raw pl ctx im generic need ws res body target :
  let s := call_machine c in let sy := Abi.module_symbols md in let lo := layout_of md in
  let ps := fn_params g in let n := List.length ps in let k := List.length (Abi.fast_params ps) in
  let mem := promoted m xs b in let ys := prefix_values ++ [SelectVariadicStep.hidden m xs b] in let fn := private_body g in
  let run := run_by mode BufferEntry.owned result ge lo cut rep public in
  let program := rest generic need ws res in
  (forall init, loaded (lo_place lo g) (put va_snapshot (SelectVariadicStep.hidden m xs b) (bindings g prefix_values)) init ->
    let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel in
    lreachable ge lo l next /\ LocatedReplay.replay md ge public next) ->
  BufferedBase.setup w md public c -> FixedSender.backed public v -> (forall cfg, lc_mem cfg = mem -> retained_on w md public cfg v K ro arrays) ->
  (xs <> [] -> fresh m (packet_request xs) b) -> (xs = [] -> b = 0) -> (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) ->
  get_reg S64 RAX v = b -> get_reg S64 RDX v = b -> forallb snapshot_word xs = true ->
  504 <= stack v <= stack s-24 -> limit s - stack_slack <= stack v - 504 ->
  packed rc parent before e R args xs raw ->
  ((map fst ps = firstn n (map arg_class args) /\ prefix_values = firstn n xs) \/
   (Forall (fun p => In (fst p) [W;L;P]) ps /\ convert ps args xs = Some prefix_values)) ->
  (n <= List.length xs)%nat -> (n <= 32)%nat -> (k <= 64)%nat -> variadic_func g = true ->
  (forall x k, In (k,x) (fn_params fn) -> In (P,x) (fn_params fn) -> k = P) ->
  Abi.lower_function sy g = Some pl -> allocated_context sy g pl = Some ctx ->
  parameters im (allocated_placement g pl ctx) (body_sources g) (incoming_registers pl) = true ->
  Abi.public_object g = Some (GenericOnly need ws res) -> In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] ->
  linked_word rt (generic ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  (forall h, SelectRuntime.represents_memory w h mem -> accessible S64 body h = true /\ line_at a (read_at S64 (bytes h) body) = Some target) ->
  (forall state, line_at a (SelectRuntime.word_at state (get_reg S64 RSI state)) = Some target -> stays mode SelectFastCall.indirect_line state) ->
  cut target = true -> unique_labels code = true -> placed_at code pc program ->
  (forall i, (pc <= i < pc + List.length program)%nat -> cut i = false) ->
  (forall y resume (more : tracked) arr words h,
    let inner := child generic g ys mem y body (address_of a resume) in let t := call_machine inner in
    let init := seed rt inner im (lo_place lo g) (body_sources g) (bindings fn ys) in
    let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel in
    lreachable ge lo l next -> LocatedReplay.replay md ge public next ->
    (forall d, K d -> more d) -> (forall k i, handles K k i -> handles more k i) ->
    (forall d e, object_region d (m_regions mem) = Some (mkRegion d e Stack Live) -> more d -> K d) ->
    retained_on w md public next v more ro arr ->
    Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params fn) ys ->
    loaded (lo_place lo g) (bindings fn ys) init ->
    (private_change s v t -> limit t - stack_slack <= stack t -> stack t + 8 + pop k <= stack s ->
      SelectCall.packet fn ys t /\ incoming_roots w md more mem ro t (lc_frame next) /\ borrowed c inner /\
      forall i, In (LocStack i) (inputs fn) -> 0 <= i) ->
    stack h = stack v - pop k -> mapped h = mapped v ->
    (forall p, p < stack h \/ stack v <= p -> bytes h p = bytes v p) ->
    (forall r, r <> RSP -> r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r h = get_reg S64 r v) ->
    List.length (firstn 4 ws) = List.length words -> bare y = fill bank (firstn 4 ws) words h ->
    line_at a (address_of a resume) = Some resume -> placed_at code resume (finish generic res (pop k)) ->
    (forall i, (resume <= i < resume + List.length (finish generic res (pop k)))%nat -> cut i = false) ->
    run (cut target) next target t) -> exists cfg, lreachable ge lo l cfg /\ run (cut pc) cfg pc v.
Proof.
  intros s sy lo ps n k mem ys fn run program Receipt Ready Back Held Fresh Empty Root A D Words
    Range Floor Pack Types Enough Count Fit Var Unique Plan Ctx Inputs Object Ret Link Own Read LocalTarget Cut Labels Here Open Done.
  pose proof (BufferedBase.public _ _ _ _ Ready) as Public.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Pair.
  destruct Pair as (Below & _ & _ & Lim & _). fold s in Below,Lim.
  set (d := PacketTransfer.physical public).
  assert (Loan : backed d v).
  { intros x X. apply Back. unfold BufferedOrigin.lent. now rewrite (proj1 Public). }
  assert (Page : forall t p, backed d t -> limit (call_machine d) - stack_slack <= p -> p <= stack (call_machine d) -> accessible S64 p t = true).
  { intros t p Map Low High. refine (BufferedScan.stack_word _ _ _ _ _ Public _ Low High).
    intros x X. unfold BufferedOrigin.lent in X. rewrite (proj1 Public) in X. exact (Map x X). }
  set (resume_at := ProviderLoan.next a mode OutsideStep result ge lo public cut rep).
  assert (Entry : exists cfg, lreachable ge lo l cfg /\
    run_by (ProviderLoan.restricted a mode) (OutsideStep:=OutsideStep) FileCall.owned (fun _ => result public)
      ge lo cut resume_at d false cfg pc v).
  { refine (SelectSnapshotEnter.enter_by w md a (ProviderLoan.restricted a mode) ge cut resume_at d pc v K ro arrays
      callers m fuel g xs prefix_values first b pl ctx im generic need ws res body target
      (lreachable ge lo l) (LocatedReplay.replay md ge public) Receipt (BufferedBase.physical _ _ _ Public) Page Loan
      (fun cfg Eq => ProviderLoan.retained _ _ _ _ _ _ _ _ (Held cfg Eq)) Fresh Empty Root A D Words _ _ _
      Enough Count Fit Var Unique Plan Ctx Inputs Object Ret Link Own Read LocalTarget Labels Here
      (fun i I => Open i (conj (Nat.lt_le_incl _ _ (proj1 I)) (proj2 I))) _).
    - change (504 <= stack v <= stack (call_machine public)-24). lia.
    - change (limit (call_machine public) - stack_slack <= stack v - 504). lia.
    - intros tmp Eq. rewrite <- Eq. exact (packet_values w md d tmp v K ro arrays m xs b _ _ _ _ _ _ _ g _ Pack Types Var Enough Eq Fresh Empty Root
        (ProviderLoan.retained _ _ _ _ _ _ _ _ (Held tmp Eq))).
    - intros y resume more arr words h inner t init next Path Past Grow Handles Prior State Canon Load Args SP Map Same Reg Size Image Line End Tail.
      rewrite Cut. apply as_tree,SelectRun.leaf.
      refine (Done y resume more arr words h Path Past Grow Handles Prior _ Canon Load _ SP Map Same Reg Size Image Line End Tail).
      + destruct State as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10]. constructor; try assumption. destruct A9. constructor; assumption.
      + intros Private Low High. change (stack t + 8 + pop k <= stack s) in High.
        destruct (Args (BufferedLoan.private _ _ _ _ (BufferedBase.private_root _ _ _ _ Ready) Private) Low
          ltac:(change (stack t + 8 + pop k <= stack (call_machine public)); lia)) as (Pkt & Roots & _).
        split; [exact Pkt|]. split; [exact Roots|].
        destruct (packet_values w md public next v K ro arrays m xs b _ _ _ _ _ _ _ g _ Pack Types Var Enough eq_refl Fresh Empty Root
          (Held next eq_refl)) as (extra & aux & zs & _ & _ & _ & _ & Given & _).
        refine (slots c inner _ ys _ k Given _ Low High).
        rewrite length_app, (SelectSnapshotEnter.length_body g _ _ _ _ Var Given). reflexivity. }
  destruct Entry as (cfg & Path & Tree). exists cfg. split; [exact Path|].
  pose proof (ProviderLoan.transfer a mode OutsideStep result ge lo public cut rep cut
    ltac:(auto) _ _ _ _ Tree) as Run.
  assert (L : List.length program <> 0%nat).
  { unfold program,rest,variadic_adapter. cbn zeta. destruct (typed_locations _ _) as [[ls ns] nx]. discriminate. }
  rewrite Open by lia. exact Run.
Qed.
End Public.

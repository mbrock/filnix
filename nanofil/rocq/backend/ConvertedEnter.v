(** The processor must have permission to read the arguments it
    just copied. We first let the IR make its [[snapshot]]. Its
    pointer to the copy then authorizes those reads. The packet-indexed
    handler will use this entry proof. No top-level theorem uses it yet. *)

From Backend Require BufferEntry.
From Stdlib Require Import List String ZArith Lia.
From Backend Require SelectLocalStart.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint SelectRouting Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditInterface Amd64StaticUsesLines Amd64AuditWorld Amd64File Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64Labels Located LocatedAllocation Gimso SelectRep SelectStack SelectDriver SelectCall SelectPacket
  SelectFile SelectRoutes SelectRetained SelectGenericWords SelectHomes SelectVariadicStep SelectVariadicRoute
  SelectSnapshotAccess SelectSnapshotArgs SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout
  SelectSnapshotStage SelectSnapshotReceive SelectSnapshotPredict SelectSnapshotPacket SelectSnapshotRun
  SelectSnapshotLines SelectSnapshotSeed SelectSnapshotLive.
From Backend Require SelectRuntime OpenLocated PacketRoot PacketTransfer SelectSnapshotEnter
  ProviderValues ProviderLoan ProviderReceipt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import MissEntry ConvertedPath.
From Backend Require ConvertedValues BufferBody PacketFacts.

(** The private body starts with the converted arguments and a pointer to the original packet. *)
Theorem enter {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) (mode : routing a) ge cut rep c pc v K ro arrays fuel site prefix_values conv first bs b
    before flags pl ctx im generic need ws res body target :
  let g := call_function c in let m := call_memory c in let xs := call_arguments c in
  let callers : list (lframe * Semantics.pending) := [] in
  let s := call_machine c in let sy := Abi.module_symbols md in let lo := layout_of md in
  let ps := fn_params g in let n := List.length ps in let k := List.length (Abi.fast_params ps) in
  let mem := SelectVariadicStep.promoted m xs b in let private_args := prefix_values ++ [SelectVariadicStep.hidden m xs b] in let fn := private_body g in
  let run := run_by mode BufferEntry.owned result ge lo cut rep c in
  let program := rest generic need ws res in
  fn_blocks g = first::bs -> fuel < 0 ->
  entry w md c before flags site prefix_values conv ctx -> PacketRoot.backed c v -> (forall cfg, lc_mem cfg = mem -> retained_on w md c cfg v K ro arrays) ->
  (xs <> [] -> fresh m (packet_request xs) b) -> (xs = [] -> b = 0) -> (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) ->
  get_reg S64 RAX v = b -> get_reg S64 RDX v = b -> forallb snapshot_word xs = true ->
  504 <= stack v <= stack s-24 -> limit s - stack_slack <= stack v - 504 ->
  (n <= 32)%nat -> (k <= 64)%nat -> variadic_func g = true ->
  (forall x k, In (k,x) (fn_params fn) -> In (P,x) (fn_params fn) -> k = P) ->
  Abi.lower_function sy g = Some pl -> allocated_context sy g pl = Some ctx ->
  parameters im (allocated_placement g pl ctx) (body_sources g) (incoming_registers pl) = true ->
  Abi.public_object g = Some (GenericOnly need ws res) ->
  linked_word rt (generic ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  (forall h, SelectRuntime.represents_memory w h mem -> accessible S64 body h = true /\ line_at a (read_at S64 (bytes h) body) = Some target) ->
  (forall state, line_at a (SelectRuntime.word_at state (get_reg S64 RSI state)) = Some target -> stays mode SelectFastCall.indirect_line state) ->
  unique_labels code = true -> placed_at code pc program -> (target <= pc \/ pc + List.length program <= target)%nat ->
  (forall i, (pc <= i < pc + List.length program)%nat -> cut i = false) ->
  (forall y resume (more : tracked) arr words h,
    let inner := child generic g private_args mem y body (address_of a resume) in let t := call_machine inner in
    let init := seed rt inner im (lo_place lo g) (body_sources g) (bindings fn private_args) in
    let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel in
    path OutsideStep md ge c prefix_values xs next ->
    (forall d, K d -> more d) -> (forall kind i, handles K kind i -> handles more kind i) ->
    (forall d e, object_region d (m_regions mem) = Some (mkRegion d e Stack Live) -> more d -> K d) ->
    retained_on w md c next v more ro arr ->
    Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params fn) private_args ->
    loaded (lo_place lo g) (bindings fn private_args) init ->
    (private_change s v t -> limit t - stack_slack <= stack t -> stack t + 8 + pop k <= stack s ->
      SelectCall.packet fn private_args t /\ incoming_roots w md more mem ro t (lc_frame next) /\ borrowed c inner /\
      forall i, In (LocStack i) (inputs fn) -> 0 <= i) ->
    stack h = stack v - pop k -> mapped h = mapped v ->
    (forall p, p < stack h \/ stack v <= p -> bytes h p = bytes v p) ->
    (forall r, r <> RSP -> r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r h = get_reg S64 r v) ->
    List.length (firstn 4 ws) = List.length words -> bare y = fill bank (firstn 4 ws) words h ->
    line_at a (address_of a resume) = Some resume -> placed_at code resume (finish generic res (pop k)) ->
    (forall i, (resume <= i < resume + List.length (finish generic res (pop k)))%nat -> cut i = false) ->
    run (cut target) next target t) -> exists cfg, path OutsideStep md ge c prefix_values xs cfg /\ run (cut pc) cfg pc v.
Proof.
  intros g m xs callers s sy lo ps n k mem private_args fn run program Blocks Fuel Ready Back Held Fresh Empty Root A D Words
    Range Floor Count Fit Var Unique Plan Ctx Inputs Object Link Own Read LocalTarget Labels Here Apart Open Done.
  set (d := PacketTransfer.physical c).
  destruct Ready as (Source & Pack & Types & _ & Ret & _ & Sep & _).
  destruct Source as (_ & Label & _ & Body & Preserve & _).
  pose proof Pack as (_ & Len & Conv & _ & Sent & _).
  assert (Enough : (n <= List.length xs)%nat).
  { pose proof (List.Forall2_length (proj2 (PacketFacts.described _ _ _ _ _ _ Sent))) as Size.
    unfold SelectImport.buffer_args in Size. rewrite !length_map in Size. unfold n,ps,g,xs. lia. }
  assert (Adapter : PacketRoot.adapter c = true).
  { unfold BufferEntry.label in Label. cbv zeta in Label. fold g in Label. rewrite Object in Label.
    unfold PacketRoot.adapter. cbv zeta. fold g. injection Label as Eq. now rewrite Var,Eq,String.eqb_refl. }
  assert (Keep : preservation w md d) by (destruct Preserve; constructor; assumption).
  assert (Pages : forall t p, backed d t -> limit s - stack_slack <= p -> p <= stack s -> accessible S64 p t = true).
  { intros t p Map Low High. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
    rewrite Map by (apply SelectRetained.lent_stack; change (limit s - stack_slack <= p+i < stack s+8); lia).
    apply (BufferBody.pages _ _ _ Body). fold s. lia. }
  assert (Loan : backed d v) by (intros x X; apply Back; now apply (PacketTransfer.physical_loan c x Adapter)).
  set (stop := fun j => orb (Nat.eqb j target) (cut j)).
  set (resume_at := ProviderLoan.next a mode OutsideStep result ge lo c cut rep).
  assert (Off : forall i, (pc < i < pc + List.length program)%nat -> stop i = false).
  { intros i I. unfold stop. rewrite Open,Bool.orb_false_r by lia. apply Nat.eqb_neq. lia. }
  assert (Entry : exists cfg, path OutsideStep md ge c prefix_values xs cfg /\
    run_by (ProviderLoan.restricted a mode) (OutsideStep:=OutsideStep) FileCall.owned (fun _ => result c)
      ge lo stop resume_at d false cfg pc v).
  { refine (SelectSnapshotEnter.enter_by w md a (ProviderLoan.restricted a mode) ge stop resume_at d pc v K ro arrays
      callers m fuel g xs prefix_values first b pl ctx im generic need ws res body target
      (path OutsideStep md ge c prefix_values xs) (fun _ => True) _ Keep Pages Loan
      (fun cfg Eq => ProviderLoan.retained _ _ _ _ _ _ _ _ (Held cfg Eq)) Fresh Empty Root A D Words Range Floor _
      Enough Count Fit Var Unique Plan Ctx Inputs Object Ret Link Own Read LocalTarget Labels Here Off _).
    - intros init Load. split; [|exact I].
      exact (ConvertedPath.receipt OutsideStep md ge c prefix_values site conv first bs fuel init b Sep Conv Blocks Var Fuel Words Fresh Load).
    - intros tmp Eq. destruct (ConvertedValues.values w md c tmp v K ro arrays b before flags site prefix_values conv Pack Types Var Eq Fresh Empty Root
        (Held tmp Eq)) as (more & arr & zs & Grow & Handles & Prior & New & Given & Fetch).
      exists more,arr,zs. rewrite <- Eq. exact (conj Grow (conj Handles (conj Prior (conj (ProviderLoan.retained _ _ _ _ _ _ _ _ New) (conj Given Fetch))))).
    - intros y resume more arr words h inner t init next Path _ Grow Handles Prior State Canon Load Args SP Map Same Reg Size Image Line End Tail.
      assert (At : stop target = true) by (unfold stop; now rewrite Nat.eqb_refl).
      rewrite At. apply as_tree,SelectRun.leaf.
      refine (Done y resume more arr words h Path Grow Handles Prior _ Canon Load _ SP Map Same Reg Size Image Line End _).
      + destruct State as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10]. constructor; try assumption. destruct A9. constructor; assumption.
      + intros Private Low High. destruct (Args Private Low High) as (Pkt & Roots & Loaned & Slots).
        split; [exact Pkt|]. split; [exact Roots|]. split; [|exact Slots]. right.
        destruct Loaned as [Eq|L]; [|exact L].
        intros i Slot. change (In (LocStack i) (inputs (call_function inner))) in Slot.
        rewrite Eq in Slot. contradiction.
      + intros i I. specialize (Tail i I). now apply Bool.orb_false_iff in Tail as [_ T]. }
  destruct Entry as (cfg & Path & Tree). exists cfg. split; [exact Path|].
  pose proof (ProviderLoan.transfer a mode OutsideStep result ge lo c cut rep stop
    ltac:(intros j H; now apply Bool.orb_false_iff in H as [_ H]) _ _ _ _ Tree) as Run.
  assert (L : List.length program <> 0%nat).
  { unfold program,rest,variadic_adapter. cbn zeta. destruct (typed_locations _ _) as [[ls ns] nx]. discriminate. }
  rewrite Open by lia. exact Run.
Qed.

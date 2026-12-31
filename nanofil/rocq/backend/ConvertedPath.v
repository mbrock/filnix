(** A signature miss changes the named parameters but leaves the
    [[snapshot]] intact. The packet-indexed handler will use this path
    to keep both lists together. No top-level theorem uses it yet. *)

From Backend Require BufferEntry.
From Stdlib Require Import List String ZArith Lia.
From Backend Require SelectLocalStart.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import SelectRouting Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditInterface Amd64StaticUsesLines Amd64AuditWorld Amd64File Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64Labels Located LocatedAllocation Gimso SelectRep SelectStack SelectDriver SelectCall SelectPacket
  SelectFile SelectRoutes SelectRetained SelectGenericWords SelectHomes SelectVariadicStep SelectVariadicRoute
  SelectSnapshotAccess SelectSnapshotArgs SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout
  SelectSnapshotStage SelectSnapshotReceive SelectSnapshotPredict SelectSnapshotPacket SelectSnapshotRun
  SelectSnapshotLines SelectSnapshotSeed SelectSnapshotLive.
From Backend Require Import SelectRuntime SelectContext SelectMap SelectReturn SelectRelease SelectFramedSafety.
From Backend Require PacketRoot OpenLocated BufferedOrigin BufferBody BufferReturn SelectInv SelectAdapterExit
  SelectFileExit Ledger LinkedIR SelectVariadicDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A packet binds the converted prefix and saves the entire original list. *)
Definition path E md ge c ys xs l := exists fuel fr st,
  fuel < 0 /\ BufferedOrigin.entry_frame (BufferedOrigin.packet ys xs) (call_function c) xs = Some fr /\
  loaded (lo_place (layout_of md) (call_function c)) (fr_env fr) st /\
  OpenLocated.open_lreachable E ge (layout_of md) (mkLConfig (Located.placed fr st) [] (call_memory c) fuel) l.

From Stdlib Require Import Relations.
From Nanofil Require Single Evidence.
From Backend Require ProviderReceipt SelectNamedTarget.

(** The entry receipt records which IR frame owns the copy. *)
Lemma receipt E md ge c ys site conv first bs fuel init base :
  let g := call_function c in let xs := call_arguments c in let m := call_memory c in
  let fixed := bindings g ys in
  SelectNamedTarget.separate g = true -> indirect_call_conv g (site_result site) (site_args site) xs = Some (Converted ys conv) -> fn_blocks g = first::bs -> variadic_func g = true -> fuel < 0 ->
  forallb snapshot_word xs = true ->
  (xs <> [] -> fresh m (packet_request xs) base) ->
  loaded (lo_place (layout_of md) g) (put va_snapshot (SelectVariadicStep.hidden m xs base) fixed) init ->
  path E md ge c ys xs (mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None
    (Enter (b_label first) None)) [] (SelectVariadicStep.promoted m xs base) fuel).
Proof.
  intros g xs m fixed Sep Conv Blocks Var Fuel Words Fresh Load.
  assert (Len : List.length ys = List.length (fn_params g)).
  { unfold indirect_call_conv in Conv. cbv zeta in Conv. rewrite length_map in Conv.
    destruct (Nat.ltb _ _) eqn:Enough; [discriminate|]. apply Nat.ltb_ge in Enough.
    destruct (map2_option _ _ _) as [zs|] eqn:Eq in Conv; [|discriminate]. injection Conv as <- _.
    assert (Size : forall (X Y Z : Type) (op : X -> Y -> option Z) us vs ws,
      map2_option op us vs = Some ws -> List.length ws = List.length us).
    { intros X Y Z op us. induction us as [|x us IH]; intros [|y vs] ws Test; try discriminate.
      - now injection Test as <-.
      - cbn in Test. destruct (op x y); [|discriminate]. destruct (map2_option op us vs) eqn:T; [|discriminate].
        injection Test as <-. cbn. now rewrite (IH _ _ T). }
    rewrite (Size _ _ _ _ _ _ _ Eq),length_combine,!length_map,length_firstn. lia. }
  assert (Absent : lookup va_snapshot fixed = None) by (apply (proj1 (SelectNamedTarget.separate_spec g Sep))).
  set (fr := Semantics.mkFrame g fixed (SelectLocalStart.pending g) None (Snapshot xs (b_label first))).
  assert (Frame : packet_frame g (ys,xs) = Some fr).
  { unfold packet_frame. rewrite Blocks,Var,<- Len,Nat.ltb_irrefl,firstn_all. reflexivity. }
  exists fuel,fr,init. split; [exact Fuel|]. split; [exact Frame|]. split.
  - change (loaded (lo_place (layout_of md) g) fixed init). intros n k x Temp Read. apply (Load n k x Temp).
    rewrite Single.lookup_put_ne; [exact Read|congruence].
  - apply rt_step,OpenLocated.located_core. exact (ProviderReceipt.copy_packet md ge [] m fuel g xs first init base fixed Load Words Fresh).
Qed.

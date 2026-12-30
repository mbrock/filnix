(** Which values will the function see when it starts? We compute
    them from the arguments and the address of their copy. Changes
    to the processor flags cannot affect these values. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Evidence.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AuditWorld
  Amd64AuditInterface Amd64StaticUsesLines Amd64File Located LocatedAllocation Gimso SelectRep SelectCall SelectDriver
  SelectPacket SelectInstall SelectHomes SelectSnapshotLoad SelectSnapshotPredict SelectVariadicStep
  SelectSnapshotPacket.
From Backend Require LocatedNeed LocatedLive SelectRetained.
Import ListNotations.
Local Open Scope Z_scope.

Definition child target g ys m y body addr :=
  mkFunctionCall target (private_body g) ys m (push_address (prepared y body) addr).

Lemma flags rt target g ys m y body addr im pm src e :
  seed rt (child target g ys m (bare y) body addr) im pm src e =
  seed rt (child target g ys m y body addr) im pm src e.
Proof.
  assert (Bits : value_of rt (child target g ys m (bare y) body addr) = value_of rt (child target g ys m y body addr)).
  { unfold value_of. reflexivity. }
  unfold seed. now rewrite Bits.
Qed.

Lemma installed rt md target g ys m y body addr pl rc im :
  let sy := Abi.module_symbols md in let pm := lo_place (layout_of md) g in
  let inner := child target g ys m y body addr in let f := private_body g in
  let src := SelectRetained.body_sources g in let e := bindings f ys in
  Abi.lower_function sy g = Some pl -> allocated_context sy g pl = Some rc ->
  parameters im (allocated_placement g pl rc) src (incoming_registers pl) = true ->
  SelectCall.packet f ys (call_machine inner) -> loaded pm e (seed rt inner im pm src e).
Proof.
  intros sy pm inner f src e Plan Ctx Test Args.
  assert (Place : pm = allocated_placement g pl rc).
  { change (function_placement sy g = allocated_placement g pl rc). unfold function_placement. now rewrite Plan,Ctx. }
  rewrite <- Place in Test. set (env := World (call_machine inner) m (fun _ => false) (fun _ => CNone)).
  exact (seed_loaded rt inner im pm src e env (bounds (from_plan pl (rc_cx rc))) eq_refl _ (Args env eq_refl) Test).
Qed.

Lemma snapshot m md g xs b st fixed : let pm := lo_place (layout_of md) g in
  variadic_func g = true -> length fixed = length (fn_params g) ->
  loaded pm (bindings (private_body g) (fixed ++ [hidden m xs b])) st -> xs <> [] ->
  lookup va_snapshot (view pm st) = Some (WPtr (mkPtr b (Ro (Memory.new_id m b)))).
Proof.
  intros pm Var Enough Load Ne. apply LocatedLive.view_read.
  - apply in_map_iff. exists (va_snapshot,P). split; [reflexivity|]. unfold pm,layout_of.
    rewrite LocatedNeed.allocated_inventory. unfold function_temps. apply in_or_app. left. apply in_map_iff.
    exists (P,va_snapshot). split; [reflexivity|]. unfold Abi.body_params. rewrite Var. apply in_or_app. right. now left.
  - intros k Temp. apply Load; [exact Temp|]. rewrite converted_bindings,lookup_put_same by assumption.
    now destruct xs.
Qed.

(** The adapter adds a pointer to the copy after the four named arguments.
    We check how the private body receives those values in registers and on
    the stack. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Steps ExternalMachine.
From Backend Require Import Asm Plan Abi Layout EmitData Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  SelectFootprint Amd64Published Amd64NativeHeap SelectLocalSpace Amd64AllocatedHome
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64StaticUsesLines
  Amd64AuditCompiler Amd64Compiled Gimso Located LocatedAllocation SelectTerms SelectRep
  SelectStack SelectHeap SelectRuntime SelectContext SelectFramedSafety SelectIndirectLink SelectImport
  SelectCall SelectDriver SelectReturn SelectAdapterFrame SelectReservation.
From Backend Require SelectPacket SelectNamedTarget SelectVariadicDepth SelectSnapshotLayout
  SelectFramed SelectInv SelectRetained SelectFileExit SelectHomes SelectInstall SelectSuspended
  SelectSnapshotLines Amd64LoopGuard LocatedTyped SelectGenericSend SelectFunctionGet
  SelectSnapshotPacket SelectVariadicStep.
Import ListNotations Semantics.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectCrossEdge PacketImage PacketFixture PacketHeap PacketStates PacketTrace PacketIR PacketFirst PacketBodyCut.
From Backend Require OpenLocated SelectMap SelectForwardWindow.
From Stdlib Require Import Relations.
Definition body := SelectHomes.private_body leaf.
Definition ys := firstn 4 xs ++ [SelectVariadicStep.hidden m xs 16].
Definition srcs := SelectRetained.body_sources leaf.
Definition pm := lo_place (SelectDriver.layout_of other) leaf.
Definition e := bindings body ys.
Definition item0 : plan_item.
Proof. let z := eval vm_compute in (items other) in lazymatch z with ?x :: _ => exact x end. Defined.
Definition im0 := SelectHomes.body_image leaf (lowered item0) (context item0).
Definition inner := mkFunctionCall (impl_symbol (pl_sig (lowered item0)) (name_text (fn_name leaf))) body ys t body_state.
From Nanofil Require Import Maps Evidence.
Definition K0 := plain (fun i => i = PacketHeap.id).
Definition ro0 (_ : oid) := true.
Definition arr0 (_ : oid) := 0.
Definition image0 := match im0 with Some im => im | None => SelectInstall.start_image (fun _ => SelectInstall.Zero) end.
Definition st := SelectHomes.seed (rt B) inner image0 pm srcs e.
Definition entered := mkLConfig (mkLFrame leaf st [] None (Enter (TAtom "entry") None)) [] t (-1).
Definition world0 := Amd64AuditWorld.World body_state t ro0 (fun _ => CNone).
Lemma actual_root : home_lower W K0 t ro0 body_state 16 (Ro PacketHeap.id).
Proof. left. left. split; [exact (RegionRoot t ro0 PacketHeap.id obj eq_refl)|right; now exists PacketHeap.id]. Qed.
Lemma paired0 w : Amd64AuditWorld.initial w = body_state ->
  SelectPacket.paired_at w (home_lower W K0 t ro0 body_state) (fn_params body) [] srcs e.
Proof.
  destruct w as [s mem r sh]. cbn [Amd64AuditWorld.initial]. intros -> n.
  let ls := eval vm_compute in srcs in change srcs with ls.
  let vs := eval vm_compute in e in change e with vs.
  cbn [Term.lookup]. repeat match goal with |- context [name_eqb n ?x] => destruct (name_eqb n x) eqn:? end.
  6: { intros [H|[H|[H|[H|[H|[]]]]]]; injection H as <-; discriminate. }
  all: match goal with H : name_eqb _ _ = true |- _ => apply term_eqb_eq in H; subst n end.
  all: split; [vm_compute; tauto|].
  all: split; [vm_compute; reflexivity|].
  1: { exists 16. split; [vm_compute; reflexivity|exact actual_root]. }
  all: exists 0; split; [vm_compute; reflexivity|apply zero_lower].
Qed.
Lemma packet0 : SelectCall.packet_at body ys srcs body_state.
Proof. intros w H. exact (SelectPacket.packet_pair body ys w _ (paired0 w H)). Qed.
Lemma seed_any c0 : SelectCall.packet_at body ys srcs (call_machine c0) -> loaded pm e (SelectHomes.seed (rt B) c0 image0 pm srcs e).
Proof.
  intro Packet. set (ww := Amd64AuditWorld.World (call_machine c0) t ro0 (fun _ => CNone)).
  refine (SelectHomes.seed_loaded (rt B) c0 image0 pm srcs e ww (bounds (from_plan (lowered item0) (rc_cx (context item0)))) eq_refl (SelectPacket.lower_argument body ys srcs) (Packet ww eq_refl) _).
  vm_compute; reflexivity.
Qed.
Lemma loaded0 : loaded pm e st.
Proof.
  exact (seed_any inner packet0).
Qed.
Local Opaque body_state.
Lemma incoming0 : SelectRetained.incoming_roots W other K0 t ro0 body_state (lc_frame entered).
Proof.
  intros n I. destruct (SelectPacket.packet_root body ys world0 (home_lower W K0 t ro0 body_state) n (src:=srcs) (paired0 world0 eq_refl) I) as (a & l & ptr & lw & A & P0 & L & R).
  exists a,l,ptr,lw. split; [exact A|]. split; [|now split]. apply loaded0; [|exact P0].
  destruct I as [H|[H|[H|[H|[H|[]]]]]]; injection H as <-; vm_compute; tauto.
Qed.

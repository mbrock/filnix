(** The collector follows the private caller's links but the public
    caller owns the stack. We extend the collector's map with the new
    [[frame]] and its incoming pointer arguments. *)
From Backend Require BufferedEntryArrays BufferedAccess.
From Backend Require BufferedBase BufferedSegment BufferedFrame FixedSender BufferedLoan BufferedScan BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require SelectCall SelectWire LocatedNeed SelectMapEntry SelectInstall SelectEntry.
From Backend Require SelectAuxEntry SelectAuxRow SelectAuxKeep.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64StaticUsesLines Amd64File Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectRuntime
  SelectStack SelectReturn SelectRetained SelectInv SelectMap SelectMapChain SelectMapOuter SelectMapOrigin SelectMapKeep
  SelectMapLocal SelectMapMove SelectDriver Amd64Survives.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require RootScan RootSaved PacketRoot ProviderRoot ArrivalArrays.

Lemma install_map_access w md rt c root inner cs ls f pl rc im v K ro src e :
  let base := call_machine c in let s := call_machine inner in let m := call_memory inner in
  let env := Amd64AuditWorld.World s m ro (fun _ => CNone) in
  validated md -> BufferedAccess.setup w md c root -> origin_links w rt -> FixedSender.backed c s ->
  surviving base s -> metadata_kept w base s -> chain md (call_machine root) cs s s ls ->
  Forall2 (SelectSuspended.caller md rt s) cs ls -> limit base - stack_slack <= stack s+8 ->
  mapped_slots w base K m s -> metadata_kept w s v -> mapped v = mapped s -> SelectEntry.untouched s v ->
  In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  frame rc s v -> exit_area rc s v -> stack s mod 16 = 8 -> SelectEntry.origin_set rt f rc s v ->
  paired env (fun low cap => exists lw, incoming env low = Some lw /\ home_lower w K m ro s lw cap) src e ->
  SelectInstall.agrees rt rc inner im v -> SelectMapEntry.check_entry_slots rc pl im src = true -> mapped_slots w base K m v.
Proof.
  intros base s m env Valid Ready Origins Back Links Init Chain Count Floor (Pages & Words & Arrays) Meta Map Safe Fn Plan Frame Area Align Origin Args Image Test.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Max & Lim & TLS).
  pose proof (BufferedAccess.public _ _ _ _ Ready) as G.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Low.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & T & L & _).
  rewrite T in TLS. rewrite L in Lim. fold base in TLS,Lim,Low.
  destruct (BufferedAccess.limits _ _ _ G) as (_ & Apart & _). fold base in Apart.
  pose proof (proj1 (BufferedScan.suspended_shape_access w md rt root c cs s s ls (stack s+8) Valid Ready Origins Back Links Pages Init Chain Count (conj Floor (Z.le_refl _)) ltac:(fold base; unfold thread_reserve; lia))) as Shape.
  assert (NZ : rc_framed rc = true -> frame_link rc s <> 0).
  { intro H. pose proof (proj1 (exit_link _ _ _ Area H)). pose proof (exit_low _ _ _ Area). unfold frame_link,at_slot. lia. }
  assert (Full : metadata_kept w base v).
  { intros x X. destruct (Init x X) as [A B], (Meta x X) as [C D]. now rewrite C,D,A,B. }
  split; [unfold outer_mapped; now rewrite Map|]. split.
  2: { apply (SelectAuxRow.frame_arrays _ _ _ _ _ _ _ _ TLS Frame eq_refl NZ). split.
       - intro Framed.
         exact (BufferedEntryArrays.entry_arrays w md c K m f pl rc rt inner im src v _ G
           Apart ltac:(fold s base; lia) Lim Align Area Image Test Framed
           (BufferedScan.loaded_origin_access _ _ _ _ v _ _ "c"%string _ G Origins Full Fn Plan (or_intror (or_introl eq_refl)) (Origin Framed))).
       - eapply private_aux with (low:=stack s+8) (u:=s); [| | |exact Meta|exact Map|].
         + lia.
         + exact Shape.
         + unfold top_link in *. now rewrite TLS.
         + intros x X Away _. apply Safe; [right; lia|now rewrite TLS]. }
  apply (frame_words _ _ _ _ _ _ _ _ TLS Frame eq_refl NZ). split.
  - intros Framed i I.
    destruct (BufferedScan.loaded_origin_access _ _ _ _ v _ _ "c"%string _ G Origins Full Fn Plan (or_intror (or_introl eq_refl)) (Origin Framed))
      as (_ & _ & _ & _ & Total & _).
    eapply classified_more with (K:=K); [exact Meta| |exact (fun _ _ H => H)|eapply SelectMapEntry.entry_words; [exact Args|exact Image|exact Test|exact Framed|]].
    + intros x obj Live At. split; [exact Live|now exists obj].
    + unfold ordinary,word_at in I. unfold word_at,entry_plan,share_param_lowers in Total.
      pose proof (read_at_range S32 (bytes v) (word_at v (word_at v (frame_link rc s+8))+36)) as A.
      pose proof (read_at_range S32 (bytes v) (word_at v (word_at v (frame_link rc s+8))+40)) as B.
      unfold word_at in A,B. destruct (shared_flights f); cbn [pl_frame fr_roots] in Total; lia.
  - eapply saved_map; [split|exact Meta|intros; apply Safe; [right; lia|assumption]].
    + now rewrite TLS.
    + unfold top_link in *. now rewrite TLS.
Qed.
Definition install_map w md rt c root inner cs ls f pl rc im v K ro src e valid setup :=
  install_map_access w md rt c root inner cs ls f pl rc im v K ro src e valid (BufferedAccess.prepared _ _ _ _ setup).

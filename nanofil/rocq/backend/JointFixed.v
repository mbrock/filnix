(** A fixed entry uses the ordinary stack argument slots. We transfer
    the selection proof to the common rule for a caller that might
    instead have received a buffer. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage
  ImageViews ImageExtended SelectDriver SelectFile OpenLocated SelectRouting.
From Backend Require JointPolicy JointInvariant BufferedOrigin PacketRoot BufferEntry PacketDriver
  DirectManifest NextChoice LinkedIR PacketAccessChange BufferedEvent DirectSelect ReturnCut ProviderCursor.
Import ListNotations.
From Backend Require Import Amd64Compiled Amd64AuditCompiler Plan Layout Emit.
From Backend Require JointFamilies DirectGrants Regs SendCut PushPlan.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {pointer : JointInvariant.test count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let actual := PushPlan.actual (extra:=extra) raw V providers.
Let route evidence := SendCut.mode (extra:=extra) raw V providers pointer locate units relocate start first evidence Linked Services.
Definition driver_by evidence := forall i D c p os, let A := files i in let md := program A in let w := active_world V i D in
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary ->
  ready w md c -> force_pieces (Regs.module_code_allocated md) = Some os ->
  label_pc (code A) (call_label c) = Some p ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
    A = File md (output_lines os) (rt A) a (env A) (table A) ->
    policy_of m = policy_of (route evidence i D BufferedOrigin.ordinary) ->
    returns_outside a c -> services m w md c ->
    DirectSelect.starts_here (LinkedIR.E_link_roots extra L) (ReturnCut.result (extra:=extra) L w (env A)) md (env A) _ _ a m c p.
Definition Driver := driver_by actual.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let E := LinkedIR.E_link_roots extra L.
Let result := ReturnCut.result (extra:=extra) L w (env A).
Section Policy.
Variable evidence : @SendCut.evidence count.
Let mode := route evidence i D BufferedOrigin.ordinary.
Let cursor := JointInvariant.cur_by (extra:=extra) pointer raw locate units relocate V providers start first Linked Services evidence
  (SharedExit.at_label (extra:=extra) raw V providers i D c) i D c BufferedOrigin.ordinary.
Lemma fixed p : ready w (program A) c -> label_pc (code A) (call_label c) = Some p ->
  DirectSelect.starts_here E result (program A) (env A) _ _ (addr A) mode c p ->
  cursor p (call_machine c).
Proof.
  intros Ready At (cut & rep & l & Restart & (fuel & init & s & Neg & (fr & st & Frame & Load & _ & Eq) & Path) & Tree).
  pose proof (BufferedEvent.fixed _ _ _ Ready) as Fixed.
  unfold BufferedOrigin.buffered in Fixed. apply orb_false_iff in Fixed as [Adapter Buffer].
  pose proof (PacketAccessChange.fixed (addr A) E (policy_of mode) result (env A) (layout_of (program A)) c cut rep _ _ Ready) as Both.
  apply ProviderCursor.handoff. split.
  - exact (proj1 (PacketManifest.extends (extra:=extra) raw units V providers locate relocate i D) c p At).
  - exists cut,rep,l. unfold SharedExit.at_label,BufferedOrigin.fixed_buffer. rewrite Buffer,Adapter. split.
    + intros m q u Prefix Run. apply (proj1 (Both _ _ _ _)). apply Restart; [exact Prefix|]. now apply (proj2 (Both _ _ _ _)).
    + split; [|exact (proj1 (Both _ _ _ _) Tree)]. exists s. split; [|exact Path].
      exists fr,st,fuel. split; [exact Neg|]. split; [exact Frame|]. now split.
Qed.

Lemma start_by p : driver_by evidence -> built A ->
  DirectGrants.guarded_grants files V first locate relocate ->
  JointFamilies.Helpers raw locate relocate V providers first ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary ->
  ready w (program A) c -> label_pc (code A) (call_label c) = Some p ->
  cursor p (call_machine c).
Proof.
  intros Run (_ & _ & (os & Build & Listing & _) & _) Grants Helpers Entry Ready At.
  pose proof Entry as (_ & _ & _ & _ & Outside & _ & Frame & _).
  pose proof (BufferedEvent.fixed _ _ _ Ready) as Fixed.
  pose proof (Helpers i D c Grants Frame (proj1 (proj1 (initial_call _ _ _ Ready))) ltac:(congruence)) as Sites.
  unfold BufferedOrigin.lender in Sites. rewrite Fixed in Sites.
  apply (fixed p Ready At). refine (DirectSelect.listing_start E result A mode c p os w Listing Outside Sites _).
  exact (Run i D c p os Entry Ready Build At).
Qed.
End Policy.
Definition start_fixed := start_by actual.
End Image.
End PrivateRoots.

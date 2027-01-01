(** A [[getter]] in another file may run constant relocations while
    the caller waits. The provider supplies the code and the runtime
    permissions. The caller still owns the stack and its [[root|roots]]. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64File Amd64Checks Amd64GetterCold Located Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge
  FunctionImage ImageViews FileCuts.
From Backend Require DirectManifest NextChoice DirectProvider DirectGrants Joint JointInvariant
  GetterState GetterMatch BufferedOrigin BufferedVisit ColdRequest BufferEntry PacketRoot
  PacketTransfer ImageOrigin ImagePolicy ImageRoutes SelectExternal SelectHelper SelectRetained
  SelectCold ImageCold ColdGetter ColdOrigin ColdVisit LinkedStack Push Frozen ImageEnvironment
  StackWindow SelectGetterRoots ImageGetterRow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A packet caller already lent the shorter frame. An ordinary
    caller lends its own frame. Neither lender loses any more slots
    when the provider asks for the physical loan. *)
Lemma lender c : ImageOrigin.lender (BufferedOrigin.lender c) = BufferedOrigin.lender c.
Proof.
  unfold BufferedOrigin.lender. destruct (BufferedOrigin.buffered c) eqn:B.
  - apply BufferedVisit.physical_lender.
  - unfold BufferedOrigin.buffered in B. apply orb_false_iff in B as [A _].
    unfold ImageOrigin.lender. now rewrite A.
Qed.

Section Image.
Context {count : nat} {extra : list Values.ptr}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable i j : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let B := files j.
Let w := active_world V i D.
Let W := active_world V j D.
Let d := BufferedOrigin.lender c.

(** The two lock helpers keep their existing contract. For the third
    call we need permission only at a reached relocation instruction
    in the provider, with the suspended caller's physical loan. *)
Definition batch q p u := forall log r v m, depth log O ->
  reaches files locate relocate i d (into i p u j q :: log) j r v ->
  nth_error (code B) r = Some (ins0 "call" [plt SelectHelper.relocator]) ->
  represents_memory W v m -> site (call_machine d) SelectHelper.relocator v ->
  coherent v (lock_state W (bytes v) (tls (call_machine d))) ->
  valid_call W SelectHelper.relocator v /\ borrows W d SelectHelper.relocator v.

(** The link rules exclude both a local definition and a transfer
    to another file. The relocation helper therefore runs here. *)
Lemma outside r v : built B -> image_linked files locate units relocate -> services_at files locate V j ->
  nth_error (code B) r = Some (ins0 "call" [plt SelectHelper.relocator]) ->
  local_call (code B) (ins0 "call" [plt SelectHelper.relocator]) = None /\
  foreign files locate relocate j (ins0 "call" [plt SelectHelper.relocator]) v = None.
Proof.
  intros (_ & _ & Comp & _) Linked Services Line.
  pose proof (SelectExternal.compiled_external _ _ SelectHelper.relocator Comp eq_refl) as Local.
  split; [exact Local|].
  pose proof (ImageRoutes.runtime files locate units relocate V j Linked Services r _ v Line Local eq_refl) as Here.
  unfold ImagePolicy.leaves in Here. destruct (foreign _ _ _ _ _ _); [discriminate|reflexivity].
Qed.

(** A supplier that grants the provider's helper calls for this
    caller need not prove a separate fact about the relocation table. *)
Lemma from_loans q p u : built B -> image_linked files locate units relocate -> services_at files locate V j ->
  Joint.loans raw V providers locate relocate j D c -> batch q p u.
Proof.
  intros Build Linked Services Loans log r v m _ _ Line Memory Site Lock.
  destruct (outside r v Build Linked Services Line) as [Local Stay].
  eapply (Loans SelectHelper.relocator v m); [|exact Local|exact Stay|exact Memory|now left|exact Lock|discriminate].
  unfold DirectGrants.names. apply in_flat_map. exists (ins0 "call" [plt SelectHelper.relocator]).
  split; [exact (nth_error_In _ _ Line)|now left].
Qed.

Lemma permissions q p u : built B -> image_linked files locate units relocate -> services_at files locate V j ->
  ImageCold.permissions files locate relocate V D i d [Amd64GetterCold.begin_name;Amd64GetterCold.end_name] j q p u -> batch q p u ->
  ImageCold.permissions files locate relocate V D i d ColdGetter.helpers j q p u.
Proof.
  intros Build Linked Services Pair Grant log r key v m Depth Run Line Names Memory Site Lock Guard.
  unfold ColdGetter.helpers in Names. destruct Names as [<-|[<-|[<-|[]]]].
  - exact (Pair _ _ _ _ _ Depth Run Line (or_introl eq_refl) Memory Site Lock Guard).
  - exact (Pair _ _ _ _ _ Depth Run Line (or_intror (or_introl eq_refl)) Memory Site Lock Guard).
  - destruct (Grant _ _ _ _ Depth Run Line Memory Site Lock) as [Valid Loan].
    split; [exact (proj2 (outside r v Build Linked Services Line))|].
    split; [exact Valid|]. split; [exact Loan|]. unfold d. now rewrite lender.
Qed.

(** The continuation remembers the public binding. The private body
    uses the same machine and memory, even when the public entry
    received a packet instead of stack arguments. *)
Definition reply := ColdRequest.reply files V i D c.

Lemma restore l K ro u g t : cold_result files w i d l K ro u g true t -> reply l K ro u g t.
Proof.
  unfold reply,ColdRequest.reply,d,BufferedOrigin.lender. destruct (BufferedOrigin.buffered c); [|auto].
  unfold cold_result. rewrite BufferedVisit.physical_lender.
  intros (Keep & Frame & Save & Lock & Pub & AX & DX & K' & ro' & arr' & Growth & Held & Rest).
  split; [exact Keep|]. split; [exact Frame|]. split; [exact Save|]. split; [exact Lock|].
  split; [exact Pub|]. split; [exact AX|]. split; [exact DX|]. exists K',ro',arr'.
  split; [exact Growth|]. split; [exact (BufferedVisit.retain _ _ (PacketTransfer.physical c) c _ _ _ _ _ eq_refl Held)|exact Rest].
Qed.

Lemma protect how : BufferedOrigin.source w (program A) c how ->
  ColdOrigin.preservation_and_separation w (program A) d.
Proof.
  intro Src. unfold d,BufferedOrigin.lender. destruct (BufferedOrigin.buffered c) eqn:Buf.
  - exact (BufferedVisit.protected _ _ _ _ Src).
  - unfold BufferedOrigin.buffered in Buf. apply orb_false_iff in Buf as [Adapter Buffer].
    destruct how.
    + cbn [BufferedOrigin.source] in Src. unfold BufferedOrigin.fixed_buffer in Src. rewrite Buffer in Src.
      split; [exact (ColdOrigin.source_preservation _ _ _ Src)|exact (ColdOrigin.private_outside _ _ _ Src)].
    + destruct Src as (_ & Label & _). unfold BufferEntry.buffer in Buffer. now rewrite Label,String.eqb_refl in Buffer.
Qed.

(** The getter saves the return address at the crossing. Its local
    execution starts with the same label and machine whether we name
    the caller by its public binding or by the frame it lent. *)
Lemma prefix p u : ImagePolicy.prefix files locate relocate i c p u ->
  ImagePolicy.prefix files locate relocate i d p u.
Proof.
  intros (log & Run & Depth). exists log. split; [|exact Depth].
  eapply BufferedVisit.replay; [|apply eq_sym,StackWindow.machine_of_lender|exact Run].
  unfold d,BufferedOrigin.lender. now destruct (BufferedOrigin.buffered c).
Qed.

Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.

(** Both continuations return the checked address to the body that
    made the call. The public binding retains the roots, so we move
    them back to the physical frame before resuming that body. *)
Theorem resume n jpc g a its l u K ro t :
  ColdGetter.request files locate relocate V T data hs s frames gs i n j jpc g a its l u ->
  value_only_import (program A) n -> environment_of (program A) (rt A) (env A) -> honest w (rt A) ->
  reply l K ro u g t -> SelectGetterRoots.getter_return w (program A) (env A) d n u l K ro t.
Proof.
  intros (Test & _) Value Env Honest Answer.
  destruct (ColdGetter.sound files locate relocate V T data hs s frames gs i D _ _ _ _ _ _ Test Value Env Honest)
    as (_ & Bind & Import & _).
  destruct Bind as (_ & flag & _ & Other & _ & _ & Lookup). rewrite Import in Other. injection Other as <-.
  unfold imported_data in Import. destruct (existsb _ _) eqn:L; [|discriminate].
  assert (Keep : SelectCold.intact w d u t).
  { unfold reply,ColdRequest.reply in Answer. unfold d,BufferedOrigin.lender. destruct (BufferedOrigin.buffered c) eqn:Buf.
    - exact (proj1 Answer).
    - unfold BufferedOrigin.buffered in Buf. apply orb_false_iff in Buf as [Adapter _].
      unfold cold_result,ImageOrigin.lender in Answer. rewrite Adapter in Answer. exact (proj1 Answer). }
  unfold reply,ColdRequest.reply in Answer. destruct (BufferedOrigin.buffered c);
    destruct Answer as (_ & _ & Word & Lock & Pub & X & Y & K' & ro' & arr & Grow & After & _).
  all: exists (payload_base g),(object_cap (global_id (payload_base g)) true),K',ro',arr.
  all: split; [exact Lookup|]; split; [exact Keep|]; split; [now right|].
  all: split; [unfold d; now rewrite StackWindow.machine_of_lender|]; split; [exact X|]; split; [exact Y|].
  all: split; [exact Grow|]; split; [exact (BufferedVisit.retain _ _ c d _ _ _ _ _ (eq_sym (StackWindow.machine_of_lender c)) After)|].
  all: destruct Pub as (_ & _ & AX & DX); pose proof (linked_data _ _ Honest _ _ _ Import) as Link;
    unfold w in Link; rewrite L in Link; destruct Link as [Range _];
    exact (proj2 (ImageGetterRow.data_home files V i D _ _ _ _ _ _ _ _ _ After Import ltac:(lia) ltac:(lia))).
Qed.

(** The checker fixes the provider and its return address. The
    linked entry supplies the caller's binding and the bound on its
    registered frame. Only the provider's helper calls need grants. *)
Theorem visit {loader} how log rest n q p u v l K ro arr g a its :
  built A -> built B -> JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  ImagePolicy.prefix files locate relocate i c p u ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  nth_error (code A) p = Some (ins0 "call" [plt (DirectProvider.sym_of n)]) -> pushable files i p u ->
  value_only_import (program A) n -> ColdGetter.request files locate relocate V T data hs s frames gs i n j q g a its l u ->
  room c u -> SelectRetained.retained_on w (program A) c l u K ro arr -> SelectCold.entry_roots w c l K u ->
  LinkedStack.on_stack raw V providers start first -> image_linked files locate units relocate -> services_at files locate V j ->
  ImageCold.permissions files locate relocate V D i d [Amd64GetterCold.begin_name;Amd64GetterCold.end_name] j q p u -> batch q p u ->
  JointInvariant.visit (extra:=extra) raw locate relocate V providers first
    ((Suspend i (S p) D c (reply l K ro u g),how)::rest) j i D c how q v.
Proof.
  intros (Valid & _ & _ & Env) Build (Called & _ & [Src _] & Honest & _) Prefix
    (_ & _ & _ & op & suf & args & h & Line & Step) At Push Value (Test & Away & Miss & _) Room State Roots
    Runtime Linked Services Pair Grant.
  fold A in Line. assert (Eq : ins0 "call" [plt (DirectProvider.sym_of n)] = Ins op suf args) by congruence. rewrite <- Eq in Step.
  unfold step in Step. rewrite Away in Step. unfold enter_local in Step. destruct (_ && _)%bool; [|discriminate].
  assert (Start : v = push_address u (address_of (addr A) (S p))) by (inversion Step; reflexivity).
  subst v. clear Step Eq.
  pose proof (Runtime j D (LinkedStack.reached_with (extra:=extra) raw units V providers locate relocate start first i D c how Called)) as Service.
  destruct (ColdGetter.sound files locate relocate V T data hs s frames gs i D _ _ _ _ _ _ Test Value Env Honest)
    as (Route & Data & Import & Row & PC & _ & Decl & Table & Fits & _).
  assert (Request : ImageCold.request_for files locate relocate V D i d
    (BufferedOrigin.source w (program A) c how) (ColdVisit.body files j ColdGetter.helpers n true)
    (ImageCold.permissions files locate relocate V D i d ColdGetter.helpers j q p u)
    j q n p u l K ro arr g true (cold_result files w i d l K ro u g true)).
  { split; [exact At|]. split; [exact Away|]. split; [now apply prefix|]. split; [exact Src|].
    split; [exact Build|]. split; [exact Service|]. split; [exact Route|]. split; [exact (PC p At)|].
    split; [exact Push|]. split; [unfold room,d; now rewrite StackWindow.machine_of_lender|].
    split; [exact Data|]. split; [exact Import|]. split; [exact Row|]. split.
    - exists (LRo (TAtom "export")),8,its,[EmitData.FlReadonly]. split; [exact Decl|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Fits|]. intros _. split; [simpl; auto|now exists a].
    - split; [exact (permissions q p u Build Linked Services Pair Grant)|]. split; [exact Miss|].
      split; [exact (BufferedVisit.retain _ _ c d _ _ _ _ _ (eq_sym (StackWindow.machine_of_lender c)) State)|].
      split; [|reflexivity]. unfold d,BufferedOrigin.lender. now destruct (BufferedOrigin.buffered c). }
  destruct (ColdVisit.visit_for files locate relocate V D i d j p u q _ ColdGetter.helpers n l K ro arr g true _ (protect how)
    (or_introl eq_refl) (or_intror (or_introl eq_refl)) Request) as (state & All & Start).
  eapply (GetterState.package (extra:=extra) raw locate relocate V providers first i j D c how p _ rest q _ state);
    [exact (proj1 Route)|exact Valid|exact Src| |exact Start].
  intros r t Here. destruct (All _ _ Here) as (Rec & Prog & Lines & Own & _ & Run).
  split; [exact Rec|]. split; [exact Prog|]. split.
  - unfold d,BufferedOrigin.lender in Own. destruct (BufferedOrigin.buffered c) eqn:Buf.
    + intros ir access Touch. exact (GetterMatch.physical _ _ _ _ _ _ (Own ir access Touch)).
    + unfold BufferedOrigin.buffered in Buf. apply orb_false_iff in Buf as [Adapter Buffer].
      assert (Agree : BufferEntry.buffer c = PacketRoot.adapter c) by congruence.
      unfold owns,BufferEntry.owned. rewrite Agree. exact Own.
  - split; [exact Lines|]. intros op' suf' args' h' action z Instr Next.
    destruct (Run _ _ _ _ _ _ Instr Next) as [Go|[[Back Answer]|(key & why & _ & Halt & _)]];
      [now left|right; left; split; [exact Back|now apply restore]|right; right; now exists key,why].
Qed.
End Image.

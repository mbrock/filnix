(** The [[fast-generic-convention|adapter]] starts at the public label. The loader identifies the
    private label, and selection supplies a continuation for the body. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended SelectRouting OpenLocated
  Amd64Compiled Amd64AuditCompiler SelectDriver.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint PacketRoot RootProvider JointFamilies JointInvariant
  JointPolicy ProviderCursor PacketDriver LinkedIR ImageOrigin ImagePolicy RootKind RootPaths RootPosition ProviderDelivery
  LibraryOffer SelectFastCall Ownership.
From Backend Require AdapterRows AdapterStart SendCut PushPlan DirectGrants.
Import ListNotations.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition loans {rt ls} {a:addresses rt ls} (m:routing a) w md c outside :=
  sites_for_by (fun p u => SelectRouting.needs (code:=ls) w p /\ reaches m c p u /\
    forall line, nth_error ls p = Some line -> stays m line u) outside w md (ImageOrigin.lender c) a.

(** The loader and the compiler describe the same lines. Substituting
    the listing also transports the addresses that depend on it. *)
Lemma listing E A (m:routing (addr A)) c (test:PacketRoot.adapter c = true) p os w outside :
  code A = output_lines os -> returns_outside (addr A) c -> loans m w (program A) c outside ->
  sites_for_by (service_prefix m w c) (match m with FileRun _ _ => fun x => line_at (addr A) x = None
    | ImageRun _ _ away _ _ _ => away end) w (program A) (ImageOrigin.lender c) (addr A) ->
  (forall (a:addresses (rt A) (output_lines os)) (r:routing a),
    A = File (program A) (output_lines os) (rt A) a (env A) (table A) -> policy_of r = policy_of m ->
    returns_outside a c -> loans r w (program A) c outside -> RootKind.support w (program A) os a r c ->
    RootProvider.selected E w (program A) (rt A) (env A) c test p (output_lines os) a r) ->
  RootProvider.selected E w (program A) (rt A) (env A) c test p (code A) (addr A) m.
Proof. destruct A as [md ls rt a ge tbl]. cbn. intros -> Out L S Run. exact (Run a m eq_refl eq_refl Out L S). Qed.

Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let E := LinkedIR.E_link_roots extra L.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let mode evidence i D how := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how
  (JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first evidence i D) Linked (Services i).

(** The body proof must accept the state that the prologue constructs.
    Whenever the machine reaches another cut in that state relation,
    the proof must supply the next segment of execution. *)
Definition restart_by evidence := forall i D c (test:PacketRoot.adapter c = true) os,
  let A := files i in let w := active_world V i D in let md := program A in
  entry i D c BufferedOrigin.ordinary -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File md (output_lines os) (rt A) a (env A) (table A) -> policy_of m = policy_of (mode evidence i D BufferedOrigin.ordinary) ->
  let sites := RootKind.support w md os a m in
  exists rep, (forall l p u, RootPaths.executing l -> RootPosition.body E w md os a (env A) c test true sites [] c l p u ->
    exists next, Located.lreachable (env A) (layout_of md) l next /\ rep c next p u) /\
  forall l p u, reaches m c p u -> rep c l p u -> run_by m (OutsideStep:=E) BufferEntry.owned
    (ProviderDelivery.result E w (env A)) (env A) (layout_of md) (cuts os md) rep c false l p u.

(** Once the body can restart, the checked adapter and the helper loans
    suffice to begin execution at the public label. *)
Theorem adapter_by evidence : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first ->
  JointFamilies.Helpers raw locate relocate V providers first -> restart_by evidence ->
  forall i D c p, entry i D c BufferedOrigin.ordinary -> PacketRoot.adapter c = true ->
  label_pc (code (files i)) (call_label c) = Some p ->
  JointInvariant.cur_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services evidence
    (SharedExit.at_label (extra:=extra) raw V providers i D c) i D c BufferedOrigin.ordinary p (call_machine c).
Proof.
  intros (Good & _ & _ & _ & _ & _ & _ & (Pass & _) & _) Grants Supply Helpers Restart i D c p Entry Test At.
  pose proof Entry as (Called & _ & Source & Honest & Out & _ & Frame & Space & _ & Link & _).
  pose proof (proj1 (proj2 (Supply i D c _ Called Frame (proj1 Source)))) as Loans.
  destruct Source as [Source _]. unfold BufferedOrigin.source,BufferedOrigin.fixed_buffer in Source.
  rewrite Test,Bool.andb_false_r in Source.
  apply (proj1 (StackWindow.physical_space (active_world V i D) c ltac:(unfold BufferedOrigin.fixed_buffer; now rewrite Test,Bool.andb_false_r))) in Space.
  pose proof (Helpers i D c Grants Frame (proj1 (PacketRoot.Generic.initial_call _ _ _ Source)) Loans) as Help.
  pose proof (AdapterStart.loans (extra:=extra) (pointer:=JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services i D c evidence Test Help) as Sites.
  destruct (Good i) as (Valid & [Plain Reads] & (os & Build & Code & Unique) & Env).
  pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as Check.
  unfold Joint.file_check_with in Check. apply andb_true_iff in Check as [_ Check]. fold owner files in Check,Build.
  rewrite Build in Check. apply andb_true_iff in Check as [_ Rows].
  destruct (AdapterRows.find_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Source) as (x & X & Fn & Act & Ok).
  apply (AdapterStart.cursor (extra:=extra) (pointer:=JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services i D c evidence p Test).
  refine (listing E (files i) _ c Test p os _ _ Code Out Sites Sites _).
  intros a m Eq Policy Outside Site Support. fold owner files in Code,Unique,Link. rewrite Code in At,Unique.
  specialize (Link Test). rewrite Eq in Link.
  assert (Local : forall u target, line_at a (word_at u (get_reg Amd64Word.S64 RSI u)) = Some target -> stays m SelectFastCall.indirect_line u).
  { intros u target Hit. unfold stays. rewrite Policy. apply (AdapterRows.local_body files locate relocate i u target).
    rewrite Eq. exact Hit. }
  destruct (AdapterRows.prepared raw V providers i os _ _ _ a m _ c _ _ p x Code eq_refl Source Space Support Honest
    (conj Valid (conj Plain (conj Reads (environment_base _ _ _ Env)))) Build Unique At Outside Site X Fn Act Ok Link Local)
    as (b & bs & im & ws & res & address & Ready).
  destruct (Restart i D c Test os Entry Build a m Eq Policy) as (rep & Include & Again).
  exact (RootProvider.select E _ _ _ _ c Test p os a m true _ x b bs im ws res address _ rep Ready Include Again).
Qed.
Definition restart := restart_by (PushPlan.actual (extra:=extra) raw V providers).
Theorem adapter : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
  JointFamilies.Helpers raw locate relocate V providers first -> restart ->
  forall i D c p, entry i D c BufferedOrigin.ordinary -> PacketRoot.adapter c = true ->
  label_pc (code (files i)) (call_label c) = Some p ->
  JointInvariant.cur (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services i D c BufferedOrigin.ordinary p (call_machine c).
Proof.
  intro G. pose proof G as (_ & _ & _ & _ & _ & _ & _ & _ & Grants & _ & _ & Supply & _).
  exact (adapter_by _ (SendCut.named_before _ _ _ _ _ _ _ _ _ _ _ (JointFamilies.before_rows arms _ _ _ _ _ _ _ _ _ _ _ G)) Grants Supply).
Qed.
End Image.
End PrivateRoots.

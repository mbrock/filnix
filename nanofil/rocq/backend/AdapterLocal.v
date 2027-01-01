(** A variadic function can call a function in the same file while
    the adapter waits for its result. The linker cannot redirect the
    call if its target has a strong definition in this file. *)
From Stdlib Require Import List String Bool ZArith Relations.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64Compiled
  Located Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectRouting SelectFamilies.
From Backend Require JointFamilies JointInvariant LinkedIR BufferedOrigin PacketRoot NextChoice DirectManifest LibraryOffer
  ImageLocalBindings AdapterSplit JointItems RootCallRow ImageLibrary SelectRun SendCut.
From Backend Require Import Amd64ProcedureLoop.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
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
Context {E : OpenIR.effect}.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Context {loader : option ColdRequest.snapshot}.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let gates := SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Section Rows.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.

(** The call segment ends at the callee's entry, so it cannot exit
    the file. We carry the original adapter and its account to that cut. *)
Lemma local_call_with : gates -> PacketRoot.adapter c = true -> entry i D c BufferedOrigin.ordinary ->
  force_pieces (module_code_allocated md) = Some os ->
  SelectRun.leaves (policy_of m) = ImagePolicy.leaves files locate relocate i ->
  AdapterSplit.with_effect raw V providers i D c os a m E (fun x => fam_call_for true md x = true /\
    forallb (ImageLocalBindings.local_line (code A)) (emitted x) = true).
Proof.
  intros (Good & _ & _ & _ & _ & _ & _ & (Pass & _) & _) Test (_ & _ & _ & Honest & _) Built Policy
    x l p u inner Site Cut Prefix Start Now Path Bank [Ok Lines].
  destruct (Good i) as (_ & _ & (out & Build & Code & Unique) & _).
  change (force_pieces (module_code_allocated md) = Some out) in Build.
  rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  pose proof (JointItems.family raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) Pass i os Built) as All.
  assert (Stay : stays_on m (emitted x)).
  { intros line InLine v. apply forallb_forall with (x:=line) in Lines; [|exact InLine].
    destruct line as [| |op suf args|]; try discriminate. unfold ImageLocalBindings.local_line in Lines.
    destruct (String.eqb_spec op "call") as [->|Other]; [|now apply ordinary_here].
    destruct suf, args as [|arg tail]; try discriminate.
    destruct arg; try discriminate. destruct e as [[z|name]|]; try discriminate.
    destruct tail; [|discriminate]. destruct (label_pc _ _) as [q|] eqn:Label; [|discriminate].
    rewrite andb_true_iff,Nat.ltb_lt,negb_true_iff in Lines. destruct Lines as [Range Strong].
    assert (No : ~ In (Dir (DWeak (LSym name))) (code A)).
    { intro Hit. assert (Found : existsb (ImageLocalBindings.weak name) (code A) = true).
      { apply existsb_exists. exists (Dir (DWeak (LSym name))). split; [exact Hit|apply String.eqb_refl]. }
      congruence. }
    unfold stays. rewrite Policy. exact (ImageLibrary.direct_here files locate i units relocate name q v Linked
      (ImageLocalBindings.no_override files units i name No) (ImageLocalBindings.no_outside files locate units relocate i name No) Label Range). }
  pose proof (RootCallRow.call_preserving (OutsideStep:=E) w md os a ge (result:=fun _ _ _ _ _ => False)
    ltac:(split; intros; contradiction) m Honest Built Unique All x c l p u inner Test Ok Site Start (conj Now (conj Path Bank)) Stay) as Run.
  apply as_tree in Run. apply as_tree. eapply SelectRun.carry_path with (root:=l); [| | |exact Run|apply rt_refl].
  - auto.
  - intros last j v _ [At Facts]. split; [reflexivity|]. split; [exact At|]. left. now exists inner.
  - contradiction.
Qed.

Lemma local_call evidence : gates -> PacketRoot.adapter c = true -> entry i D c BufferedOrigin.ordinary ->
  force_pieces (module_code_allocated md) = Some os ->
  policy_of m = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate start first evidence Linked Services i D BufferedOrigin.ordinary) ->
  AdapterSplit.with_effect raw V providers i D c os a m E (fun x => fam_call_for true md x = true /\
    forallb (ImageLocalBindings.local_line (code A)) (emitted x) = true).
Proof.
  intros G Test Entry Built Policy. exact (local_call_with G Test Entry Built (f_equal SelectRun.leaves Policy)).
Qed.
End Rows.
End Image.
End PrivateRoots.

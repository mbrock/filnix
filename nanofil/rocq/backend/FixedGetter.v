(** A getter can fetch a function address from another file. We use
    the image's getter contract to resume the fixed caller with the
    address that the loader registered. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64AuditDecode Amd64Checks Amd64Labels Located Gimso SelectTerms
  SelectCrossEdge FunctionImage ImageViews SelectRep SelectDriver SelectInv SelectRouting
  SelectGetterForm SelectGetterRun.
From Backend Require Ownership ImageGet ImagePolicy SelectRuntime SelectFamilies SelectRun DirectPolicy DirectProvider ImageGetterRow LinkedIR.
From Backend Require Import DirectGetter.
From Backend Require JointFamilies JointInvariant JointPolicy BufferedOrigin BufferedEvent NextChoice DirectManifest.
Import ListNotations.
Local Open Scope string_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count : nat}.
Context {pointer : JointInvariant.test count}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable i : id.
Variable D : SelectRuntime.footprint.
Let A := files i.
Let md := program A.
Let ge := env A.
Let w := active_world V i D.

Theorem run {E : OpenIR.effect} {result : FileCall.exit_contract} provide os (a : addresses (rt A) (output_lines os))
    (mode : routing a) c x l pc u : image_linked files locate units relocate -> services_at files locate V i ->
  validated md -> force_pieces (Regs.module_code_allocated md) = Some os -> code A = output_lines os ->
  unique_labels (output_lines os) = true -> environment_of md (rt A) ge -> SelectRuntime.honest w (rt A) ->
  SelectRuntime.ready w md c -> SelectRun.leaves (policy_of mode) = ImagePolicy.leaves files locate relocate i ->
  (forall p n j q v accept, DirectPolicy.visiting files locate relocate V i D c p n j q v accept ->
    SelectRun.request (policy_of mode) c p (ins0 "call" [plt (DirectProvider.sym_of n)]) v accept) ->
  supply files locate relocate V i D c provide -> accepts provide os md x = true -> site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
  inv_by w md os a ge true mode c l pc u ->
  run_by mode (OutsideStep:=E) FileCall.owned result ge (layout_of md) (cuts os md)
    (region_post (lc_mem l) (rep os md (inv_by w md os a ge true mode))) c false l pc u.
Proof.
  intros Linked Services Valid Built Code Unique Env Honest Ready Policy Visit Supply Test Site Cut Reach Inv.
  unfold accepts in Test. rewrite !andb_true_iff in Test. destruct Test as [[Get Visible] Remote].
  refine (getter_run_by w md os a ge mode Honest Valid Built Unique Env
    (fun y Y => SelectFamilies.origin_address md os a Built y "c" Y (or_introl eq_refl)) _ c x _ l pc u Get Site Cut Reach Inv).
  - intros n dst remote t Label Bound. unfold stays. rewrite Policy. rewrite <- Code in Label,Bound,Visible.
    exact (ImageGet.here files locate units relocate i n dst remote t Visible Linked Label Bound).
  - intros n Name Copy. rewrite Name in Remote. apply andb_true_iff in Remote as [Import Bind].
    specialize (Supply n Bind). split; [congruence|]. intros _.
    assert (Function : forall base, SelectRuntime.function_lower w n = Some base -> Term.lookup n (ge_globals ge) = Some (mkPtr base (Fn n))).
    { intros b Row. assert (Agree : agrees (at_file V i) ge n = true).
      { destruct Supply as [Lib|[Agree _]]; [now apply andb_true_iff in Lib as [Lib _]|exact Agree]. }
      unfold agrees in Agree.
      change (SelectRuntime.function_lower (at_file V i) n = Some b) in Row. rewrite Row in Agree.
      destruct (SelectRuntime.imported_data _ _); [discriminate|].
      destruct (Term.lookup _ _) as [[v cap]|]; [|discriminate]. destruct cap; try discriminate.
      rewrite !andb_true_iff,Z.eqb_eq in Agree. destruct Agree as [[_ ->] NameEq].
      apply term_eqb_eq in NameEq. now subst. }
    split; [exact Function|]. intros p v state K ro arr s line At Size Leaves Range Align Limit Low Sep Access State Roots Keep.
    rewrite Policy in Leaves.
    rewrite <- Code in At,Size. destruct Supply as [Lib|(_ & Check & Contract)].
    { unfold line in Leaves. rewrite (outside files locate units relocate V i n v Linked Services Lib (nth_error_In _ _ At)) in Leaves. discriminate. }
    destruct (imported_copy md os n Valid Built Import) as [Kind Missing]. specialize (Kind Copy).
    rewrite <- Code in Missing. unfold ImagePolicy.leaves in Leaves.
    destruct (foreign files locate relocate i line v) as [[j q]|] eqn:Hit.
    2: { unfold outside_call in Leaves. cbn [line helper_form ins0 plt] in Leaves. unfold A in Missing. rewrite Missing in Leaves. discriminate. }
    destruct (DirectProvider.resolved files locate relocate V i D n v j q Check Env Honest Kind Hit)
      as (Route & _ & _ & _ & Binding).
    assert (Receive : (exists b, function_binding files w i j n b) \/
      exists g flag, data_binding files w i j n g /\ SelectRuntime.imported_data w n = Some (g,flag) /\
        (SelectHelper.miss v g -> no_relocations files j n flag)).
    { destruct Binding as [Fn|(g & flag & Data & Row & Plain)]; [now left|]. right. exists g,flag. auto. }
    destruct (ImageGetterRow.receive files units relocate V i D c state v K ro arr n j
      Receive
      (fun _ => Function) Honest Ready (conj Range (conj Align (conj Limit (conj Low (conj Sep Access))))) State Roots Keep)
      as (accept & Request & Resume).
    exists accept. split; [|exact Resume]. exact (Visit p n j q v accept ltac:(
    split; [exact Check|]; split; [exact Kind|]; split; [exact Hit|]; split; [exact Route|];
    split; [split; [exact Size|split; [lia|apply Access; now left]]|];
    split; [exact Align|]; split; [exact Limit|]; split; [rewrite Limit; unfold stack_slack; lia|];
    split; [exact (proj2 Range)|]; split; [eexists; exact (SelectRetained.history_at _ _ _ _ _ _ _ _ State)|now split])).
Qed.
End Image.
Section Joint.
Context {count : nat}.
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
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Lemma visit i D c p n j q v accept : JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first ->
  SelectRuntime.ready (active_world V i D) (program (files i)) c ->
  DirectPolicy.visiting files locate relocate V i D c p n j q v accept ->
  JointInvariant.request (extra:=extra) pointer raw locate units relocate V providers start first i D BufferedOrigin.ordinary c p
    (ins0 "call" [plt (DirectProvider.sym_of n)]) v accept.
Proof.
  intros Offer Ready (Check & Kind & Hit & Route & Room & Align & Limit & Low & Range & [m Memory] & Contract & Ask).
  left. right. exists j,q. split; [exact Hit|]. split; [exact Room|]. split.
  - split; [left; right; left; eexists; reflexivity|]. split; [|intros [Bad|Bad]; discriminate]. intros y _ k _. right. exists n,m.
    unfold BufferedOrigin.lender. rewrite (BufferedEvent.fixed _ _ _ Ready).
    exact (conj eq_refl (conj Check (conj Kind (conj Route (conj Memory (conj Limit (conj Low (conj Range Contract)))))))).
  - exact (Offer i D c BufferedOrigin.ordinary j q p (ins0 "call" [plt (DirectProvider.sym_of n)]) v n accept Route eq_refl (or_introl Ask)).
Qed.
End Joint.
End PrivateRoots.

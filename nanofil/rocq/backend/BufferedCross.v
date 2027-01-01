(** A [[getter]] may reach another compiled file even while the caller
    runs on a private stack. The public call supplies the live roots,
    but only the physical stack loan survives the crossing. *)
From Backend Require FixedSender BufferedOrigin ImagePolicy DirectManifest NextChoice JointInvariant
  JointFamilies DirectGetter DirectProvider PacketTransfer BufferedReceive.
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64Checks Amd64AuditRegisters Amd64AuditTransfer Located Gimso SelectTerms SelectRep SelectRuntime
  SelectRetained SelectHelper SelectCold SelectGetter SelectGetterRoots SelectCrossEdge FunctionImage ImageViews.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require JointGetter JointPolicy SendCut PushPlan ChosenCall.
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
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.

Theorem remote_chosen {loader} chosen (source : @SendCut.evidence count) c how provide n p u l K ro arr :
  let s := call_machine c in let line := ins0 "call" [plt (getter_symbol (name_text n))] in
  image_linked files locate units relocate -> services_at files locate V i ->
  JointGetter.offers_chosen (extra:=extra) (loader:=loader) raw units V providers locate relocate start first chosen source ->
  honest w (rt A) -> environment_of md (rt A) ge -> BufferedOrigin.buffered c = true ->
  FixedSender.ready w md c how -> DirectGetter.supply files locate relocate V i D (BufferedOrigin.lender c) provide ->
  provide n = true -> (value_only_import md n \/ outside_name md n) ->
  label_pc (code A) (getter_symbol (name_text n)) = None ->
  (forall base, function_lower w n = Some base -> Term.lookup n (ge_globals ge) = Some (mkPtr base (Fn n))) ->
  nth_error (code A) p = Some line -> (S p < List.length (code A))%nat ->
  ImagePolicy.leaves files locate relocate i line u = true -> FunctionImage.room c u ->
  retained_on w md c l u K ro arr -> entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall x, ~ (limit s - stack_slack <= x < stack u) -> bytes t x = bytes u x) -> intact w (PacketTransfer.physical c) u t) ->
  exists accept, JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
    (ChosenCall.policy_with (extra:=extra) (loader:=loader) chosen pointer raw locate units relocate V providers start first source i D) c p line u accept /\
    forall t, accept t -> getter_return w md ge (PacketTransfer.physical c) n u l K ro t.
Proof.
  intros s line Linked Services Offer H Env Test Ready Supply Bind Kind Missing Function At Size Leaves Room State Roots Keep.
  destruct (Supply n Bind) as [Lib|(_ & Check & Contract)].
  { unfold line in Leaves. rewrite (DirectGetter.outside files locate units relocate V i n u Linked Services Lib (nth_error_In _ _ At)) in Leaves. discriminate. }
  unfold ImagePolicy.leaves in Leaves. destruct (foreign files locate relocate i line u) as [[j q]|] eqn:Hit.
  2: { unfold outside_call in Leaves. cbn [line helper_form ins0 plt] in Leaves. unfold A in Missing. rewrite Missing in Leaves. discriminate. }
  destruct (DirectProvider.resolved files locate relocate V i D n u j q Check Env H Kind Hit)
    as (Route & _ & _ & _ & Binding).
  assert (Receive : (exists b, function_binding files w i j n b) \/
      exists g flag, data_binding files w i j n g /\ imported_data w n = Some (g,flag) /\
        (miss u g -> no_relocations files j n flag)).
  { destruct Binding as [Fn|(g & flag & Data & Row & Plain)]; [now left|]. right. exists g,flag. auto. }
  pose proof (BufferedReceive.receive_by files units relocate V i D c how l u K ro arr n j Receive (fun _ => Function) H
    Test Ready Room State Roots) as Accept.
  destruct (Accept Keep) as (accept & Request & Resume). exists accept. split; [|exact Resume].
  destruct Room as (Range & Align & Limit & Low & Sep & Access). fold s in Range,Limit,Low,Sep.
  left. right. exists j,q. split; [exact Hit|]. split; [split; [exact Size|split; [lia|apply Access; now left]]|].
  split; [|exact (Offer i D c how j q p line u n accept Route eq_refl Request)].
  split; [left; right; left; eexists; reflexivity|]. split; [|intros [Bad|Bad]; discriminate].
  intros _ _ key _. right. exists n,(lc_mem l). split; [reflexivity|]. split; [exact Check|]. split; [exact Kind|].
  split; [exact Route|]. split; [exact (history_at _ _ _ _ _ _ _ _ State)|]. split; [exact Limit|].
  split; [rewrite Limit; unfold stack_slack; lia|now split].
Qed.
Definition remote_with {loader} := @remote_chosen loader false.
Definition remote := @remote_with None (PushPlan.actual (extra:=extra) raw V providers).
End Image.
End PrivateRoots.

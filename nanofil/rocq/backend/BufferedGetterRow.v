(** The loader decides whether a [[getter]] calls another compiled
    file or a runtime helper. Both routes return the same address
    and lower bound to the private frame. *)
From Backend Require BufferedItems BufferedLocalGetterRow FixedSender ImageGet SelectRuntime JointPolicy PushPlan
  SelectFamilies SelectRun LinkedIR OpenLocated JointFamilies JointInvariant BufferedOrigin NextChoice
  DirectManifest BufferedGetCore BufferedGetRun BufferedFunction BufferedData BufferedCross.
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64AuditDecode Amd64Checks Amd64Labels Located Gimso SelectTerms
  SelectCrossEdge FunctionImage ImageViews SelectRep SelectDriver SelectInv SelectRouting
  SelectGetterForm SelectGetterRun DirectGetter.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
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
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : SelectRuntime.footprint.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Section Indexed.
Variable evidence : @suspended count -> BufferedOrigin.binding -> id -> id -> SelectRuntime.footprint -> function_call -> BufferedOrigin.binding -> machine -> Prop.
Let mode := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how
  (JointInvariant.policy_by (extra:=extra) pointer raw locate units relocate V providers start first evidence i D) Linked (Services i).
Hypothesis Getter : forall p n u accept, let line := ins0 "call" [plt (getter_symbol (name_text n))] in
  JointInvariant.request (extra:=extra) pointer raw locate units relocate V providers start first i D how c p line u accept ->
  SelectRun.request (policy_of mode) c p line u accept.

Lemma imported {E result} provide n :
  JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first ->
  FixedSender.ready w md c how -> BufferedOrigin.laws w md c -> code A = output_lines os -> policy_of m = policy_of mode ->
  supply files locate relocate V i D (BufferedOrigin.lender c) provide -> provide n = true ->
  imported_ok md n = true -> copies_global md n -> BufferedGetCore.core E result w md os a ge m c n true.
Proof.
  intros Offer Sender Laws Code Policy Supply Bind Import Copy rep l p u K ro arr s line run Valid Built Unique Env Honest Ready Out Reach At Size Room State Roots Keep Continue.
  destruct (imported_copy md os n Valid Built Import) as [Kind Missing]. specialize (Kind Copy).
  assert (Function : forall base, SelectRuntime.function_lower w n = Some base -> Term.lookup n (ge_globals ge) = Some (mkPtr base (Fn n))).
    { intros b Row. assert (Agree : agrees (at_file V i) ge n = true).
      { destruct (Supply n Bind) as [Lib|[Agree _]]; [now apply andb_true_iff in Lib as [Lib _]|exact Agree]. }
      unfold agrees in Agree. change (SelectRuntime.function_lower (at_file V i) n = Some b) in Row. rewrite Row in Agree.
      destruct (SelectRuntime.imported_data _ _); [discriminate|].
      destruct (Term.lookup _ _) as [[v cap]|]; [|discriminate]. destruct cap; try discriminate.
      rewrite !andb_true_iff,Z.eqb_eq in Agree. destruct Agree as [[_ ->] NameEq]. apply term_eqb_eq in NameEq. now subst. }
  destruct (SelectRun.leaves (policy_of m) line u) eqn:Away.
  - destruct (BufferedCross.remote (extra:=extra) (pointer:=pointer) raw locate units relocate V providers start first i D c how provide n p u l K ro arr
      Linked (Services i) Offer Honest Env (proj1 Ready) Sender Supply Bind Kind ltac:(rewrite <- Code in Missing,At,Size; assumption) Function
      ltac:(rewrite <- Code in Missing,At,Size; assumption) ltac:(rewrite <- Code in Missing,At,Size; assumption) ltac:(rewrite Policy in Away; exact Away) Room State Roots Keep)
      as (accept & Request & Resume).
    apply as_tree. eapply SelectRun.transfer; [exact At| |exact Away|rewrite Policy; exact (Getter p n u accept Request)|].
    + exists (Basic (Invoke (getter_symbol (name_text n)))). split.
      * unfold file_decode. change (local_call _ _) with (label_pc (output_lines os) (getter_symbol (name_text n))). now rewrite Missing.
      * intros q len need Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
        destruct Room as (Range & Align & Limit & Low & Sep & Access).
        left. left. fold (stack u). rewrite wrap_small; [unfold stack_slack; lia|]. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia.
    + intros t Accepted _. exists l. split; [apply OpenLocated.lift_run,rt_refl|]. apply as_tree. exact (Continue t (Resume t Accepted)).
  - assert (Fn : (SelectRuntime.imported w n = true /\ exists b, SelectRuntime.function_lower w n = Some b) -> run false l p u).
    { intro F. exact (BufferedFunction.call w md a m ge rep c l p u n K ro arr Ready Honest F Function At Away Missing Room State Roots Keep Continue). }
    destruct Kind as [Data|Outside]; [|exact (Fn (BufferedOrigin.imports _ _ _ Laws n Outside))].
    destruct (BufferedOrigin.imported_values _ _ _ Laws n Data) as [(g & flag & obj & Row & _)|F]; [|exact (Fn F)].
    destruct Room as (Range & Align & Limit & Low & Sep & Access).
    exact (BufferedData.call w md a m ge rep c l p u n K ro arr Ready Honest ltac:(exists os; auto) Out Env Data
      ltac:(now exists g,flag) Reach At Away Missing (conj Low (proj2 Range)) Align State Roots Continue).
Qed.

Lemma row_by provide :
  JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first ->
  FunctionImage.built A -> SelectRuntime.honest w (rt A) -> BufferedOrigin.buffered c = true -> BufferedOrigin.laws w md c ->
  force_pieces (module_code_allocated md) = Some os -> policy_of m = policy_of mode ->
  BufferedItems.row (LinkedIR.E_link_roots extra (NextChoice.links files (DirectManifest.owner providers))) w md os a ge m how c (fun x => accepts provide os md x = true /\
    supply files locate relocate V i D (BufferedOrigin.lender c) provide).
Proof.
  intros Offer (_ & _ & (out & Build & Code & Unique) & Env) Honest Test Laws Built Policy
    x l p u inner Site Cut Reach Start Now Path Bank [Check Supply].
  pose proof Now as [Sender _ _ _ _ _ _ _ _ _ _ _ _].
  change (force_pieces (module_code_allocated md) = Some out) in Build.
  rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  unfold accepts in Check. rewrite !andb_true_iff in Check. destruct Check as [[Get Visible] Remote].
  refine (BufferedGetRun.row w md os a ge m c how Test Honest Env Built Unique
    (fun y Y => SelectFamilies.origin_address md os a Built y "c" Y (or_introl eq_refl))
    x l p u inner Site Cut Reach Start Now Path Bank (conj Get _)).
  intros n remote Name Copy Object. destruct remote.
  - rewrite Name in Remote. apply andb_true_iff in Remote as [Import Bind].
    exact (imported provide n Offer Sender Laws Code Policy Supply Bind Import Copy).
  - apply BufferedLocalGetterRow.local; [exact (Object eq_refl)|]. intros dst t Label Bound. unfold stays. rewrite Policy.
    rewrite <- Code in Label,Bound,Visible.
    exact (ImageGet.here files locate units relocate i n dst false t Visible Linked Label Bound).
Qed.
End Indexed.
Definition row := row_by (PushPlan.actual (extra:=extra) raw V providers) (fun _ _ _ _ ask => ask).
End Image.
End PrivateRoots.

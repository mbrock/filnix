(** The loader identifies the provider of a [[getter]]. The waiting
    caller determines which result the provider must return. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require BufferedOrigin BufferedGetter PacketRoot PacketTransfer BufferEntry SelectRetained PacketVisit ImageOrigin
  DirectManifest NextChoice BufferedVisit ImageGetter DirectProvider ColdVisit ImageCold.
From Backend Require JointFamilies JointInvariant PushPlan GetterState GetterMatch.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Visit.
Context {count:nat}.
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

(** The getter saves the caller's binding. Its reply suffices to
    resume the caller even when the caller entered through an adapter. *)
Theorem offer_with {loader} evidence : forall i D c how j q p x u n receive,
  getter_route files locate i j q n -> helper_form x = ins0 "call" [plt (getter_symbol (name_text n))] ->
  JointFamilies.Returns.requested raw V providers i D c how j n x u receive ->
  JointInvariant.offer_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first
    evidence i D j q how c p x u receive.
Proof.
  intros i D c how j q p x u n receive Route Form Request log rest v _ At Why _ _.
  exists receive,i,D,c,how. split; [|now intros t Reply].
  destruct Request as [Ordinary|[-> Buffered]].
  - eapply getter_call; eassumption.
  - eapply buffered_getter; eassumption.
Qed.

Corollary offer : JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first.
Proof. exact (offer_with (loader:=None) (PushPlan.actual (extra:=extra) raw V providers)). Qed.

(** A warm getter only needs the physical stack loan. A cold getter
    also calls two helpers, which must respect the saved binding. *)
Theorem visit_with {loader} : JointFamilies.GetVisit_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Proof.
  intros i D c how log rest j q p x u n receive v (Valid & _ & _ & Env) Build
    (_ & _ & [Src _] & Honest & _) Prefix (_ & _ & _ & op & suf & args & h & Line & Step)
    At Away Push Physical Route Form Req.
  rewrite At in Line. injection Line as Eq. rewrite <- Eq in Step. unfold step in Step. rewrite Away in Step.
  unfold enter_local in Step. destruct (_ && _)%bool; [|discriminate].
  assert (Start : v = push_address u (address_of (addr (files i)) (S p))) by (inversion Step; reflexivity).
  clear Step Eq. subst v. fold files in At,Away,Push,Route,Build,Env,Valid,Src,Honest.
  pose proof (GetterState.package (extra:=extra) raw locate relocate V providers first i j D c how p receive rest q
    (push_address u (address_of (addr (files i)) (S p)))) as Pack.
  destruct (Physical _ Form) as [[accept Visit]|(k & m & X & Check & Kind & _ & Mem & Limit & Low & High & Contract)].
  - destruct (PacketVisit.run files locate relocate V i D c j q p u x accept Build Honest Away Visit)
      as (state & Start & All).
    destruct Visit as (dst & pc & k & m & b & X & Hit & _ & R & _ & Bind & _ & _ & _ & _ & ->).
    change (foreign files locate relocate i x u = Some (dst,pc)) in Hit.
    rewrite Away in Hit. injection Hit as <- <-. rewrite X in Form.
    change (ins0 "call" [plt (getter_symbol (name_text k))] = ins0 "call" [plt (getter_symbol (name_text n))]) in Form.
    unfold getter_symbol in Form. cbn in Form. injection Form as Names.
    pose proof (GetterMatch.same files locate _ i j q c how k n b x u receive Build R Route Names Bind Req) as Reply.
    apply (Pack state (proj1 Route) Valid Src); [|exact Start]. rewrite Reply.
    intros r t Here. destruct (All _ _ Here) as (Rec & Prog & Own & InsAt & Run).
    split; [exact Rec|]. split; [exact Prog|]. split; [exact Own|]. split; [now left|].
    intros a s args' h' action z Instr Next. destruct (Run _ _ _ _ Instr Next); [now left|right; now left].
  - subst x. destruct (DirectProvider.resolved files locate relocate V i D k u j q Check Env Honest Kind Away)
      as (R & Row & PC & Same & _).
    assert (Bind : getter_binding files (active_world V i D) i j n).
    { destruct Req as [Ord|[_ (_ & _ & l & K & ro & arr & g & flag & Data & _)]]; [|right; now exists g].
      destruct Ord as [b [Fn|(g & Data & _)]|l K ro arr g flag _ _ Data _ _ _ _ _ _];
        [left; now exists b|right; now exists g|right; now exists g]. }
    change (ins0 "call" [plt (DirectProvider.sym_of k)] = ins0 "call" [plt (DirectProvider.sym_of n)]) in Form.
    injection Form as Names. specialize (Same n ltac:(unfold DirectProvider.sym_of; now rewrite Names) Bind). subst k.
    destruct (Contract _ _ _ Check Route Bind) as [Service Sites]. specialize (PC p At).
    match goal with |- ?G => assert (BufferedCase : BufferedGetter.request files (active_world V i D) c how i j n u receive -> G) end.
    2: { destruct Req as [Ord|[_ Buf]]; [|now apply BufferedCase].
      destruct Ord as [b Pair|l K ro arr g flag _ Ordinary Data Import Plain Miss Room Held Roots].
      * pose proof (proj1 (BufferedVisit.protected _ _ _ _ Src)) as Protected.
        destruct (ImageGetter.warm files locate relocate V i D (PacketTransfer.physical c) j q n p u m b Build Service
          (fun key g flag Cache x Range Stack => SelectRetained.entry_cache _ _ _ Protected key g flag Cache x Range (or_introl Stack))
          Route Row Mem Pair PC Push Limit Low High) as (state & Start & All).
        apply (Pack state (proj1 Route) Valid Src); [|exact Start]. intros r t Here.
        destruct (All _ _ Here) as (Rec & Prog & Own & InsAt & Run).
        split; [exact Rec|]. split; [exact Prog|]. split; [intros; apply GetterMatch.physical; now apply Own|].
        split; [now left|]. intros a s args' h' action z Instr Next. destruct (Run _ _ _ _ Instr Next); [now left|right; now left].
      * pose proof (GetterMatch.agreement _ _ _ Ordinary) as Agree.
        pose proof (Sites p u g flag At Away Data Import Plain Miss) as Helpers.
        destruct (PacketRoot.adapter c) eqn:Adapter.
        { apply BufferedCase. split; [unfold BufferedOrigin.buffered; now rewrite Adapter|]. split; [exact Src|].
          exists l,K,ro,arr,g,flag. unfold cold_result,ImageOrigin.lender. rewrite Adapter. now repeat first [assumption|reflexivity|split]. }
        unfold BufferedOrigin.lender,BufferedOrigin.buffered in Helpers. rewrite Agree,Adapter in Helpers. cbn [orb] in Helpers.
        destruct (ColdVisit.visit files locate relocate V D i c j p u q n l K ro arr g flag
          (cold_result files (active_world V i D) i c l K ro u g flag)
          ltac:(unfold ImageCold.request,ImageCold.request_by; repeat first [assumption|reflexivity|split])) as (state & All & Start).
        apply (Pack state (proj1 Route) Valid Src); [|exact Start]. intros r t Here.
        destruct (All _ _ Here) as (Rec & Prog & Lines & Own & _ & Run).
        split; [exact Rec|]. split; [exact Prog|]. split.
        -- unfold owns,BufferEntry.owned. rewrite Agree. exact Own.
        -- split; [exact Lines|]. intros a s args' h' action z Instr Next.
           destruct (Run _ _ _ _ _ _ Instr Next) as [Go|[Back|(key & why & _ & Halt & _)]];
             [now left|right; now left|right; right; now exists key,why]. }
    + intro Buf. pose proof Buf as (Buffered & _ & l & K & ro & arr & g & flag & Data & Import & Plain & Miss & _).
      specialize (Sites p u g flag At Away Data Import Plain Miss). unfold BufferedOrigin.lender in Sites. rewrite Buffered in Sites.
      destruct (BufferedVisit.visit files locate relocate V D i c j how n p u q receive Buf At Away Prefix Build Service Route PC Push Row Sites)
        as (state & All & Start).
      apply (Pack state (proj1 Route) Valid Src); [|exact Start]. intros r t Here.
      destruct (All _ _ Here) as (Rec & Prog & Lines & Own & _ & Run).
      split; [exact Rec|]. split; [exact Prog|]. split; [exact Own|]. split; [exact Lines|].
      intros a s args' h' action z Instr Next. destruct (Run _ _ _ _ _ _ Instr Next) as [Go|[Back|(key & why & _ & Halt & _)]];
        [now left|right; now left|right; right; now exists key,why].
Qed.
Definition visit := @visit_with None.
End Visit.
End PrivateRoots.

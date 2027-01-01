(** The same call instruction can have several explanations. The selector
    rules out impossible pushes by the address it reads and the import
    row at that address. A registered helper instead answers in place. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64AuditDecode Gimso SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews.
From Backend Require Joint DirectManifest NextChoice BufferedOrigin DirectGrants ImagePolicy LibraryChoice
  LibraryOffer LibraryMixed SelectOutsideForm DeliveryDesign ImageRedirect SelectFree SelectIndirectLink
  GenericMiss Push ImageExtended DeliveryProof DeliveryGrant Redirect LibraryFree ImageSeparation Refusal.
From Backend Require JointFamilies.
Import ListNotations.
Local Open Scope string_scope.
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
Variable library : id -> LibraryOffer.manifest.
Variable below : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.

(** A registration can redirect a weak symbol only when no compiled
    provider owns it. The packet table and the linked IR must agree. *)
Theorem redirect : JointFamilies.Redirect (extra:=extra) raw locate units relocate V providers library below.
Proof.
  intros i D c how x n sig d args Route Grant Req Link.
  unfold Joint.grant_roots in Grant. cbn zeta in Grant. rewrite Route in Grant.
  assert (Extra : Redirect.additional raw locate relocate V providers library i n sig d args = true).
  { unfold Joint.choose_route in Route. cbn zeta in Route.
    destruct (_ && _); [discriminate|]. destruct (Joint.outside _ _).
    2: { rewrite PacketChoice.numeric in Req.
         destruct (PacketChoice.packet_request x) as [[[[key [|]] dst] xs]|]; discriminate. }
    rewrite Req in Route. destruct (PacketChoice.route _ _ _ _ _ _ _ _ _).
    - destruct (DirectManifest.owner providers n);
        match type of Route with (if ?test then _ else _) = _ => destruct test; discriminate end.
    - unfold Redirect.extra in Route. rewrite Req in Route.
      destruct (Redirect.additional _ _ _ _ _ _ _ _ _ _ _); [reflexivity|discriminate]. }
  destruct (DeliveryGrant.checked_redirect raw locate units relocate V providers library i n sig d args Link Extra)
    as (r & Named & Miss & _ & _ & _ & _ & _ & Tag & _ & _ & _ & _ & _ & _ & _ & Bound & _).
  assert (Absent : L (env (files i)) n = None).
  { unfold L, NextChoice.links, owner. rewrite Miss. now destruct (find_fn _ _). }
  assert (Empty : table (files i) n = None).
  { change (NextChoice.imports raw owner V i n = None). unfold NextChoice.imports,NextChoice.links,owner.
    rewrite Miss. now destruct (find_fn _ _). }
  exists r. split; [exact Named|]. split; [exact Tag|]. split; [exact Empty|]. split; [exact Absent|].
  split; [exact Bound|]. intros p u site b xs m F thread childD Name k child Entry Reg At Size Zero.
  specialize (Grant n sig d args Req Extra). subst n sig.
  exists (LibraryMixed.key (site_name site) r).
  refine (DeliveryProof.direct_delivery (extra:=extra) files locate units relocate i (active_world V i D) L c how p u site b xs m F thread childD
    (LibraryChoice.named library i (site_name site)) r _ Grant).
  split; [unfold LibraryChoice.named; now rewrite term_eqb_refl|].
  exact (conj Empty (conj Absent (conj Bound (conj At (conj Size (conj Zero (conj Entry Reg))))))).
Qed.

(** The free check keeps the stub local and both runtime addresses
    outside the image. Its grant supplies the heap effect. *)
Theorem free : JointFamilies.Free (extra:=extra) raw locate units relocate V providers library below.
Proof.
  intros i D c how x Route Grant. unfold Joint.grant_roots in Grant. cbn zeta in Grant. rewrite Route in Grant.
  split; [|exact Grant]. unfold Joint.choose_route in Route. cbn zeta in Route.
  destruct (_ && _) eqn:Test.
  - apply andb_true_iff in Test as [Enabled _]. unfold LibraryChoice.enabled in Enabled.
    destruct (library i free_name) as [r|]; [|discriminate]. destruct (DirectManifest.owner _ _); [discriminate|].
    exact (LibraryFree.routing files locate relocate i (shared_world V) units r Enabled).
  - repeat match type of Route with context [match ?e with _ => _ end] => destruct e end; discriminate.
Qed.

(** The helper borrows from the physical packet, which has no stack
    arguments. An ordinary entry borrows from its original frame. *)
Theorem helpers : JointFamilies.Helpers raw locate relocate V providers first.
Proof.
  intros i D c Guard Frame Member Loans.
  destruct (BufferedOrigin.buffered c) eqn:B.
  2: { unfold BufferedOrigin.lender. rewrite B. exact (DirectGrants.routed_sites files V first locate relocate i D c Guard Frame Member). }
  specialize (Loans eq_refl).
  intros p l n v m _ _ _ [(key & Here & Ordinary & Test) [_ Stay]] At Kind Mem Input Lock Valid.
  rewrite Here in At. injection At as Eq. subst l.
  destruct Kind as [[Local Form]|[a [Dec _]]].
  2: { unfold file_decode in Dec. destruct (local_call _ _); [discriminate|].
       change (extra_decode _) with (match reporter_reason key with
         | Some why => Some (Report why) | None => if String.eqb key "_setjmp" then Some Capture else None end) in Dec.
       destruct (reporter_reason key); [discriminate|]. destruct (String.eqb key "_setjmp"); [discriminate|].
       destruct (audit_decode _); discriminate. }
  change (ins0 "call" [plt key] = ins0 "call" [plt n]) in Form. injection Form as Eq. subst key.
  refine (Loans n v m _ Local _ Mem Input Lock Valid).
  - unfold DirectGrants.names. apply in_flat_map. exists (ins0 "call" [plt n]).
    split; [eapply nth_error_In; exact Here|].
    change (In n (if DirectGrants.wants (active_world V i D) n then [n] else [])).
    assert (Want : DirectGrants.wants (active_world V i D) n = true).
    { unfold DirectGrants.wants. destruct (DirectGrants.report n); [contradiction|now apply orb_true_iff]. }
    rewrite Want. now left.
  - specialize (Stay _ Here). unfold ImagePolicy.leaves in Stay.
    destruct (foreign _ _ _ _ _ _) eqn:E in Stay; [discriminate|exact E].
Qed.

(** A call through the generic slot cannot use the fast slot. A named
    import excludes rejection by its row, and a converted packet excludes
    rejection by the argument count that the processor saw. *)
Theorem exclude Linked Services : JointFamilies.Exclude (extra:=extra) raw locate units relocate V providers start first Linked Services pointer.
Proof.
  intros i D c how p u j q v rest l Built At Form.
  fold owner files in At, Form |- *.
  assert (No : nth_error (code (files i)) p <> Some fast_line).
  { rewrite At. destruct Form as [(s & ->)|[(s & ->)|[-> _]]]; discriminate. }
  split.
  - intros site b xs m F thread d child [(_ & Line & _) _]. contradiction.
  - split.
    + intros d child reply Event. exfalso. apply No.
      exact (proj1 (ImageSeparation.fast_lines (extra:=extra) files locate relocate V L i p u j q D c how d child reply Event)).
    + intros reply Bad. exfalso. pose proof Bad as (d & rawCall & site & cfg & F & [Line [Away _]] & _).
      rewrite At in Line. destruct Form as [(s & ->)|[(s & ->)|[_ [Named|Converted]]]]; try discriminate.
      * destruct Named as (n & b & Row & Pin & Fast & Symbol & Label). exact (Away n b Row Pin Fast Symbol Label).
      * destruct Converted as (E & a & from & childD & child & bound & receive & Miss).
        exact (Refusal.separate files locate relocate V L i p u j q E a from childD child bound receive D c how reply Built Miss Bad).
Qed.
End Image.
End PrivateRoots.

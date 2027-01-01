(** A library [[thunk]] saves the caller's registers and checks the
    function object's signature. The fast path calls the address in
    that object and returns through the thunk's epilogue. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64File Amd64Step
  Amd64ProcedureLoop Amd64AuditDecode Amd64AuditTransfer Amd64AuditCompiler Gimso SelectTerms SelectRuntime
  SelectImport SelectIndirectLink SelectCrossEdge FunctionImage OpenIR.
From Backend Require ColdReply SelectSignatures DeliveryDesign LibraryOffer LibraryChoice ColdLinked LinkedIR Joint NextChoice DirectManifest BufferedOrigin ImageViews.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Variable library : id -> LibraryOffer.manifest.
Variable marks : id -> bool.
Let linked := LinkedIR.E_link_roots extra L.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Hypothesis Listing : A = File md (output_lines os) (rt A) a ge (table A).
Variable E : OpenIR.effect.
Hypothesis Leaf : LinkedIR.includes (ColdLinked.framed extra L) E.
Let reply := ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c how Joint.thunk.

(** A step to the next instruction identifies the successful helper
    call. We choose the delivery and its history together, before
    restoring registers or charging the call to the ledger. *)
Lemma delivered x site b xs m k v F thread childD y h fast dst :
  let inner := SelectImport.invoke b xs m v k in
  E = linked \/ reply x ->
  SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c how x Joint.thunk site ->
  DeliveryDesign.entry w a ge (LibraryChoice.named library i (site_name site)) md c how site b xs m k v F ->
  registered_at w thread inner F childD -> L ge (site_name site) = None ->
  accessible S64 (get_reg S64 RSI v) v = true -> word_at v (get_reg S64 RSI v) = dst ->
  external_at (addr A) dst = Some (symbol_name b) -> entry_for (addr A) dst (symbol_name b) ->
  file_step (addr A) h fast fast_line v = Some (Amd64File.Go (S fast),y) ->
  DeliveryDesign.receive (extra:=extra) w ge site xs m F childD inner k y ->
  exists o t, LibraryOffer.delivery F (rebind w childD) inner k y o t /\ E_roots extra ge site xs m o t /\ E ge site xs m o t.
Proof.
  intros inner Support Grant Call Reg Lookup Access Word Ext Key Go Old.
  destruct Support as [Eq|Fresh].
  - destruct Old as (o & t & Delivery & Safe). exists o,t. split; [exact Delivery|]. split; [exact Safe|].
    rewrite Eq. exists O. exact (conj Lookup Safe).
  - assert (Returned : call_helper (rt A) (symbol_name b) v = Some y).
    { destruct Key as (No & key & Hit & Report & Ne & _). rewrite Ext in Hit. injection Hit as <-.
      assert (BaseAddr : effective_address (mkAddress RSI 0) v = get_reg S64 RSI v).
      { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r. apply wrap_small,get_reg_range. }
      unfold word_at in Word. rewrite (indirect_external (addr A) h fast fast_line (mkAddress RSI 0) v
        (symbol_name b) eq_refl ltac:(now rewrite BaseAddr) ltac:(now rewrite BaseAddr,Word)
        ltac:(now rewrite BaseAddr,Word)),Report in Go.
      apply String.eqb_neq in Ne. rewrite Ne in Go. unfold helper_result in Go.
      destruct (call_helper _ _ _) as [z|]; [congruence|].
      unfold without_return,runtime_stop in Go. destruct (helper_stop _ _ _); [discriminate|].
      destruct (helper_resume _ _ _); discriminate. }
    specialize (Fresh site b xs m k v F thread childD y Grant). unfold ColdReply.receive in Fresh. cbn zeta in Fresh.
    fold provider files A w md ge in Fresh. rewrite Listing in Fresh.
    destruct (Fresh Call Reg Returned) as (o & t & Delivery & Safe).
    exists o,t. split; [exact Delivery|]. split; [exact (proj1 Safe)|]. apply Leaf. exists O.
    cbn [ColdLinked.depth]. rewrite Lookup. exact Safe.
Qed.
End Image.
End PrivateRoots.

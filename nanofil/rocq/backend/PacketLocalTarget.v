(** The caller needs the addresses of the entries it can reach through
    this function pointer. We recover those addresses from the checked
    row and show that each jump stays in the caller's file. *)

From Backend Require ColdRequest PointerMode.
From Stdlib Require Import String List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Layout Regs Amd64Word Amd64Machine Amd64Step Amd64Procedure
  Amd64ProcedureLoop Amd64File Amd64AuditCompiler SelectDriver SelectRuntime SelectAdapterCall
  SelectImport SelectRouting SelectCrossEdge FunctionImage ImageViews SelectFastCall SelectFamilies.
From Backend Require BufferedOrigin SelectRun ImagePolicy DirectManifest NextChoice JointFamilies
  SendCut PointerLocal ObjectWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Run.
Context {extra : list Values.ptr}.
Context {loader : option ColdRequest.snapshot}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Context (how:BufferedOrigin.binding).
Variable evidence : @SendCut.evidence count.
Let pol := policy_of (PointerMode.mode (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence Linked Services i D how).
Let A := files i.
Let ge := env A.
Let md := program A.

Lemma target os (a:addresses (rt A) (output_lines os)) (route:routing a) sig args n base g :
  A = File md (output_lines os) (rt A) a ge (table A) -> policy_of route = pol ->
  PointerLocal.entries raw V providers i n base g sig D -> PointerLocal.private raw V providers i n g args ->
  (forall v dst, line_at a (word_at v (effective_address (mkAddress RSI 8) v)) = Some dst -> stays route SelectAdapterCall.generic_line v) /\
  (forall v dst, line_at a (word_at v (get_reg S64 RSI v)) = Some dst -> stays route SelectFastCall.indirect_line v) /\
  (forall tag sz ps res, Abi.public_object g = Some (FastAndGeneric tag sz ps res) -> tag <> sig ->
    exists entry q, fast_object w n = Some (tag,entry) /\
      label_pc (output_lines os) (".L" ++ name_text n ++ "..generic")%string = Some q /\
      ObjectWords.header w base (Some entry) (address_of a q) tag) /\
  (forall sz ps res, Abi.public_object g = Some (GenericOnly sz ps res) ->
    fast_object w n = None /\ exists q, label_pc (output_lines os) (impl_symbol 0 (name_text n)) = Some q /\
      generic_header w base (address_of a q)) /\
  (variadic_func g = true -> (List.length (fn_params g) <= List.length args <= 32)%nat ->
    exists slot, linked_word (rt A) (impl_symbol 0 (name_text n) ++ ".body")%string 0 = Some slot /\ ObjectWords.body w md a n g slot).
Proof.
  intros Listing Policy Words Private.
  assert (Leaves : SelectRun.leaves (policy_of route) = ImagePolicy.leaves files locate relocate i) by now rewrite Policy.
  split; [|split].
  1,2: intros v dst At; unfold stays; rewrite Leaves; unfold ImagePolicy.leaves,foreign,destination; fold A; rewrite Listing; cbn [code].
        -- assert (D0 : file_decode (output_lines os) SelectAdapterCall.generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
           rewrite D0. assert (Found : line_at (addr A) (SelectRuntime.word_at v (effective_address (mkAddress RSI 8) v)) = Some dst) by (rewrite Listing; exact At).
           unfold FunctionImage.lookup. fold A. rewrite Found.
           destruct (accessible S64 _ _); [destruct (Fin.eq_dec i i); [reflexivity|contradiction]|reflexivity].
        -- assert (D0 : file_decode (output_lines os) SelectFastCall.indirect_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
           rewrite D0. unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range.
           assert (Found : line_at (addr A) (SelectRuntime.word_at v (get_reg S64 RSI v)) = Some dst) by (rewrite Listing; exact At).
           unfold FunctionImage.lookup. fold A. rewrite Found.
           destruct (accessible S64 _ _); [destruct (Fin.eq_dec i i); [reflexivity|contradiction]|reflexivity].
  -- split.
  - intros tag sz ps res Obj Miss. destruct Words as [(t & sz0 & ps0 & res0 & r & O & _ & Fast & More)|(sz1 & ps1 & res1 & _ & O & _)]; [|congruence].
    rewrite Obj in O. injection O as <- _ _ _. destruct (More Miss) as (q & Q & Header).
    exists (address_of (addr A) r),q. split; [exact Fast|]. fold files A in Q,Header. replace (address_of (addr A) r) with (address_of a r) by (symmetry; exact (f_equal (fun f => address_of (addr f) r) Listing)). rewrite Listing in Q,Header. now split.
  - split.
    + intros sz ps res Obj. destruct Words as [(t & sz0 & ps0 & res0 & _ & O & _)|(_ & _ & _ & q & _ & _ & Fast & Q & Header)]; [congruence|].
      split; [exact Fast|]. exists q. fold files A in Q,Header. rewrite Listing in Q,Header. now split.
    + intros Var Enough. destruct (Private Var Enough) as (slot & Link & Body).
      exists slot. split; [exact Link|]. fold files A in Body. rewrite Listing in Body. exact Body.
Qed.
End Run.

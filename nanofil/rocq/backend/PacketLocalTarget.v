(** The caller needs the addresses of the entries it can reach through
    this function pointer. We recover those addresses from the checked
    row and show that each jump stays in the caller's file. *)

From Stdlib Require Import String List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Layout Regs Amd64Word Amd64Machine Amd64Step Amd64Procedure
  Amd64ProcedureLoop Amd64File Amd64AuditCompiler SelectDriver SelectRuntime SelectAdapterCall
  SelectImport SelectRouting SelectCrossEdge FunctionImage ImageViews SelectFastCall SelectFamilies.
From Backend Require BufferedOrigin SelectRun ImagePolicy DirectManifest NextChoice JointFamilies
  JointInvariant LibraryOffer Amd64Compiled SelectDynamicForm PointerClass Sites PointerLocal ImageWords
  ImageEnvironment ObjectWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Run.
Context {extra : list Values.ptr}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Hypothesis Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Context (how:BufferedOrigin.binding).
Let pol := policy_of (JointInvariant.mode (extra:=extra) ptr raw locate units relocate V providers root first Linked Services i D how).
Let A := files i.
Let ge := env A.
Let md := program A.

Lemma target os (a:addresses (rt A) (output_lines os)) (route:routing a) x ord eb pos op idx d p sig args size cells need results n base g :
  A = File md (output_lines os) (rt A) a ge (table A) -> policy_of route = pol ->
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os -> In x (items md) -> ptr i os x = true ->
  SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) ->
  function_lower w n = Some base -> DirectManifest.owner providers n = Some i -> find_fn ge n = Some (Semantics.Defined g) ->
  fam_dynamic_for true md x = true /\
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
  intros Listing Policy Build Item On Act Dec Pin Owner FoundFn.
  destruct Gates as (Good & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Need) & _).
  destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x On)))) as (T & _ & _ & Low & Load & Full).
  pose proof (proj1 (Full i os x On)) as Ok.
  assert (Check : ImageWords.checked raw locate V providers marks T ptr i os x) by (repeat split; assumption).
  pose proof (PointerClass.complete V T i Low n base Pin) as InNames.
  unfold Sites.full,Sites.check,Sites.site_ok in Ok. do 2 apply andb_true_iff in Ok as [Ok _].
  apply andb_true_iff in Ok as [Fam Ok]. rewrite Act,Dec in Ok.
  destruct (Abi.call_signature _ _) as [actual|] eqn:Sig; [|discriminate].
  apply andb_true_iff in Ok as [_ Rows]. apply forallb_forall with (x:=n) in Rows; [|exact InNames].
  assert (Lower : ImageEnvironment.lower T n = Some base) by (rewrite <- Low; exact Pin).
  destruct (PointerLocal.resolve raw locate V providers marks T ptr i os x _ args sig n base g D (Good i) Check Load Rows Lower Owner FoundFn) as (_ & _ & Words).
  split; [repeat apply andb_true_iff in Fam as [Fam _]; exact Fam|].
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
    + intros Var Enough. destruct (proj2 Load i os x Check ord eb pos op idx d p sig args size cells need results n base g Act Dec Lower Owner FoundFn Var Enough) as (slot & Link & Body).
      exists slot. split; [exact Link|]. fold files A in Body. rewrite Listing in Body. exact Body.
Qed.
End Run.

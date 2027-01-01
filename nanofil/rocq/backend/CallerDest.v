(** The generic entry address must identify the adapter that the caller checked. The image registry
    connects the address in the object to the function in the other file. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Values Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Word Amd64Machine Amd64Step Amd64File Amd64ProcedureLoop
  SelectRuntime SelectDriver SelectImport SelectIndirectLink SelectCrossEdge FunctionImage ImageViews.
From Backend Require Amd64Compiled DirectManifest NextChoice Sites Indirect ImageWords PointerClass
  SelectDynamicForm SelectImportLane Receipt GenericMiss BufferEntry RemoteMiss RemoteSite
  RemoteFixedSite RemoteFixedRow RemoteVariadic CallerTag ImageRows ImageEnvironment.
Local Open Scope Z_scope.
Section Image.
Context {extra:list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (marks:id -> bool) (abort:Indirect.decoder)
  (ptr:id -> list (list (list line)) -> plan_item -> bool).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Lemma unique T n b : (forall k, function_lower (shared_world V) k = ImageEnvironment.lower T k) ->
  forallb (Sites.distinct T) (ImageEnvironment.functions T) = true ->
  function_lower (shared_world V) n = Some b -> forall k, function_lower (shared_world V) k = Some b -> k = n.
Proof.
  intros Low Rows Pin k Other. rewrite Low in Pin,Other. unfold ImageEnvironment.lower in Pin,Other.
  destruct (ImageEnvironment.named _ n) as [r|] eqn:R; [|discriminate].
  destruct (ImageEnvironment.named _ k) as [s|] eqn:S; [|discriminate].
  destruct (ImageRows.named_spec _ _ _ R) as (_ & Member & Key).
  destruct (ImageRows.named_spec _ _ _ S) as (_ & Member' & Key').
  apply forallb_forall with (x:=r) in Rows; [|exact Member].
  unfold Sites.distinct in Rows. apply forallb_forall with (x:=s) in Rows; [|exact Member'].
  injection Pin as Pin. injection Other as Other. rewrite Pin,Other,Z.eqb_refl in Rows.
  cbn [negb orb] in Rows. apply term_eqb_eq in Rows. congruence.
Qed.

(** A fixed mismatch reads the adapter word even if the other
    functions at this site have no fast entry. The provider scan
    compares that word with the actual label in the owning file. *)
Lemma adapter read both i os x ord eb pos op idx out p tag size cells need results s j f base key q :
  RemoteFixedSite.scan raw locate V providers read both ptr i = true -> RemoteVariadic.stable V read i ->
  Amd64Compiled.force_pieces (module_code_allocated (program (files i))) = Some os -> In x (items (program (files i))) ->
  ptr i os x = true -> SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,out,p,tag,site_args s,size,cells,need,results) ->
  function_lower (at_file V i) (site_name s) = Some base -> owner (site_name s) = Some j ->
  find_fn (env (files i)) (site_name s) = None -> find_fn (env (files j)) (site_name s) = Some (Semantics.Defined f) ->
  Syntax.fn_name f = site_name s -> Syntax.variadic_func f = false -> BufferEntry.label f = Some key ->
  label_pc (code (files j)) key = Some q -> forall v m, represents_memory (at_file V i) v m ->
  accessible S64 (base+8) v = true /\ word_at v (base+8) = address_of (addr (files j)) q.
Proof.
  intros Scan Stable Built Item On Act Dec Pin Own Absent Find Name Fixed Label Pc.
  unfold RemoteFixedSite.scan in Scan. cbv zeta in Scan. fold owner files in Scan. rewrite Built in Scan.
  apply forallb_forall with (x:=x) in Scan; [|exact Item]. rewrite On in Scan. cbn [negb orb] in Scan.
  unfold RemoteFixedSite.site in Scan. rewrite Act,Dec in Scan. set (n := site_name s) in *.
  assert (Member : In (n,j) providers).
  { unfold owner,DirectManifest.owner in Own. destruct (find _ _) as [[a k]|] eqn:H; [|discriminate].
    apply find_some in H as [InRow Same]. cbn in Same,Own. apply term_eqb_eq in Same. injection Own as <-. now subst. }
  apply forallb_forall with (x:=(n,j)) in Scan; [|exact Member].
  unfold RemoteFixedSite.provider in Scan. fold owner files in Scan. rewrite Pin,Absent,Find,Fixed in Scan.
  apply andb_true_iff in Scan as [Row _]. unfold RemoteFixedRow.row in Row. fold owner files in Row.
  rewrite Fixed,Name,Pin,Label,Pc in Row. cbn [orb] in Row. apply andb_true_iff in Row as [_ Read].
  exact (RemoteVariadic.load V read i Stable _ _ Read).
Qed.

Lemma resolve i D os x off ord eb pos op idx out p tag size cells need results s v m j :
  let w := active_world V i D in let A := files i in let n := site_name s in let base := get_reg S64 RSI v in
  let pc := (start os x + off)%nat in
  (Indirect.requires_roots raw locate V providers extra marks abort ptr \/
    exists read, RemoteMiss.site raw V providers locate marks read i os x /\
      (exists both, RemoteFixedSite.scan raw locate V providers read both ptr i = true) /\ RemoteVariadic.stable V read i /\ built (files j)) ->
  Amd64Compiled.force_pieces (module_code_allocated (program A)) = Some os -> In x (items (program A)) ->
  ptr i os x = true -> nth_error (emitted x) off = Some generic_line ->
  SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,out,p,tag,site_args s,size,cells,need,results) ->
  site_result s = SelectImportLane.binding_of (context x) out ->
  honest w (rt A) -> represents_memory w v m -> function_lower w n = Some base ->
  i <> j -> owner n = Some j -> find_fn (env A) n = None ->
  (forall t addr, fast_object w n = Some (t,addr) -> t <> tag) -> word_at v (base+16) <> tag /\
  is_free_name n = false /\ Abi.call_signature (site_result s) (site_args s) = Some tag /\
  base+24 <= size_modulus S64 /\ accessible S64 (base+16) v = true /\ accessible S64 (base+8) v = true /\
  exists f key q, Receipt.resolved files locate L i j pc s (Binding key f (env (files j))) q /\
    GenericMiss.no_named_generic_row files V i v j q /\ foreign files locate relocate i generic_line v = Some (j,q) /\
    word_at v (base+8) = address_of (addr (files j)) q.
Proof.
  intros w A n base pc Need Built Member On Line Act Dec Res Honest Rep Pin Diff Owner Absent Miss.
  assert (Common : exists T row outside,
    (forall k, function_lower (shared_world V) k = ImageEnvironment.lower T k) /\
    RemoteSite.check_by raw V providers locate marks T i row outside os x = true /\
    (row = Sites.row raw V providers locate marks i \/ exists read, row = CallerTag.mixed raw locate V providers marks read i /\
      RemoteVariadic.stable V read i /\ built (files j)) /\
    forall f key q, find_fn (env (files j)) n = Some (Semantics.Defined f) -> Syntax.fn_name f = n ->
      Syntax.variadic_func f = false -> BufferEntry.label f = Some key -> label_pc (code (files j)) key = Some q ->
      accessible S64 (base+8) v = true /\ word_at v (base+8) = address_of (addr (files j)) q).
  { destruct Need as [Need|(read & (T & outside & Low & Check) & [both Scan] & Stable & Good)].
    - destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x On)))) as (T & _ & _ & Low & Load & Full).
      pose proof (proj1 (Full i os x On)) as Check.
      pose proof (ImageWords.adapter raw locate V providers marks T ptr i os x (conj Built (conj Member (conj On Check))) Load) as Words.
      rewrite RemoteSite.original in Check. unfold RemoteSite.check in Check.
      do 3 eexists. split; [exact Low|]. split; [exact Check|]. split; [now left|].
      intros f key q Find _ _ Label Pc. change (function_lower (shared_world V) n = Some base) in Pin. rewrite Low in Pin.
      exact (Words i j n base f key q Pin Owner Find Label Pc v m Rep).
    - do 3 eexists. split; [exact Low|]. split; [exact Check|]. split; [right; exists read; auto|].
      intros f key q Find Name Fixed Label Pc. exact (adapter read both i os x ord eb pos op idx out p tag size cells need results s j f base key q
        Scan Stable Built Member On Act Dec Pin Owner Absent Find Name Fixed Label Pc v m Rep). }
  destruct Common as (T & row & outside & Low & Check & Kind & Words).
  pose proof (PointerClass.complete V T i Low n base Pin) as InNames.
  pose proof (RemoteSite.saved_by raw V providers locate marks T i row outside os x off _ Check Line (or_intror eq_refl)) as Saved.
  pose proof (unique T n base Low (RemoteSite.distinct_by raw V providers locate marks T i row outside os x Check) Pin) as Only.
  destruct (RemoteSite.decoded_by raw V providers locate marks T i row outside os x ord eb pos op idx out p tag _ size cells need results _
    Check Act Dec Res) as (Sig & _ & _ & _ & Rows).
  apply forallb_forall with (x:=n) in Rows; [|exact InNames].
  destruct (Sites.row raw V providers locate marks i (site_result s) (site_args s) tag n) eqn:Old.
  2: destruct Kind as [->|(read & -> & Stable & Good)]; [congruence|].
  2: { unfold CallerTag.mixed in Rows. fold owner files in Rows. rewrite Owner in Rows.
    destruct (fast_object (at_file V i) n) as [[t addr0]|] eqn:Obj; [congruence|]. destruct (Fin.eq_dec i j); [contradiction|].
    destruct (find_fn (env (files j)) n) as [[f|]|] eqn:Find; try discriminate.
      rewrite !andb_true_iff in Rows. destruct Rows as [[[[Name Free] Path] _] Test].
      apply term_eqb_eq in Name. apply negb_true_iff in Free.
      destruct (RemoteVariadic.inspected raw owner V locate read i j n f _ D Stable Test)
        as (_ & _ & _ & _ & _ & _ & b & r & _ & (need0 & ws & res & Public) & _).
      pose proof (RemoteMiss.direct raw V providers locate marks read j f n _ _ _ Good Find Name Path ltac:(intros; congruence)) as Direct.
      destruct (RemoteVariadic.resolve raw owner V locate read i j s f tag pc v m relocate D Stable Diff Owner Absent Find Name Direct Path
        ltac:(destruct s; exact Test) Pin Only Rep Saved) as (_ & _ & _ & _ & _ & Range & Access & Bad & Read8 & q & Done).
      refine (conj Bad (conj Free (conj Sig (conj Range (conj Access (conj Read8 _)))))). do 3 eexists. exact Done. }
  clear Rows. rename Old into Rows.
  unfold Sites.row in Rows. fold owner files in Rows. rewrite Owner in Rows.
  destruct (find_fn (env (files j)) n) as [[f|]|] eqn:Find; try discriminate.
  destruct (Fin.eq_dec i j); [contradiction|]. rewrite !andb_true_iff in Rows.
  destruct Rows as [[[Name Free] _] [_ Dest]]. apply term_eqb_eq in Name. apply negb_true_iff in Free.
  unfold Sites.destination in Dest. fold files in Dest.
  destruct (fast_object _ _) as [[t addr0]|] eqn:Obj; [|discriminate].
  destruct (linked_fast _ _ Honest n t addr0 Obj) as (b & gen & Lower & _ & Range & Read).
  rewrite Pin in Lower. injection Lower as <-. destruct (Read v m Rep) as (_ & _ & Access & Tag & _).
  specialize (Miss t addr0 eq_refl). split; [now rewrite Tag|]. rewrite (proj2 (Z.eqb_neq tag t) (not_eq_sym Miss)),andb_false_r in Dest.
  destruct (BufferEntry.label f) as [key|] eqn:Label; [|rewrite andb_false_r in Dest; discriminate].
  match type of Dest with context [label_pc ?ls key] => destruct (label_pc ls key) as [q|] eqn:Pc end; [|rewrite andb_false_r in Dest; discriminate].
  rewrite !andb_true_iff in Dest. destruct Dest as [[[[Fixed Test] Fit] Impl] Remote].
  unfold Sites.remote in Remote. fold files A in Remote. apply andb_true_iff in Remote as [Here Away]. apply NextChoice.located in Here.
  change (match line_at (addr A) (address_of (addr (files j)) q) with None => true | _ => false end = true) in Away.
  destruct (line_at (addr A) (address_of (addr (files j)) q)) eqn:NoneHere; [discriminate|].
  change (locate (address_of (addr (files j)) q) = Some (j,q)) in Here.
  destruct (Words f key q eq_refl Name (proj1 (negb_true_iff _) Fixed) Label Pc) as [Read8 Word].
  refine (conj Free (conj Sig (conj Range (conj Access (conj Read8 _))))).
  exists f,key,q. split.
  - split; [exact Saved|]. split; [unfold L,NextChoice.links; fold A n; now rewrite Absent,Owner,Find|].
    exact (conj eq_refl (conj Find (conj Name (conj Test (conj Label Pc))))).
  - split; [intros k z _ Pin' NoneFound; specialize (Only k Pin'); subst k; change (fast_object w n = None) in NoneFound; congruence|].
    split; [|exact Word]. unfold foreign,destination,lookup.
    assert (Decode : file_decode (code (files i)) generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
    rewrite Decode. change (effective_address (mkAddress RSI 8) v) with (wrap S64 (base+8)).
    pose proof (get_reg_range S64 RSI v) as R. fold base in R. rewrite wrap_small,Read8,Word by lia.
    change (word_at v (base+8) = address_of (addr (files j)) q) in Word.
    unfold A,files,owner in NoneHere,Here |- *. rewrite NoneHere,Here.
    destruct (Fin.eq_dec i j); congruence.
Qed.
End Image.

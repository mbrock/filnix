(** The generic entry address must identify the adapter that the caller checked. The image registry
    connects the address in the object to the function in the other file. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Values Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Word Amd64Machine Amd64Step Amd64File Amd64ProcedureLoop
  SelectRuntime SelectDriver SelectImport SelectIndirectLink SelectCrossEdge FunctionImage ImageViews.
From Backend Require Amd64Compiled DirectManifest NextChoice Sites Indirect ImageWords PointerClass
  SelectDynamicForm SelectImportLane Receipt GenericMiss BufferEntry.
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
Lemma resolve i D os x off ord eb pos op idx out p tag size cells need results s v m j :
  let w := active_world V i D in let A := files i in let n := site_name s in let base := get_reg S64 RSI v in
  let pc := (start os x + off)%nat in
  Indirect.requires_roots raw locate V providers extra marks abort ptr ->
  Amd64Compiled.force_pieces (module_code_allocated (program A)) = Some os -> In x (items (program A)) ->
  ptr i os x = true -> nth_error (emitted x) off = Some generic_line ->
  SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,out,p,tag,site_args s,size,cells,need,results) ->
  site_result s = SelectImportLane.binding_of (context x) out ->
  honest w (rt A) -> represents_memory w v m -> function_lower w n = Some base ->
  i <> j -> owner n = Some j -> find_fn (env A) n = None -> word_at v (base+16) <> tag ->
  is_free_name n = false /\ Abi.call_signature (site_result s) (site_args s) = Some tag /\
  base+24 <= size_modulus S64 /\ accessible S64 (base+16) v = true /\ accessible S64 (base+8) v = true /\
  exists f key q, Receipt.resolved files locate L i j pc s (Binding key f (env (files j))) q /\
    GenericMiss.no_named_generic_row files V i v j q /\ foreign files locate relocate i generic_line v = Some (j,q) /\
    word_at v (base+8) = address_of (addr (files j)) q.
Proof.
  intros w A n base pc Need Built Member On Line Act Dec Res Honest Rep Pin Diff Owner Absent Miss.
  destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x On)))) as (T & _ & _ & Low & Load & Full).
  pose proof (proj1 (Full i os x On)) as Check.
  pose proof (ImageWords.adapter raw locate V providers marks T ptr i os x (conj Built (conj Member (conj On Check))) Load) as Words.
  pose proof (PointerClass.complete V T i Low n base Pin) as InNames.
  pose proof Check as Ok. unfold Sites.full,Sites.check in Ok. do 2 apply andb_true_iff in Ok as [Ok _].
  pose proof (Sites.saved raw V providers locate marks T _ i os x off _ Ok Line (or_intror eq_refl)) as Saved.
  unfold Sites.site_ok in Ok. apply andb_true_iff in Ok as [_ Ok]. rewrite Act,Dec,<- Res in Ok.
  destruct (Abi.call_signature _ _) as [sig|] eqn:Sig; [|discriminate].
  apply andb_true_iff in Ok as [Left Rows]. do 3 apply andb_true_iff in Left as [Left _].
  apply Z.eqb_eq in Left. subst sig. apply forallb_forall with (x:=n) in Rows; [|exact InNames].
  unfold Sites.row in Rows. fold owner files in Rows. rewrite Owner in Rows.
  destruct (find_fn (env (files j)) n) as [[f|]|] eqn:Find; try discriminate.
  destruct (Fin.eq_dec i j); [contradiction|]. rewrite !andb_true_iff in Rows.
  destruct Rows as [[[Name Free] _] [_ Dest]]. apply term_eqb_eq in Name. apply negb_true_iff in Free.
  unfold Sites.destination in Dest. fold files in Dest.
  destruct (fast_object _ _) as [[t addr0]|] eqn:Obj; [|discriminate].
  destruct (linked_fast _ _ Honest n t addr0 Obj) as (b & gen & Lower & _ & Range & Read).
  rewrite Pin in Lower. injection Lower as <-. destruct (Read v m Rep) as (_ & _ & Access & Tag & _).
  rewrite Tag in Miss. rewrite (proj2 (Z.eqb_neq tag t) (not_eq_sym Miss)),andb_false_r in Dest.
  destruct (BufferEntry.label f) as [key|] eqn:Label; [|rewrite andb_false_r in Dest; discriminate].
  match type of Dest with context [label_pc ?ls key] => destruct (label_pc ls key) as [q|] eqn:Pc end; [|rewrite andb_false_r in Dest; discriminate].
  rewrite !andb_true_iff in Dest. destruct Dest as [[[[Fixed Test] Fit] Impl] Remote].
  unfold Sites.remote in Remote. fold files A in Remote. apply andb_true_iff in Remote as [Here Away]. apply NextChoice.located in Here.
  change (match line_at (addr A) (address_of (addr (files j)) q) with None => true | _ => false end = true) in Away.
  destruct (line_at (addr A) (address_of (addr (files j)) q)) eqn:NoneHere; [discriminate|].
  change (locate (address_of (addr (files j)) q) = Some (j,q)) in Here.
  change (function_lower (shared_world V) n = Some base) in Pin. pose proof Pin as Lower. rewrite Low in Lower.
  destruct (Words i j n base f key q Lower Owner Find Label Pc v m Rep) as [Read8 Word].
  refine (conj Free (conj eq_refl (conj Range (conj Access (conj Read8 _))))).
  exists f,key,q. split.
  - split; [exact Saved|]. split; [unfold L,NextChoice.links; fold A n; now rewrite Absent,Owner,Find|].
    exact (conj eq_refl (conj Find (conj Name (conj Test (conj Label Pc))))).
  - split; [exact (PointerClass.excludes raw V providers locate marks T i os x n t addr0 v j q Low Check Pin Obj)|].
    split; [|exact Word]. unfold foreign,destination,lookup.
    assert (Decode : file_decode (code (files i)) generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
    rewrite Decode. change (effective_address (mkAddress RSI 8) v) with (wrap S64 (base+8)).
    pose proof (get_reg_range S64 RSI v) as R. fold base in R. rewrite wrap_small,Read8,Word by lia.
    change (word_at v (base+8) = address_of (addr (files j)) q) in Word.
    unfold A,files,owner in NoneHere,Here |- *. rewrite NoneHere,Here.
    destruct (Fin.eq_dec i j); congruence.
Qed.
End Image.

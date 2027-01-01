(** A remote variadic function has no fast entry. The caller reads its
    adapter from the function object. The adapter reads a separate word
    to find the private body. We check both addresses against the
    provider's labels and require the loader to preserve the words. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Step
  Amd64Procedure Amd64ProcedureLoop Amd64File SelectTerms SelectRuntime SelectImport
  SelectIndirectLink SelectCrossEdge FunctionImage ImageViews.
From Backend Require NextChoice BufferEntry GenericMiss Receipt SelectDynamicForm Eligible.
Local Open Scope Z_scope.

Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable owner : name -> option id.
Variable V : @views count.
Variable locate : Z -> option (id * nat).
Variable read : Z -> option Z.
Let files := NextChoice.image raw owner V.
Variable i j : id.
Let A := files i.
Let B := files j.
Let md := program B.
Let w := at_file V i.

(** The loader supplies only the words that the check reads. *)
Definition stable := forall a x, read a = Some x -> forall v m,
  represents_memory w v m -> accessible S64 a v = true /\ word_at v a = x.
Definition matches a x := match read a with Some y => y =? x | None => false end.
Lemma load : stable -> forall a x, matches a x = true -> forall v m,
  represents_memory w v m -> accessible S64 a v = true /\ word_at v a = x.
Proof.
  intros H a x. unfold matches. destruct (read a) as [y|] eqn:E; [|discriminate].
  rewrite Z.eqb_eq. intros <-. exact (H a y E).
Qed.

(** The common row already checks the owner, function name and local
    path. A named import of the same adapter would make the explanation
    of the call ambiguous, so this branch declines it. *)
Definition check n f s := let key := impl_symbol 0 (name_text n) in
  match fast_object w n, Abi.public_object f, function_lower w n,
    label_pc (code B) key, linked_word (rt B) (key ++ ".body")%string 0,
    Abi.lower_function (Abi.module_symbols md) f with
  | None, Some (GenericOnly _ _ _), Some b, Some q, Some slot, Some pl =>
    let entry := address_of (addr B) q in
    match line_at (addr A) entry, label_pc (code B) (impl_symbol (pl_sig pl) (name_text n)) with
    | None, Some pc => Eligible.eligible md f && negb (setjmp_func f) && negb (NextChoice.named (program A) n) &&
        BufferEntry.check f s && NextChoice.at_pc locate entry j q &&
        (b+24 <=? size_modulus S64) && matches (b+16) 0 && matches (b+8) entry &&
        matches slot (address_of (addr B) pc)
    | _,_ => false end
  | _,_,_,_,_,_ => false end.

(** A miss already identifies the call site. Recovering its adapter
    and private body needs only the checked row and the loader's words. *)
Lemma inspected n f s D : stable -> check n f s = true ->
  Eligible.eligible md f = true /\ setjmp_func f = false /\ fast_object w n = None /\
  variadic_link (active_world V j D) md (addr B) n f /\
  NextChoice.named (program A) n = false /\ BufferEntry.check f s = true /\
  exists base q, let key := impl_symbol 0 (name_text n) in let entry := address_of (addr B) q in
    function_lower w n = Some base /\ (exists need ws res, Abi.public_object f = Some (GenericOnly need ws res)) /\
    label_pc (code B) key = Some q /\ line_at (addr A) entry = None /\ locate entry = Some (j,q) /\
    base+24 <= size_modulus S64 /\ matches (base+16) 0 = true /\ matches (base+8) entry = true.
Proof.
  intros Load Test. set (key := impl_symbol 0 (name_text n)).
  unfold check in Test. cbv zeta in Test. fold key in Test.
  destruct (fast_object w n) eqn:Fast; [discriminate|].
  destruct (Abi.public_object f) as [[|need ws res]|] eqn:Obj; try discriminate.
  destruct (function_lower w n) as [base|] eqn:Pin; [|discriminate].
  destruct (label_pc (code B) key) as [q|] eqn:Adapter; [|discriminate].
  destruct (linked_word _ _ _) as [slot|] eqn:Slot; [|discriminate].
  destruct (Abi.lower_function _ _) as [pl|] eqn:Plan; [|discriminate].
  set (entry := address_of (addr B) q) in *.
  destruct (line_at (addr A) entry) eqn:Away; [discriminate|].
  destruct (label_pc (code B) (impl_symbol (pl_sig pl) (name_text n))) as [pc|] eqn:Body; [|discriminate].
  rewrite !andb_true_iff in Test. destruct Test as [[[[[[[[Eligible Plain] Named] Packet] Here] Range] Zero] Target] Private].
  apply negb_true_iff in Plain. apply negb_true_iff in Named. apply NextChoice.located in Here. apply Z.leb_le in Range.
  split; [exact Eligible|]. split; [exact Plain|]. split; [reflexivity|]. split.
  - exists base,slot,entry. split; [exact Pin|]. split.
    + split; [exact Range|]. intros u t R. exact (conj (proj1 (load Load _ _ Zero u t R))
        (conj (proj2 (load Load _ _ Zero u t R)) (load Load _ _ Target u t R))).
    + split.
      { intros r E. fold key in E. rewrite Adapter in E. now injection E as <-. }
      split; [exact Slot|].
      intros u t R. destruct (load Load _ _ Private u t R) as [Ok Value]. split; [exact Ok|].
      intros pl' pc' E. rewrite Plan in E. injection E as <-. rewrite Body. injection 1 as <-. exact Value.
  - split; [exact Named|]. split; [exact Packet|]. exists base,q. cbv zeta.
    split; [reflexivity|]. split; [exists need,ws,res; reflexivity|].
    exact (conj Adapter (conj Away (conj Here (conj Range (conj Zero Target))))).
Qed.

(** The caller supplies the saved return address and the registry's
    uniqueness property. The result identifies the actual machine
    destination and gives the callee its variadic linkage contract. *)
Theorem resolve s f tag p v m relocate D :
  let n := site_name s in let base := get_reg S64 RSI v in
  let key := impl_symbol 0 (name_text n) in
  stable -> i <> j -> owner n = Some j -> find_fn (env A) n = None ->
  find_fn (env B) n = Some (Semantics.Defined f) -> fn_name f = n ->
  find_direct n md = Some (Semantics.Defined f) ->
  SelectDynamicForm.local_path md tag (site_args s) (Abi.result_ret (site_result s)) (IFunc f) = true ->
  check n f s = true -> function_lower w n = Some base ->
  (forall k, function_lower w k = Some base -> k = n) ->
  represents_memory w v m -> unique_line files locate i (S p) ->
  Eligible.eligible md f = true /\ setjmp_func f = false /\ fast_object w n = None /\
  SelectDynamicForm.path_facts md tag (site_args s) (Abi.result_ret (site_result s)) n f /\
  variadic_link (active_world V j D) md (addr B) n f /\
  base+24 <= size_modulus S64 /\ accessible S64 (base+16) v = true /\ word_at v (base+16) <> tag /\
  accessible S64 (base+8) v = true /\ exists q,
    Receipt.resolved files locate (NextChoice.links files owner) i j p s (Binding key f (env B)) q /\
    GenericMiss.no_named_generic_row files V i v j q /\
    foreign files locate relocate i generic_line v = Some (j,q) /\
    word_at v (base+8) = address_of (addr B) q.
Proof.
  intros n base key Load Diff Own Absent Find Name Direct Path Test Pin Unique Rep Saved.
  destruct (inspected n f s D Load Test) as (Eligible & Plain & Fast & Link & Named & Packet & b & q & Lower &
    (need & ws & res & Obj) & Adapter & Away & Here & Range & Zero & Target).
  rewrite Pin in Lower. injection Lower as <-. fold key in Adapter.
  set (entry := address_of (addr B) q) in *.
  pose proof (SelectDynamicForm.path_spec _ _ _ _ _ _ Path Direct) as Facts.
  assert (Pos : 0 < tag) by (destruct Facts as [(a & b & c & _ & H & _)|(? & ? & ? & ? & ? & E & _)]; congruence).
  destruct (load Load _ _ Zero v m Rep) as [Access Tag].
  destruct (load Load _ _ Target v m Rep) as [Read Word].
  split; [exact Eligible|]. split; [exact Plain|].
  refine (conj Fast (conj Facts (conj Link (conj Range (conj Access (conj _ (conj Read _))))))).
  - lia.
  - exists q. split.
    + split; [exact Saved|]. split.
      { unfold NextChoice.links. fold A n. rewrite Absent,Own. fold B. now rewrite Find. }
      refine (conj eq_refl (conj Find (conj Name (conj Packet (conj _ Adapter))))).
      change (BufferEntry.label f = Some key). unfold BufferEntry.label. now rewrite Obj,Name.
    + split.
      * intros k b Row Lower. specialize (Unique k Lower). subst k.
        change (NextChoice.imports raw owner V i n = Some b) in Row.
        unfold NextChoice.imports in Row. destruct (NextChoice.links _ _ _ _) as [[ge g]|]; [|discriminate].
        change (NextChoice.named (program (raw i)) n = false) in Named.
        change (fast_object (at_file V i) n = None) in Fast. rewrite Fast,Named,andb_false_r in Row. discriminate.
      * split; [|exact Word]. unfold foreign,destination,lookup.
        assert (Decode : file_decode (code (files i)) generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
        rewrite Decode. change (effective_address (mkAddress RSI 8) v) with (wrap S64 (base+8)).
        pose proof (get_reg_range S64 RSI v) as R. fold base in R. rewrite wrap_small,Read,Word by lia.
        fold A. rewrite Away,Here. destruct (Fin.eq_dec i j); congruence.
Qed.
End Image.

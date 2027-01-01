(** A signature mismatch sends the call through the adapter. We use
    the address that the machine read to identify the checked function
    and recover its argument and stack limits. *)
From Backend Require Sites Hit Indirect BufferEntry PacketRoot ImageEnvironment SelectDynamicForm.
From Backend Require Import Asm SelectTerms SelectRuntime SelectImport.
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Semantics ExternalMachine.
From Backend Require Import Plan Layout Regs Amd64Survives SelectDriver SelectCrossEdge Amd64StaticUsesLines FunctionImage ImageViews ImageExtended.
From Backend Require SelectScope Joint DirectManifest NextChoice LibraryOffer Ownership BufferedOrigin NativeEntry GenericMiss.
From Backend Require Import RawPlan.
Import ListNotations.
Section Image.
Context {extra : list Values.ptr}.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable protected_leaf : id -> bool.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable ptr local : id -> list (list (list line)) -> plan_item -> bool.
Variable abort : Indirect.decoder.
Let dyn := fun i os x => local i os x || ptr i os x.
From Backend Require PointerPlan.
Hypothesis Local : PointerPlan.named_only local.
Hypothesis Pass : Joint.checked_with raw units V providers locate relocate library provide protected_leaf dyn local = true.
Hypothesis Need : Indirect.requires_roots raw locate V providers extra protected_leaf abort ptr.
From Backend Require Import Amd64Word Amd64Machine Amd64Step Amd64File Amd64ProcedureLoop SelectIndirectLink.
From Backend Require PointerPlan PointerMiss UniqueCheck FixedActivation Room.
From Stdlib Require Import Lia.
Local Open Scope Z_scope.
Lemma evidence i p u j q D c how d a s cfg F :
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a s cfg F ->
  honest (active_world V i D) (rt (files i)) ->
  variadic_func (call_function a) = false /\
  Room.fits (program (files j)) (call_function a) (site_args s) = true /\
  FixedActivation.headers (active_world V j d) (files j) (call_function a) (get_reg S64 RSI u) q /\
  exists sig result, Abi.call_signature (site_result s) (site_args s) = Some sig /\ sig <> Abi.never_signature /\
    SelectDynamicForm.local_path (program (files j)) sig (site_args s) result (IFunc (call_function a)) = true.
Proof.
  intros Ask Honest.
  pose proof Ask as (_ & _ & Route & _ & _ & xs & f & label & sig & thread & _ & _ & _ &
    (g & b & tmp & Member & Block & Raw) & _ & Lower & Rep & Signature & Mismatch & Bound & _ & _ &
    Link & Found & Name & _ & Label & Pc & Child & _).
  destruct (PointerPlan.checked raw units V providers locate relocate library provide protected_leaf ptr local Local Pass _ _ _ _ _ _ Member Block Raw) as (os & x & z & eb & off & idx & v & tag & rt0 & ch & size & cells & need & out & Ok & Built & HereX & _).
  destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x Ok)))) as (T & _ & _ & Low & Load & Full).
  pose proof (ImageWords.adapter raw locate V providers protected_leaf T ptr i os x
    (conj Built (conj HereX (conj Ok (proj1 (Full i os x Ok))))) Load) as Words.
  destruct (PointerPlan.source raw units V providers locate relocate library provide protected_leaf ptr local Local Pass T _ _ _ _ _ _ Member Block Raw
    (fun k os x H => proj1 (Full _ _ _ H))) as (dest & tag0 & Sig & Ne & Rows).
  rewrite Signature in Sig. injection Sig as <-.
  destruct Mismatch as [Bad|[_ Miss]]; [contradiction|].
  set (n := site_name s) in *. set (base := get_reg S64 RSI u) in *.
  change (function_lower (shared_world V) n = Some base) in Lower. rewrite Low in Lower.
  assert (InNames : In n (map ImageEnvironment.key (ImageEnvironment.functions T))).
  { unfold ImageEnvironment.lower,ImageEnvironment.named in Lower.
    destruct (filter _ _) as [|r [|r' rs]] eqn:Filt;try discriminate.
    assert (In r (filter (fun r => name_eqb n (ImageEnvironment.key r)) (ImageEnvironment.functions T))) by (rewrite Filt;now left).
    apply filter_In in H as [M Eq]. apply term_eqb_eq in Eq. rewrite Eq. now apply in_map. }
  apply forallb_forall with (x:=n) in Rows; [|exact InNames].
  unfold L,NextChoice.links in Link. destruct (find_fn (env (files i)) n) eqn:Absent; [discriminate|].
  destruct (owner n) as [k|] eqn:Owner; [|discriminate].
  destruct (find_fn (env (files k)) n) as [[g'|]|] eqn:Find; try discriminate. injection Link as _ Eq. subst g'.
  unfold Sites.row in Rows. fold owner files in Rows. rewrite Owner,Find in Rows.
  destruct (Fin.eq_dec i k) as [<-|Diff]; [congruence|].
  apply andb_true_iff in Rows as [Left Right]. apply andb_true_iff in Left as [_ Path]. apply andb_true_iff in Right as [_ Dest].
  unfold Sites.destination in Dest. fold files in Dest.
  destruct (fast_object _ _) as [[t addr0]|] eqn:Obj; [|discriminate].
  assert (Test : (negb (sig =? Abi.never_signature) && (sig =? t))%bool = false).
  { destruct (Z.eqb_spec sig t); [|now rewrite andb_false_r]. subst t.
    destruct (linked_fast _ _ Honest n sig addr0 Obj) as (lo & gen & Pin & _ & _ & Read).
    change (function_lower (shared_world V) n = Some lo) in Pin. rewrite Low,Lower in Pin. injection Pin as <-.
    destruct (Read u _ Rep) as (_ & _ & _ & Word & _). contradiction. }
  rewrite Test in Dest. rewrite Label in Dest.
  match type of Dest with context [label_pc ?ls label] => destruct (label_pc ls label) as [r|] eqn:At end; [|rewrite andb_false_r in Dest;discriminate].
  rewrite !andb_true_iff in Dest. destruct Dest as [[[[Fixed _] Fit] Impl] Remote]. apply negb_true_iff in Fixed.
  apply andb_true_iff in Remote as [Here _]. apply NextChoice.located in Here.
  pose proof (Words i k n base f label r Lower Owner Find Label At) as Header.
  destruct (Header u _ Rep) as [_ Word].
  destruct (UniqueCheck.named_or_indirect files locate relocate i _ _ _ _ Route) as [(ad & Dec & Go)|(nm & z0 & Bad & _)]; [|discriminate].
  assert (Decode : file_decode (code (files i)) generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
  rewrite Decode in Dec. injection Dec as <-.
  change (locate (word_at u (wrap S64 (base+8))) = Some (j,q)) in Go.
  pose proof (get_reg_range S64 RSI u) as Range. fold base in Range. rewrite wrap_small,Word,Here in Go by lia. injection Go as <- <-.
  assert (Fn : call_function a = f) by now rewrite Child.
  rewrite Fn. split; [exact Fixed|]. split; [exact Fit|]. split.
  - exact (Sites.headers raw V providers i k f base r Impl Header).
  - exists sig,(Abi.result_ret dest). auto.
Qed.
Lemma destination i p u j q D c how d a s cfg F ys :
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a s cfg F ->
  honest (active_world V i D) (rt (files i)) ->
  (List.length (fn_params (call_function a)) <= List.length (site_args s))%nat ->
  variadic_func (call_function a) = false /\
  FixedActivation.target (active_world V j d) (files j) (BufferedOrigin.with_arguments a ys) /\
  Room.fits (program (files j)) (call_function a) (site_args s) = true.
Proof.
  intros Ask Honest Enough.
  destruct (evidence _ _ _ _ _ _ _ _ _ _ _ _ _ Ask Honest) as (Fixed & Fit & Header & sig & result & Signature & Ne & Path).
  split; [exact Fixed|]. split; [|exact Fit].
  exact (PointerMiss.target files locate relocate V L i j D d p u q c how a s cfg F ys sig result Ask Honest Signature Ne Fixed Enough Header Path).
Qed.
End Image.

(** The adapter reads its body address from a word in the emitted
    object. The loader supplies the value, while the compiler listing
    proves that the adapter has permission to read it. *)
From Backend Require PacketWords Amd64WordFile Eligible.
Lemma variadic w B f :
  built B -> In (IFunc f) (program B) -> setjmp_func f = false ->
  Eligible.eligible (program B) f = true ->
  variadic_link w (program B) (addr B) (fn_name f) f -> adapter_link w B f.
Proof.
  intros Built Member Plain Test (b & slot & adapter & _ & _ & _ & Link & Read).
  exists slot. split; [exact Link|]. split; [|exact Read].
  unfold Eligible.eligible in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[[[Var _] _] _] Room]. unfold Eligible.required in Room.
  destruct (Abi.lower_function _ _) as [pl|] eqn:Plan; [|discriminate].
  pose proof (proj2 (Amd64WordFile.lowered_public _ _ _ Plan)) as Obj.
  replace (pl_object (entry_plan f pl)) with (pl_object pl) in Obj by
    (unfold entry_plan,share_param_lowers; destruct (shared_flights f); reflexivity).
  unfold Abi.public_object in Obj. destruct (Abi.adapter_return _); [|discriminate].
  rewrite Var in Obj. injection Obj as Kind.
  eapply PacketWords.permission; [exact Built|exact Member|exact Plain|exact Plan|symmetry; exact Kind|exact Link].
Qed.

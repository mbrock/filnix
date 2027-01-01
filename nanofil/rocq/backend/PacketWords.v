(** A call to a variadic function involves two indirect calls. The caller
    reads the public [[fast-generic-convention|adapter]] from the function
    object. The adapter reads the private body address from a separate
    word. We check both destinations and the zero signature at startup.
    The runtime must keep those three words readable and unchanged. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Steps.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64StaticUsesLines Gimso SelectTerms
  SelectRuntime SelectCrossEdge SelectImport FunctionImage ImageViews SelectDriver.
From Backend Require DirectManifest NextChoice NextBranch Ownership Joint SelectPollStep SelectVariadicObject.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The compiler puts the private address in read-only data next to
    the function object. Recover that permission from the emitted
    listing rather than asking the loader to certify an assembly pattern. *)
Lemma permission B f pl need ws res p :
  built B -> In (IFunc f) (program B) -> setjmp_func f = false ->
  Abi.lower_function (Abi.module_symbols (program B)) f = Some pl ->
  pl_object pl = GenericOnly need ws res ->
  linked_word (rt B) (impl_symbol 0 (name_text (fn_name f)) ++ ".body") 0 = Some p ->
  body_read (rt B) (code B) p 8 Read.
Proof.
  intros (_ & _ & (os & Built & Code & _) & _) Member Plain Lower Kind Link.
  destruct (In_nth_error _ _ Member) as [i At].
  destruct (SelectLayout.emitted_listing _ _ _ _ Built At Plain) as (l & rc & L & Ctx & _).
  rewrite Lower in L. injection L as <-.
  assert (ItemAt : In (Item i f pl rc Entry) (items (program B))).
  { apply item_origin. exists i,f,pl,rc. split; [exact At|]. split; [exact Plain|].
    split; [exact Lower|]. split; [exact Ctx|now left]. }
  rewrite Code. apply (SelectVariadicObject.body_permission os _ _ _ _ _ _ _ Built ItemAt Kind).
  cbn [context]. now rewrite (SelectPollStep.context_name _ _ _ _ Lower Ctx).
Qed.

Section Image.
Context {count : nat} (raw : Fin.t count -> file) (V : @views count)
  (names : list (name * Fin.t count)).
Let owner := DirectManifest.owner names.
Let files := NextChoice.image raw owner V.
Let w := shared_world V.

(** Several callers may share one object. Follow the first binding
    of each name, just as the linker does. Ignore a provider if no
    file imports it or if callers use its fast entry. *)
Definition used n := existsb (fun i => match table (files i) n with
  | Some _ => true | None => false end) (Ownership.enumerate count).

Definition words n : option (list (Z * Z)) :=
  match fast_object w n, owner n with
  | None,Some j => if used n then
      let B := files j in let public := impl_symbol 0 (name_text n) in
      match function_lower w n, find_fn (env B) n, label_pc (code B) public,
        linked_word (rt B) (public ++ ".body") 0 with
      | Some b,Some (Semantics.Defined f),Some q,Some p =>
        if (b+24 <=? size_modulus S64) && negb (setjmp_func f) then
          match Abi.lower_function (Abi.module_symbols (program B)) f with
          | Some pl => match pl_object pl, label_pc (code B) (impl_symbol (pl_sig pl) (name_text n)) with
            | GenericOnly _ _ _,Some pc => Some [(b+16,0);(b+8,address_of (addr B) q);(p,address_of (addr B) pc)]
            | _,_ => None end
          | None => None end
        else None
      | _,_,_,_ => None end
    else Some []
  | _,_ => Some [] end.

Definition read v r := accessible S64 (fst r) v && (word_at v (fst r) =? snd r).
Definition check v := forallb (fun r => match words (fst r) with
  | Some xs => forallb (read v) xs | None => false end) names.

(** Only the addresses matter to the runtime. It need not know
    which instruction, function or file will read a word. *)
Definition slots := flat_map (fun r => match words (fst r) with
  | Some xs => map fst xs | None => [] end) names.
Definition preserved v := forall a, In a slots -> forall t m, represents_memory w t m ->
  accessible S64 a t = true /\ word_at t a = word_at v a.

Lemma checked v n j : check v = true -> preserved v -> owner n = Some j ->
  exists xs, words n = Some xs /\ forall a x, In (a,x) xs -> forall t m, represents_memory w t m ->
    accessible S64 a t = true /\ word_at t a = x.
Proof.
  intros Test Keep Own. unfold owner,DirectManifest.owner in Own.
  destruct (find _ _) as [[k i]|] eqn:Row; [|discriminate].
  apply find_some in Row as [I Eq]. cbn in Eq. apply term_eqb_eq in Eq. subst k.
  apply forallb_forall with (x:=(n,i)) in Test; [|exact I]. cbn [fst] in Test.
  destruct (words n) as [xs|] eqn:E; [|discriminate]. exists xs. split; [reflexivity|].
  intros a x Here t m Rep. assert (InSlots : In a slots).
  { apply in_flat_map. exists (n,i). split; [exact I|]. cbn [fst]. rewrite E. now apply in_map with (f:=@fst Z Z) in Here. }
  apply forallb_forall with (x:=(a,x)) in Test; [|exact Here].
  apply andb_true_iff in Test as [_ Value]. apply Z.eqb_eq in Value.
  destruct (Keep a InSlots t m Rep) as [Access Same]. split; [exact Access|now rewrite Same].
Qed.

Theorem sound v locate relocate : (forall i, built (files i)) ->
  check v = true -> preserved v -> Joint.PacketLoad raw V names locate relocate.
Proof.
  intros Built Test Keep i site sig Call j b f q Own Lower Found Label.
  destruct (NextBranch.positions raw owner locate relocate V i site sig Call) as (e & s & At & Send).
  destruct (NextBranch.static raw owner locate relocate V i site sig e s Built Call At Send)
    as (k & binding & pos & r & base & Row & Fast & _ & Owner & _ & _ & _ & _ & _ &
      (_ & _ & _ & Fn & Name & _) & _).
  fold owner in Own,Found,Label |- *. fold files in Found,Label,Row,Fn |- *.
  rewrite Own in Owner. injection Owner as <-. rewrite Found in Fn. injection Fn as Fn.
  rewrite <- Fn in Name.
  set (n := site_name site) in *. assert (U : used n = true).
  { apply existsb_exists. exists i. split; [apply Ownership.full|]. now rewrite Row. }
  destruct (checked v n j Test Keep Own) as (xs & E & Reads).
  change (fast_object w n = None) in Fast. change (function_lower w n = Some b) in Lower.
  unfold words in E. cbn zeta in E. rewrite Fast,Own,U,Lower,Found,Label in E.
  destruct (linked_word _ _ _) as [p|] eqn:Link; [|discriminate].
  destruct (_ && _) eqn:Ok; [|discriminate]. apply andb_true_iff in Ok as [Range Plain].
  apply Z.leb_le in Range. apply negb_true_iff in Plain.
  destruct (Abi.lower_function _ _) as [pl|] eqn:Plan; [|discriminate].
  destruct (pl_object pl) as [|need ws res] eqn:Kind; [discriminate|].
  destruct (label_pc (code (files j)) (impl_symbol (pl_sig pl) (name_text n))) as [pc|] eqn:Pc;
    [|discriminate]. injection E as <-.
  split.
  - split; [exact Range|]. intros u m Rep.
    destruct (Reads (b+16) 0 (or_introl eq_refl) u m Rep) as [A B].
    exact (conj A (conj B (Reads (b+8) _ (or_intror (or_introl eq_refl)) u m Rep))).
  - unfold adapter_link. rewrite Name. exists p. split; [exact Link|]. split.
    + pose proof (find_fn_in _ _ _ Found) as Member.
      rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built j)))))) in Member.
      eapply permission; [apply Built|exact Member|exact Plain|exact Plan|exact Kind|now rewrite Name].
    + intros u m Rep. destruct (Reads p (address_of (addr (files j)) pc) (or_intror (or_intror (or_introl eq_refl))) u m Rep) as [A Value].
      split; [exact A|]. intros l pos' L Q. rewrite Plan in L. injection L as <-. rewrite Pc in Q. now injection Q as <-.
Qed.
End Image.

(** A same-file variadic call can reach a function that no other file
    imports. We follow the allocated calls to find the words their
    [[thunk]] and adapter read, including the private body address. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled SelectRuntime SelectCrossEdge
  FunctionImage ImageViews SelectDriver SelectFamilies SelectImport SelectInvoke MarkCall.
From Backend Require DirectManifest NextChoice Ownership LocalRule LocalWords LocalSafety PacketWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Image.
Context {count : nat} (raw : Fin.t count -> file) (units : Fin.t count -> nat)
  (relocate : Fin.t count -> string -> option Z) (V : @views count) (providers : list (name * Fin.t count)).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let arm := LocalRule.arm raw units relocate V providers.

(** The image checker selects the calls. For each selected call, the
    loader check rejects a missing address or an unreadable word. *)
Definition words i n := let A := files i in let md := program A in
  let public := impl_symbol 0 (name_text n) in
  match find_direct n md, function_lower (at_file V i) n, label_pc (code A) public,
        linked_word (rt A) (public ++ ".body") 0 with
  | Some (Semantics.Defined g), Some b, Some q, Some p =>
    if b+24 <=? size_modulus S64 then
      match Abi.lower_function (Abi.module_symbols md) g with
      | Some pl => match label_pc (code A) (impl_symbol (pl_sig pl) (name_text n)) with
        | Some pc => Some [(b+16,0);(b+8,address_of (addr A) q);(p,address_of (addr A) pc)]
        | None => None end
      | None => None end
    else None
  | _,_,_,_ => None end.
Definition demand i x := match action x with
  | Instruction _ _ _ op => match decode_named (unmark op) with
    | Some (_,_,TEntry n (SigNumber _),_) => words i n
    | _ => None end
  | _ => None end.
Definition demands := flat_map (fun i => let md := program (files i) in
  match force_pieces (module_code_allocated md) with
  | Some os => map (demand i) (filter (arm i os) (items md))
  | None => [None] end) (Ownership.enumerate count).
Definition check v := forallb (fun row => match row with
  | Some xs => forallb (PacketWords.read v) xs | None => false end) demands.

(** Startup can check the contents once. The runtime must keep those
    same addresses readable and unchanged in every later heap. *)
Definition slots := flat_map (fun row => match row with
  | Some xs => map fst xs | None => [] end) demands.
Definition preserved v := forall a, In a slots -> forall t m, represents_memory (shared_world V) t m ->
  accessible S64 a t = true /\ word_at t a = word_at v a.

Theorem sound v : check v = true -> preserved v -> LocalSafety.words raw units relocate V providers.
Proof.
  intros Test Keep. apply LocalWords.equivalent.
  intros i os x A md w Build Member On Hit ord eb off op idx d n sig args g b q p Act Dec Site Base Label Link.
  assert (InRow : In (words i n) demands).
  { apply in_flat_map. exists i. split; [apply Ownership.full|]. cbn beta zeta. unfold files. fold A md. rewrite Build.
    apply in_map_iff. exists x. split; [unfold demand; now rewrite Act,Dec|]. now apply filter_In. }
  unfold check in Test. apply forallb_forall with (x:=words i n) in Test; [|exact InRow].
  destruct (words i n) as [xs|] eqn:E; [|discriminate].
  assert (Read : forall a z, In (a,z) xs -> forall t m, represents_memory w t m ->
    accessible S64 a t = true /\ word_at t a = z).
  { intros a z Here t m Rep. assert (Slot : In a slots).
    { apply in_flat_map. exists (Some xs). split; [exact InRow|]. now apply in_map with (f:=@fst Z Z) in Here. }
    apply forallb_forall with (x:=(a,z)) in Test; [|exact Here].
    apply andb_true_iff in Test as [_ Value]. apply Z.eqb_eq in Value.
    destruct (Keep a Slot t m Rep) as [Access Same]. split; [exact Access|now rewrite Same]. }
  unfold words in E. cbn zeta in E. unfold files in E. fold A md w in E.
  rewrite (proj1 Site),Base,Label,Link in E.
  destruct (_ <=? _) eqn:Bound; [apply Z.leb_le in Bound|discriminate].
  destruct (Abi.lower_function _ _) as [pl|] eqn:Plan; [|discriminate].
  destruct (label_pc _ _) as [pc|] eqn:Pc; [|discriminate]. injection E as <-.
  split.
  - split; [exact Bound|]. intros t m Rep.
    destruct (Read (b+16) 0 (or_introl eq_refl) t m Rep) as [Access Tag].
    exact (conj Access (conj Tag (Read (b+8) _ (or_intror (or_introl eq_refl)) t m Rep))).
  - intros t m Rep. destruct (Read p (address_of (addr A) pc) (or_intror (or_intror (or_introl eq_refl))) t m Rep) as [Access Value].
    split; [exact Access|]. intros l j Lower At. rewrite Plan in Lower. injection Lower as <-.
    rewrite Pc in At. now injection At as <-.
Qed.
End Image.

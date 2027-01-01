(** An indirect call can read any registered function object. We check
    the words that lead to the adapter and the fast entry at startup.
    A variadic adapter can also read a private body address. These
    checks say where the words point. The caller still needs permission
    to call through the pointer. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled SelectTerms SelectRuntime SelectCrossEdge
  FunctionImage ImageViews SelectDriver.
From Backend Require DirectManifest NextChoice Ownership ImageEnvironment BufferEntry ImageWords
  SelectDynamicForm JointFamilies PacketWords Indirect Sites PointerLocal ObjectWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Image.
Context {count : nat} (raw : Fin.t count -> file) (V : @views count)
  (providers : list (name * Fin.t count)) (T : ImageEnvironment.table) (ptr : JointFamilies.test count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.

(** A rejected site cannot create a demand. We collect the selected
    instructions once, even if several names share an owner. *)
Definition selected := flat_map (fun i => let md := program (files i) in
  match force_pieces (module_code_allocated md) with
  | Some os => map (fun x => (i,x)) (filter (ptr i os) (items md))
  | None => [] end) (Ownership.enumerate count).

(** The adapter and signature remain readable even when the listing
    has no fast label. In that case we make no claim about offset zero. *)
Definition header b generic tag (fast : option Z) :=
  if b+24 <=? size_modulus S64 then
    Some ((b+16,tag)::(b+8,generic)::match fast with Some a => [(b,a)] | None => [] end)
  else None.
Definition object n :=
  match ImageEnvironment.lower T n, owner n with
  | Some b, Some j => let A := files j in
    match find_fn (env A) n with
    | Some (Semantics.Defined f) =>
      match BufferEntry.label f with
      | Some l => match label_pc (code A) l with
        | Some q => let generic := address_of (addr A) q in
          match Abi.public_object f with
          | Some (FastAndGeneric t _ _ _) => header b generic t (ImageWords.entry raw V providers j f t)
          | Some (GenericOnly _ _ _) => header b generic 0 None
          | None => None end
        | None => None end
      | None => None end
    | _ => Some [] end
  | _,_ => Some [] end.

(** A short packet stops before the adapter loads its body. Only a
    call in the defining file with enough arguments needs this slot. *)
Definition fits (i : Fin.t count) g (site : Fin.t count * plan_item) :=
  if Fin.eq_dec i (fst site) then
    match action (snd site) with
    | Instruction _ _ _ op => match SelectDynamicForm.decode op with
      | Some (_,_,_,_,args,_,_,_,_) =>
        Nat.leb (List.length (fn_params g)) (List.length args) && Nat.leb (List.length args) 32
      | None => false end
    | _ => false end
  else false.
Definition private_word calls n :=
  match ImageEnvironment.lower T n, owner n with
  | Some _,Some i => let A := files i in
    match find_fn (env A) n with
    | Some (Semantics.Defined g) => if variadic_func g && existsb (fits i g) calls then
      match linked_word (rt A) (impl_symbol 0 (name_text n) ++ ".body") 0,
        Abi.lower_function (Abi.module_symbols (program A)) g with
      | Some slot,Some pl => match label_pc (code A) (impl_symbol (pl_sig pl) (name_text n)) with
        | Some pc => Some [(slot,address_of (addr A) pc)]
        | None => None end
      | _,_ => None end
    else Some []
    | _ => Some [] end
  | _,_ => Some [] end.

Definition demands := let calls := selected in match calls with
  | [] => []
  | _ => flat_map (fun r => [object (fst r);private_word calls (fst r)]) providers end.
Definition check v := forallb (fun row => match row with
  | Some xs => forallb (PacketWords.read v) xs | None => false end) demands.
Definition slots := flat_map (fun row => match row with
  | Some xs => map fst xs | None => [] end) demands.
Definition preserved v := forall a, In a slots -> forall t m, represents_memory (shared_world V) t m ->
  accessible S64 a t = true /\ word_at t a = word_at v a.

Variable locate : Z -> option (Fin.t count * nat).
Variable marks : Fin.t count -> bool.
Lemma listed i os x : force_pieces (module_code_allocated (program (files i))) = Some os ->
  In x (items (program (files i))) -> ptr i os x = true -> In (i,x) selected.
Proof.
  intros Build Member On. apply in_flat_map. exists i. split; [apply Ownership.full|].
  cbn beta zeta. rewrite Build. apply in_map_iff. exists x.
  split; [reflexivity|now apply filter_In].
Qed.
Lemma rows i x n j : In (i,x) selected -> owner n = Some j ->
  In (object n) demands /\ In (private_word selected n) demands.
Proof.
  intros Site Own.
  unfold owner,DirectManifest.owner in Own. destruct (find _ _) as [[k a]|] eqn:Row; [|discriminate].
  apply find_some in Row as [Member Eq]. cbn in Eq. apply term_eqb_eq in Eq. subst k.
  unfold demands. destruct selected as [|s rest]; [contradiction|].
  split; apply in_flat_map; exists (n,a); split; try exact Member; cbn [fst In]; auto.
Qed.

Variable v : machine.
Hypothesis Test : check v = true.
Hypothesis Keep : preserved v.
Lemma reads row : In row demands -> exists xs, row = Some xs /\
  forall a z, In (a,z) xs -> forall t m, represents_memory (shared_world V) t m ->
    accessible S64 a t = true /\ word_at t a = z.
Proof.
  intro Member. pose proof (proj1 (forallb_forall _ _) Test row Member) as Pass.
  destruct row as [xs|]; [|discriminate]. exists xs. split; [reflexivity|].
  intros a z Here t m Rep. assert (Slot : In a slots).
  { apply in_flat_map. exists (Some xs). split; [exact Member|]. now apply in_map with (f:=@fst Z Z) in Here. }
  apply forallb_forall with (x:=(a,z)) in Pass; [|exact Here].
  apply andb_true_iff in Pass as [_ Value]. apply Z.eqb_eq in Value.
  destruct (Keep a Slot t m Rep) as [Access Same]. split; [exact Access|now rewrite Same].
Qed.

Lemma header_at i x : In (i,x) selected -> forall b fast generic tag,
  ImageWords.needs raw V providers T i x b fast generic tag -> ObjectWords.header (shared_world V) b fast generic tag.
Proof.
  intros Hit b fast generic tag (j & n & f & l & q & Low & Own & Find & Lab & Pc & -> & Kind).
  destruct (reads _ (proj1 (rows i x n j Hit Own))) as (xs & E & Read).
  unfold object in E. unfold files,owner in E. rewrite Low,Own,Find,Lab,Pc in E.
  assert (Demand : header b (address_of (addr (files j)) q) tag fast = Some xs).
  { destruct (Abi.public_object f) as [[t need ws res|need ws res]|]; [| |contradiction];
      destruct Kind as [-> ->]; exact E. }
  unfold header in Demand. destruct (_ <=? _) eqn:Bound; [|discriminate].
  injection Demand as <-. split; [now apply Z.leb_le|]. intros u m Rep.
  destruct (Read (b+16) tag (or_introl eq_refl) u m Rep) as [A Tag].
  destruct (Read (b+8) _ (or_intror (or_introl eq_refl)) u m Rep) as [B Adapter].
  split; [exact A|]. split; [exact Tag|]. split; [exact B|]. destruct fast as [a|]; [|exact Adapter].
  split; [exact Adapter|]. exact (Read b a (or_intror (or_intror (or_introl eq_refl))) u m Rep).
Qed.

(** The scan already includes every requested call. The local branch
    can use its words even when another file needs a different row test. *)
Theorem local_words i os x : force_pieces (module_code_allocated (program (files i))) = Some os ->
  In x (items (program (files i))) -> ptr i os x = true -> PointerLocal.loaded raw V providers T i x.
Proof.
  intros Built Member On. pose proof (listed i os x Built Member On) as Hit.
  split; [exact (header_at i x Hit)|].
  intros ord eb off op idx out p sig args size cells need results n b g Act Dec Low Own Find Var [Min Max].
  set (A := files i). fold files A in Find |- *.
  assert (Fits : existsb (fits i g) selected = true).
  { apply existsb_exists. exists (i,x). split; [exact Hit|].
    unfold fits. cbn [fst snd]. destruct (Fin.eq_dec i i); [|contradiction]. rewrite Act,Dec.
    apply andb_true_iff. split; now apply Nat.leb_le. }
  destruct (reads _ (proj2 (rows i x n i Hit Own))) as (xs & E & Read).
  unfold private_word in E. unfold files,owner in E. rewrite Low,Own in E. cbn zeta in E. fold A in E.
  rewrite Find,Var,Fits in E. cbn [andb] in E.
  destruct (linked_word _ _ _) as [slot|]; [|discriminate].
  destruct (Abi.lower_function _ _) as [pl|] eqn:Plan; [|discriminate].
  destruct (label_pc _ _) as [pc|] eqn:Pc; [|discriminate]. injection E as <-.
  exists slot. split; [reflexivity|]. intros u m Rep.
  destruct (Read slot _ (or_introl eq_refl) u m Rep) as [Access Value].
  split; [exact Access|]. intros l q Lower At. rewrite Plan in Lower. injection Lower as <-.
  rewrite Pc in At. now injection At as <-.
Qed.

Theorem sound : ImageWords.targets raw locate V providers marks T ptr.
Proof.
  split; intros i os x (Built & Member & On & _);
    [exact (proj1 (local_words i os x Built Member On))|exact (proj2 (local_words i os x Built Member On))].
Qed.
End Image.

(** The loader can request every decoded pointer call without running
    the image inventory itself. We consult that inventory only for a
    requested call, never for a move, a label or a return. *)
Definition calls {count} : JointFamilies.test count := fun _ _ x =>
  match action x with
  | Instruction _ _ _ op => match SelectDynamicForm.decode op with Some _ => true | None => false end
  | _ => false end.

Section Requests.
Context {count : nat} (raw : Fin.t count -> file) (V : @views count)
  (providers : list (name * Fin.t count)) (locate : Z -> option (Fin.t count * nat))
  (marks : Fin.t count -> bool) (T : ImageEnvironment.table) (request : JointFamilies.test count).
Let full := Sites.full raw V providers locate marks T.
Definition qualifies : JointFamilies.test count := fun i os x =>
  if calls i os x then full i os x else false.
Definition guarded : JointFamilies.test count := fun i os x =>
  if request i os x then qualifies i os x else false.

(** The joint checker can select other rules. Reject a bad request
    even if another rule could handle that instruction. *)
Definition valid := forallb (fun i => let md := program (raw i) in
  match force_pieces (module_code_allocated md) with
  | Some os => forallb (fun x => if request i os x then qualifies i os x else true) (items md)
  | None => false end) (Ownership.enumerate count).

Lemma accepted i os x : guarded i os x = true -> request i os x = true /\ full i os x = true.
Proof.
  unfold guarded,qualifies. destruct (request i os x); [|discriminate].
  destruct (calls i os x); [now split|discriminate].
Qed.

Lemma requested i os x : valid = true -> force_pieces (module_code_allocated (program (raw i))) = Some os ->
  In x (items (program (raw i))) -> request i os x = true -> guarded i os x = true.
Proof.
  intros Pass Build Member On. pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as File.
  cbn beta zeta in File. rewrite Build in File. apply forallb_forall with (x:=x) in File; [|exact Member].
  unfold guarded. rewrite On in File |- *. exact File.
Qed.

(** The startup scan already checked the words for every request.
    Restricting dispatch to guarded requests needs no second word scan. *)
Lemma guarded_words v : check raw V providers T request v = true -> preserved raw V providers T request v ->
  ImageWords.targets raw locate V providers marks T guarded.
Proof.
  intros Test Keep. destruct (sound raw V providers T request locate marks v Test Keep) as [Headers Bodies].
  assert (Subset : forall i os x, ImageWords.checked raw locate V providers marks T guarded i os x ->
    ImageWords.checked raw locate V providers marks T request i os x).
  { intros i os x (Build & Member & Hit & Site).
    exact (conj Build (conj Member (conj (proj1 (accepted i os x Hit)) Site))). }
  split; intros i os x Hit; [exact (Headers i os x (Subset i os x Hit))|exact (Bodies i os x (Subset i os x Hit))].
Qed.
End Requests.

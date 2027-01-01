(** A caller imports the table, but its entries name private objects in
    the provider. We resolve each name in that file and read the loaded
    relocation words before we build the IR view. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine
  Amd64Checks Amd64Step Amd64Aux SelectRuntime HeapCheck Frozen FrozenCold.
From Backend Require ImageEnvironment ImageRows GetterRelocProbe.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Module E := ImageEnvironment.
Module R := GetterRelocProbe.

(** A getter address must identify one inventory row. A private name
    in a different file does not matter unless its address collides. *)
Definition at_getter T a r := match ImageEnvironment.provider r with
  | Some j => match ImageEnvironment.symbol T j (ImageEnvironment.getter r) with Some b => b =? a | _ => false end
  | None => false end.
Definition pair T a := match ImageEnvironment.alone (filter (at_getter T a) (ImageEnvironment.inventory T)) with
  | Some r => match ImageEnvironment.value r with
    | ImageEnvironment.Data g true => let b := payload_base g in (b,b)
    | _ => (0,0) end
  | _ => (0,0) end.

Definition rebuild T w := World (valid_call w) (borrows w) (represents_memory w)
  (lock_state w) (pair T) (data_cache w) (origin_table w) (singleton w)
  (function_lower w) (outside_function w) (issued w) (fast_object w) (imported w)
  (imported_data_names w) (registered_frame w) (local_space w).

Definition declared md n := ImageEnvironment.alone (filter (fun it => match it with
  | IData k _ _ _ => name_eqb n k | _ => false end) md).
Lemma declaration md n it : declared md n = Some it -> In it md.
Proof.
  unfold declared. remember (filter _ md) as xs eqn:F.
  destruct xs as [|x [|y ys]]; try discriminate. intros [= <-].
  assert (H : In x [x]) by now left. rewrite F in H. now apply filter_In in H as [H _].
Qed.

Definition local T j n := match ImageEnvironment.named (ImageEnvironment.rows T j) n with
  | Some r => match ImageEnvironment.value r with
    | ImageEnvironment.Data g true => if ImageEnvironment.owns j r && ImageEnvironment.fits T j r then Some g else None
    | _ => None end
  | _ => None end.

Lemma binding T j n g : local T j n = Some g ->
  lookup n (ImageEnvironment.globals T j) = Some (mkPtr (payload_base g) (Ro (global_id (payload_base g)))).
Proof.
  unfold local. destruct (ImageEnvironment.named _ _) as [r|] eqn:N; [|discriminate].
  destruct (ImageEnvironment.value r) as [c []|] eqn:V; try discriminate.
  destruct (_ && _); [|discriminate]. intros [= <-].
  destruct (ImageRows.named_spec _ _ _ N) as [L _]. unfold ImageEnvironment.pointer in L. now rewrite V in L.
Qed.

Definition resolve T j md n := match declared md n, local T j n,
    ImageEnvironment.symbol T j (getter_symbol (name_text n)) with
  | Some it, Some g, Some a => let b := payload_base g in
    if GetterRelocProbe.leaf n it && (0 <? a) && (0 <? b) && (fst (pair T a) =? b) then Some (a,b) else None
  | _,_,_ => None end.

Theorem resolved T j md n a b w : resolve T j md n = Some (a,b) ->
  (exists it, In it md /\ GetterRelocProbe.leaf n it = true) /\
  ImageEnvironment.symbol T j (getter_symbol (name_text n)) = Some a /\
  lookup n (ImageEnvironment.globals T j) = Some (mkPtr b (Ro (global_id b))) /\
  getter_pair (rebuild T w) a = (b,b).
Proof.
  unfold resolve. destruct (declared md n) as [it|] eqn:D; [|discriminate].
  destruct (local T j n) as [g|] eqn:G; [|discriminate].
  destruct (ImageEnvironment.symbol _ _ _) as [x|]; [|discriminate]. cbv zeta.
  destruct (_ && _) eqn:Test; [|discriminate]. intros [= <- <-].
  rewrite !andb_true_iff,Z.eqb_eq in Test. destruct Test as [[[Leaf _] _] P].
  split; [exists it; split; [now apply declaration in D|exact Leaf]|].
  split; [reflexivity|]. split; [now apply binding|].
  change (pair T x = (payload_base g,payload_base g)). rewrite <- P.
  unfold pair. destruct (ImageEnvironment.alone _) as [r|]; [destruct (ImageEnvironment.value r) as [c []|]|]; reflexivity.
Qed.

(** The provider index comes from the caller's visible row. We look up
    the declaration, cache and relocation label at that index. *)
Definition table_name n := ".Lpizlonated_" ++ name_text n ++ "..relocs".
Definition source T caller n j g := match ImageEnvironment.named (ImageEnvironment.rows T caller) n with
  | Some r => match ImageEnvironment.provider r,ImageEnvironment.value r with
    | Some k,ImageEnvironment.Data h true => ImageEnvironment.reads caller r && Nat.eqb j k &&
        (address g =? address h) && (payload_base g =? payload_base h)
    | _,_ => false end
  | _ => false end.

Lemma caller_binding T caller n j g : source T caller n j g = true ->
  (exists r, ImageEnvironment.named (ImageEnvironment.rows T caller) n = Some r /\ ImageEnvironment.provider r = Some j /\
    ImageEnvironment.reads caller r = true /\ ImageEnvironment.value r = ImageEnvironment.Data g true) /\
  lookup n (ImageEnvironment.globals T caller) = Some (mkPtr (payload_base g) (Ro (global_id (payload_base g)))).
Proof.
  unfold source. destruct (ImageEnvironment.named _ _) as [r|] eqn:N; [|discriminate].
  destruct (ImageEnvironment.provider r) as [k|] eqn:P; [|discriminate].
  destruct (ImageEnvironment.value r) as [h []|] eqn:V; try discriminate.
  rewrite !andb_true_iff,Nat.eqb_eq,!Z.eqb_eq. intros [[[Read ->] A] B].
  assert (g = h) by (destruct g,h; cbn in A,B; congruence). subst g.
  split; [exists r; auto|]. destruct (ImageRows.named_spec _ _ _ N) as [L _].
  unfold ImageEnvironment.pointer in L. now rewrite V in L.
Qed.

Definition replay T (modules : nat -> option module) caller n j data hs s frames gs :=
  match modules j with
  | None => None
  | Some program => match declared program n, local T j n, ImageEnvironment.symbol T j (table_name n) with
    | Some (IData k (LRo tag) align xs),Some h,Some t =>
      if name_eqb n k && term_eqb tag (TAtom "export") && (align =? 8) &&
        source T caller n j h && (t mod 8 =? 0) &&
        start data hs s frames gs program (resolve T j program) t n xs (payload_base h)
      then Some (program,h,t,xs) else None
    | _,_,_ => None end end.

Theorem linked T modules caller n j data hs s frames gs md g table its :
  replay T modules caller n j data hs s frames gs = Some (md,g,table,its) ->
  modules j = Some md /\ In (IData n (LRo (TAtom "export")) 8 its) md /\
  source T caller n j g = true /\ local T j n = Some g /\
  ImageEnvironment.symbol T j (table_name n) = Some table /\
  start data hs s frames gs md (resolve T j md) table n its (payload_base g) = true.
Proof.
  unfold replay. destruct (modules j) as [program|]; [|discriminate].
  destruct (declared program n) as [[| |k lk a xs|]|] eqn:D; try discriminate.
  destruct lk; try discriminate. destruct (local T j n) as [h|]; [|discriminate].
  destruct (ImageEnvironment.symbol _ _ _) as [t|]; [|discriminate].
  destruct (_ && _) eqn:C; [|discriminate]. intros [= <- <- <- <-].
  rewrite !andb_true_iff,!Z.eqb_eq in C. destruct C as [[[[[N L] A] Owner] _] Check].
  apply term_eqb_eq in N,L. subst. apply declaration in D. auto 8.
Qed.

(** The offset and kind can both be zero. A default zero for a missing
    word cannot pass the accessibility check. *)
Lemma loaded md resolve table n its p ks m u i x :
  test_array md resolve table n its p ks m u = true -> nth_error its i = Some x ->
  let a := table + 24*Z.of_nat i in
  accessible S64 a u = true /\ accessible S32 (a+8) u = true /\ accessible S64 (a+16) u = true.
Proof.
  intros Check Hit. destruct (represented _ _ _ _ _ _ _ _ _ _ _ Check Hit) as [Row _].
  destruct x as [| |k [|x|x]| |]; try discriminate.
  cbn [GetterRelocProbe.entry] in Row. destruct (resolve k) as [[a b]|]; [|discriminate].
  unfold GetterRelocProbe.row in Row. cbv zeta in Row |- *. rewrite !andb_true_iff in Row. tauto.
Qed.

(** Only three fields of the loaded row must survive until the helper
    reads them. The four padding bytes do not affect the result. *)
Definition stable u v a := word_at v a = word_at u a /\
  read_at S32 (bytes v) (a+8) = read_at S32 (bytes u) (a+8) /\
  word_at v (a+16) = word_at u (a+16).

Theorem returning T j md table n its p ks m u w v t i x :
  test_array md (resolve T j md) table n its p ks m u = true ->
  nth_error its i = Some x -> reg64_at v RSI + 16 = p -> reg64_at v RDX = table ->
  reg64_at v RCX = Z.of_nat (List.length its) -> stable u v (table + 24*Z.of_nat i) ->
  relocation_effect (rebuild T w) v t ->
  let off := 8 * Z.of_nat i in let b := target (resolve T j md) x in
  word_at t (p+off) = read_at S64 (m_bytes m) (p+off) /\
  word_at t (aux_address (bytes v) p+off) = b /\ aux_at m (p+off) = Ro (global_id b).
Proof.
  intros Check Hit Base Table Count [Off [Kind Get]] (_ & _ & _ & Batch & _).
  destruct (represented _ _ _ _ _ _ _ _ _ _ _ Check Hit) as (Row & _ & Value & Cap & _).
  assert (I : (i < List.length its)%nat) by (apply nth_error_Some; congruence).
  specialize (Batch (Z.of_nat i) ltac:(lia)). unfold relocated in Batch. cbv zeta in Batch.
  destruct x as [| |k [|x|x]| |]; try discriminate.
  cbn [GetterRelocProbe.entry] in Row. destruct (resolve T j md k) as [[a b]|] eqn:Res; [|discriminate].
  destruct (resolved _ _ _ _ _ _ w Res) as (_ & _ & _ & Pair).
  apply andb_true_iff in Row as [_ Row]. unfold GetterRelocProbe.row in Row. cbv zeta in Row.
  rewrite !andb_true_iff,!Z.eqb_eq in Row. destruct Row as [[[[ _ O] K] G] _].
  rewrite Table,Base,Off,Kind,Get,O,K,G,Z.eqb_refl,Pair in Batch.
  cbn [target] in *. rewrite Res in Value,Cap |- *.
  destruct Batch as (_ & _ & _ & A & B). rewrite Value. auto.
Qed.

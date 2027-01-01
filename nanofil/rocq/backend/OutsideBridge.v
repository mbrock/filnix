(** The fast entry sees the declaration's argument widths. The caller
    keeps its own widths. We use one library reply for both views and
    keep the machine, memory and pointer authority of that reply. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalCalls ExternalMachine.
From Backend Require Import SelectTerms Amd64Word Amd64Machine Amd64Flow Amd64File
  SelectRep SelectRuntime SelectContext SelectFramedSafety SelectImport SelectCrossEdge
  OpenIR Located SelectImportPacket LibraryMixed.
From Backend Require OutsideFast OutsideService DeliveryDesign SelectIndirectWords SelectGenericWords
  SelectPacket SelectIndirectExit SelectResult Hit LinkedIR LibraryOffer LinkedPacket.
Import ListNotations.
Local Open Scope Z_scope.

Lemma pointers ps args xs ys :
  Forall2 (fun k j => same_words [k] [j] = true) (map (@fst class name) ps) (map SelectPacket.arg_class args) ->
  SelectGenericWords.convert ps args xs = Some ys -> forall p, In (WPtr p) ys -> In (WPtr p) xs.
Proof.
  revert args xs ys. induction ps as [|[k n] ps IH]; intros [|[j a] args] xs ys K; inversion K; subst.
  - unfold SelectGenericWords.convert. injection 1 as <-. contradiction.
  - destruct xs as [|x xs]; [discriminate|]. unfold SelectGenericWords.convert in *.
    cbn [List.length firstn map combine map2_option fst snd SelectPacket.arg_class].
    destruct (generic_word j k x) as [z|] eqn:G; [|discriminate].
    specialize (IH args xs). destruct (map2_option _ _ _) as [zs|] eqn:E; [|discriminate].
    injection 1 as <-. intros p [->|InTail].
    + left. destruct j,k,x; cbn in *; discriminate || congruence.
    + right. eapply IH; [eassumption|reflexivity|exact InTail].
Qed.

Lemma packet r d o ys sources born m :
  (forall ds, r <> CTuple ds) -> SelectResult.compatible_result (Abi.result_ret d) (Abi.result_ret r) ->
  result_packet d o ys -> Forall (word_authority sources born m) ys ->
  exists zs, result_packet r (observed r o) zs /\ Forall (word_authority sources born m) zs.
Proof.
  intros Scalar Match Packet Auth. destruct r as [|a k|ds]; [| |exact (False_rect _ (Scalar ds eq_refl))];
    destruct d as [|b j|ts]; destruct Match as [Eq|[[Eq Eq']|[Eq Eq']]]; try discriminate.
  - now exists ys.
  - injection Eq as ->. destruct k; try (now exists ys).
    destruct o; try contradiction. destruct Packet as [-> [Range Rest]]. destruct x; try contradiction.
    exists [WInt n]. unfold observed,LinkedIR.observed,wrap. rewrite Z.mod_small by exact Range.
    split; [split; [reflexivity|now split]|exact Auth].
  - injection Eq as ->. injection Eq' as ->. destruct o; try contradiction.
    destruct Packet as [-> [Range [Bound Good]]]. destruct x; try contradiction.
    exists [WInt (wrap S32 n)]. split; [split; [reflexivity|]|constructor; constructor].
    split; [apply Z.mod_pos_bound; compute; reflexivity|auto].
  - injection Eq as ->. injection Eq' as ->. destruct o; try contradiction.
    destruct Packet as [-> [Range Rest]]. destruct x; try contradiction.
    exists [WInt n]. split; [split; [reflexivity|]|assumption]. split; [|exact Rest].
    change (0 <= n < 2^32) in Range. change (0 <= n < 2^64). lia.
Qed.

Lemma transport extra ge s d g xs ys m o t : Hit.good s g -> fn_ret g = Abi.result_ret (site_result d) ->
  indirect_call_conv g (site_result s) (site_args s) xs = Some (Converted ys None) ->
  E_roots extra ge d ys m o t -> E_roots extra ge s xs m (observed (site_result s) o) t.
Proof.
  intros Good Ret Conv (born & u & reads & writes & frees & zs & Grow & Uses & Releases & Local & Mem & Packet & Auth).
  assert (C : SelectGenericWords.convert (fn_params g) (site_args s) xs = Some ys).
  { unfold indirect_call_conv in Conv. cbn zeta in Conv. rewrite length_map in Conv.
    destruct (_ <? _)%nat; [discriminate|]. unfold SelectGenericWords.convert.
    unfold SelectPacket.arg_class. destruct (map2_option _ _ _); congruence. }
  pose proof (pointers _ _ _ _ (SelectIndirectWords.kinds _ _ (Hit.words _ _ Good)) C) as P.
  assert (Keep : forall gs cap, supplied ys gs m cap -> supplied xs gs m cap).
  { intros gs cap H. induction H; [apply argument_cap; auto|now apply global_cap|eapply loaded_cap; eassumption]. }
  destruct (packet _ (site_result d) _ _ _ _ _ (Hit.scalar _ _ Good) ltac:(rewrite <- Ret; exact (Hit.compatible _ _ Good)) Packet Auth) as (out & Typed & Caps).
  exists born,u,reads,writes,frees,out. split; [exact Grow|]. split; [intros; apply Keep; auto|].
  split; [intros b B; destruct (Releases b B) as [G H]; split; [now apply Keep|exact H]|auto].
Qed.

(** The entry contract quantifies over call sites. Its syntax describes
    the declaration's packet and never evaluates the placeholder operands.
    The registered child still carries the actual converted values. *)
Definition params_of g := map (fun p => Arg (fst p) (Tmp (snd p))) (fn_params g).
Definition declared s g := mkCallSite (site_label s)
  (match fn_ret g with RClass k => CResult (site_label s) k | _ => CVoid end)
  (site_name s) (params_of g) (site_rest s) (site_jump s).

Section Bridge.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world).
Let A := files i.

Lemma no_free s : is_free_name (site_name s) = true -> OutsideFast.bind files locate i w s = None.
Proof.
  intro Free. destruct (OutsideFast.bind files locate i w s) as [[[g tag] [x key]]|] eqn:B; [|reflexivity].
  destruct (OutsideFast.binding _ _ _ _ _ _ _ _ B) as (_ & _ & _ & R).
  destruct (OutsideFast.resolved _ _ _ _ _ _ _ _ R) as (_ & N & _). congruence.
Qed.

(** A conditional service alone cannot certify a request. A free call
    satisfies the implication vacuously because it has no fast binding.
    Both caller proofs also demand the positive binding separately. *)
Lemma vacuous {extra} shared how c l s xs g tag x key pc v :
  is_free_name (site_name s) = true ->
  OutsideService.service (extra:=extra) files locate i w shared how c l s xs g tag x key pc v.
Proof. intros Free ys F thread D inner Bind. rewrite (no_free s Free) in Bind. discriminate. Qed.

Theorem reuse {extra} shared how c l s xs g tag x key pc v lib r :
  let n := site_name s in let d := declared s g in let k := address_of (addr A) (S pc) in
  let child := push_address v k in let args := params_of g in
  honest w (rt A) -> Hit.good s g -> external_target (env A) n = true ->
  lib n = Some r -> signature r = tag -> destination r = x -> LibraryMixed.key n r = key ->
  params r = map fst (fn_params g) -> result r = fn_ret g ->
  limit child <= stack child + 2 * import_pop args + import_alloc args + 40 ->
  DeliveryDesign.per_entry (extra:=extra) w (addr A) (env A) lib (program A) c how ->
  OutsideService.service (extra:=extra) files locate i w shared how c l s xs g tag x key pc v.
Proof.
  intros n d k child args Honest Good Ext Row Tag Dest Key Params Result Depth Grant
    ys F thread D inner Bind Shared Lower Mem Site Args Conv Cont Bound Valid Source Line Wire Enter Reg.
  destruct (OutsideFast.binding _ _ _ _ _ _ _ _ Bind) as (_ & Sig & Matched & Resolve).
  destruct (OutsideFast.resolved _ _ _ _ _ _ _ _ Resolve) as (_ & Free & Obj & _ & _ & Outside).
  destruct Site as (_ & q & base & _ & _ & _ & _ & Find).
  assert (Ret : fn_ret g = Abi.result_ret (site_result d)).
  { unfold d,declared. cbn [site_result]. pose proof (Hit.returns _ _ Good) as Allowed.
    destruct fn_ret; try reflexivity; simpl in Allowed; intuition discriminate. }
  assert (Classes : map fst (fn_params g) = map SelectPacket.arg_class (site_args d)).
  { unfold d,declared,params_of. cbn [site_args]. rewrite map_map. reflexivity. }
  assert (Fixed : variadic_func g = false).
  { destruct (variadic_func g) eqn:V; [rewrite (LinkedPacket.variadic_unmatched _ _ V) in Matched; discriminate|reflexivity]. }
  assert (Check : DeliveryDesign.tag_ok r d = true).
  { unfold DeliveryDesign.tag_ok,Abi.call_signature. rewrite <- Ret,Tag.
    change (match Abi.signature (fn_ret g) (map SelectPacket.arg_class (site_args d)) with
      | Some t => t =? tag | None => false end = true). rewrite <- Classes.
    unfold LinkedPacket.matched,Abi.public_object in Matched. rewrite Sig in Matched.
    destruct (Abi.adapter_return _); [|discriminate]. cbn beta iota zeta in Matched. rewrite Fixed in Matched.
    destruct (Abi.signature _ _); [|discriminate]. cbn beta iota zeta in Matched.
    destruct (_ =? Abi.never_signature); [discriminate|now rewrite Z.eqb_sym]. }
  set (b := Binding key g (env A)).
  assert (Entry : DeliveryDesign.entry w (addr A) (env A) lib (program A) c how d b ys (lc_mem l) k v F).
  { split.
    - exists r. change (LibraryMixed.key (site_name s) r = key) in Key.
      cbn [d declared site_name b symbol_name callee]. rewrite Key,Dest,Tag.
      split; [exact Row|]. split; [exact Check|]. split; [reflexivity|]. split; [exact Params|].
      split; [exact Result|]. split; [exact Obj|]. split; [exact (proj1 (proj2 Outside))|].
      split; [now apply same_entry|]. right.
      destruct (linked_fast _ _ Honest _ _ _ Obj) as (p & generic & At & _ & _ & Header).
      rewrite Lower in At. injection At as <-. destruct (Header _ _ Mem) as (Access & Word & _).
      exact (conj Lower (conj (proj1 (linked_functions _ _ Honest _ _ Lower)) (conj Access Word))).
    - split; [exact Find|]. split; [exact Ext|]. split; [exact Free|]. split; [exact (Hit.named _ _ Good)|].
      split; [exact Fixed|]. split; [exact Ret|]. split; [exact Classes|]. split; [exact Cont|].
      split; [exact Depth|]. split; [exact Wire|]. split; [exact Valid|]. exact (conj Enter Source). }
  specialize (Grant d b ys (lc_mem l) k v F thread D Entry Reg).
  unfold DeliveryDesign.answer in Grant. cbn [b symbol_name] in Grant. fold A.
  destruct (call_helper (rt A) key v) as [t|]; [|exact Grant].
  destruct Grant as (o & m & Delivered & Effect). exists o,m. split.
  - exact (DeliveryDesign.receipt w (env A) d ys (lc_mem l) F D b k v t o m Delivered Effect).
  - exact (transport _ _ _ _ _ _ _ _ _ _ Good Ret Conv Effect).
Qed.
End Bridge.

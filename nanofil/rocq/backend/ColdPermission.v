(** A cold cache does not hide a global from the IR. The caller and
    provider both supply its read-only [[capability]]. We track just
    the permission on that identity, so the library can choose either
    permission for new objects. *)
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate
  Cfg Dominance Sites Walk Invariant Identity Steps Evidence ExternalCalls ExternalMachine Single.
From Backend Require Import Located LocatedAllocation LocatedLive LocatedCuts LocatedSharedCaps
  LocatedBindings LocatedMemory LocatedResult OpenIR HeapCheck Frozen FrozenCold ColdContents ColdCut.
From Backend Require ColdProvider ImageEnvironment SelectRuntime EntryPacket Marked PrivateHeap SelectTyped
  InitialCaps Flavours SelectTerms.
Import ListNotations.
Local Open Scope Z_scope.

Definition exposed ge p := In (mkPtr p (Ro (global_id p))) (map snd (ge_globals ge)).

Lemma readable ge p extra xs m : exposed ge p ->
  supplied xs (extra ++ map snd (ge_globals ge)) m (Ro (global_id p)).
Proof.
  intro G. apply (global_cap _ _ _ (mkPtr p (Ro (global_id p)))).
  apply in_or_app. now right.
Qed.

Lemma replay T modules i n j data hs s fs gs md g table its caller :
  ColdProvider.replay T modules i n j data hs s fs gs = Some (md,g,table,its) ->
  exposed (ImageEnvironment.image_env T i caller) (SelectRuntime.payload_base g) /\
  exposed (ImageEnvironment.image_env T j md) (SelectRuntime.payload_base g).
Proof.
  intro Test. destruct (ColdProvider.linked _ _ _ _ _ _ _ _ _ _ _ _ _ _ Test) as
    (_ & _ & Source & Local & _).
  destruct (ColdProvider.caller_binding _ _ _ _ _ Source) as [_ A].
  pose proof (ColdProvider.binding _ _ _ _ Local) as B.
  split; unfold exposed; apply in_map_iff.
  - destruct (lookup_some_in _ _ _ _ A) as (k & _ & I). eexists; split; [|exact I]. reflexivity.
  - destruct (lookup_some_in _ _ _ _ B) as (k & _ & I). eexists; split; [|exact I]. reflexivity.
Qed.

Lemma packet ks m v n a e p : EntryPacket.check ks m (ro v) v n a e = true ->
  FrozenCold.global_ok m v p = true -> a <> global_id p /\ e <> global_id p.
Proof.
  unfold EntryPacket.check. intros H G. apply andb_true_iff in H as [H E].
  apply andb_true_iff in H as [_ A]. pose proof (permission _ _ _ G) as Flag.
  split; intro Eq; rewrite Eq in *; unfold EntryPacket.word_ok in *;
    rewrite Flag, andb_false_r in *; discriminate.
Qed.

Section Table.
Variable p : Z.
Definition mark (i : oid) (flag : bool) := i = global_id p -> flag = true.
Lemma denied m k c : Marked.registered_cap mark m k c -> c <> Obj (global_id p).
Proof. intros H E. subst c. destruct H as (r & _ & _ & F). discriminate (F eq_refl). Qed.

Lemma offered extra ge xs m c : Marked.sources_ok mark ge xs m ->
  (forall q, In q extra -> Marked.ordinary mark m (ptr_cap q)) ->
  supplied xs (extra ++ map snd (ge_globals ge)) m c -> Marked.ordinary mark m c.
Proof.
  intros (G & A & X) Roots H. apply PrivateHeap.offer in H.
  eapply Marked.offered_ordinary; [|exact H]. split; [exact G|]. split; [exact A|].
  intros q I. apply in_app_iff in I as [I|I]; [|auto].
  apply in_map_iff in I as (z & E & I). injection E as ->. auto.
Qed.

Lemma fresh_mark m b flag : (exists r, object_region (global_id p) (m_regions m) = Some r) ->
  mark (new_id m b) flag.
Proof. intros [r F] E. rewrite <- E,unused_id in F. discriminate. Qed.

Lemma grew m bs t : grows m bs t ->
  (exists r, object_region (global_id p) (m_regions m) = Some r) -> Marked.clean_aux mark m ->
  persists m t /\ Marked.clean_aux mark t /\
  forall b, In b bs -> Marked.ordinary mark t (Obj b) /\ Marked.ordinary mark t (Ro b).
Proof.
  intro H. induction H as [m|m al size b bs t q Size Fresh Bound Grow IH]; intros At Aux.
  - split; [apply persists_refl|]. split; [assumption|intros i []].
  - assert (A : Marked.clean_aux mark (allocated m q b)) by now apply Marked.clean_allocated.
    destruct At as [r F]. destruct (IH (ex_intro _ _ (lookup_old m q b _ _ F)) A) as (P & T & More).
    split; [eapply persists_trans; [apply allocated_persists|exact P]|].
    split; [exact T|]. intros i [<-|I]; [|auto]. split; eapply Marked.transport; [exact P| |exact P|].
    all: eexists; split; [cbn [allocated m_regions object_region r_id]; rewrite oid_eqb_refl; reflexivity|].
    all: split; [discriminate|apply fresh_mark; now exists r].
Qed.

Lemma available src bs m t c : Marked.clean_aux mark m -> persists m t ->
  (forall s, In s src -> Marked.ordinary mark t (ptr_cap (span_ptr s))) ->
  (forall b, In b bs -> Marked.ordinary mark t (Obj b) /\ Marked.ordinary mark t (Ro b)) ->
  available_cap src bs m c -> Marked.ordinary mark t c.
Proof.
  intros A P S B [->|[(s & I & ->)|[(s & a & _ & _ & _ & _ & ->)|(b & I & [-> | ->])]]].
  - exact Logic.I.
  - auto.
  - eapply Marked.transport; [exact P|apply A].
  - exact (proj1 (B b I)).
  - exact (proj2 (B b I)).
Qed.

Lemma present_table ge xs m : exposed ge p -> Marked.sources_ok mark ge xs m ->
  exists r, object_region (global_id p) (m_regions m) = Some r.
Proof. intros E [G _]. destruct (G _ E) as (r & F & _). now exists r. Qed.

Lemma returned_at extra ge site xs m o t :
  (exists r, object_region (global_id p) (m_regions m) = Some r) -> Marked.sources_ok mark ge xs m ->
  (forall q, In q extra -> Marked.ordinary mark m (ptr_cap q)) -> E_roots extra ge site xs m o t ->
  persists m t /\ exists ys, result_packet (site_result site) o ys /\ Marked.sources_ok mark ge ys t.
Proof.
  intros E Good Roots (bs & u & src & wr & rel & ys & Grow & Offer & _ & Local & _ & Packet & Results).
  destruct (grew _ _ _ Grow E (proj1 (proj2 Good))) as (P & Aux & Born).
  pose proof (kept_ids_persists _ _ (local_effect_kept _ _ _ _ _ _ Local) (proj1 Local)) as Q.
  pose proof (persists_trans _ _ _ P Q) as Later.
  assert (Src : forall s, In s src -> Marked.ordinary mark u (ptr_cap (span_ptr s))).
  { intros s I. eapply Marked.transport; [exact P|]. eapply offered; [exact Good|exact Roots|].
    apply Offer,in_or_app. auto. }
  split; [exact Later|]. exists ys. split; [exact Packet|]. split.
  - intros q I. eapply Marked.transport; [exact Later|now apply (proj1 Good)].
  - split.
    + intro a. eapply Marked.transport; [exact Q|]. destruct (proj2 (proj2 (proj2 Local)) a) as [->|H]; [apply Aux|].
      exact (available _ _ _ _ _ Aux (persists_refl u) Src Born H).
    + intros q I. eapply Marked.transport; [exact Q|]. rewrite Forall_forall in Results.
      exact (available _ _ _ _ _ (proj1 (proj2 Good)) P Src Born (Results _ I)).
Qed.

Lemma returned extra ge site xs m o t : exposed ge p -> Marked.sources_ok mark ge xs m ->
  (forall q, In q extra -> Marked.ordinary mark m (ptr_cap q)) -> E_roots extra ge site xs m o t ->
  persists m t /\ exists ys, result_packet (site_result site) o ys /\ Marked.sources_ok mark ge ys t.
Proof. intros E G. exact (returned_at _ _ _ _ _ _ _ (present_table _ _ _ E G) G). Qed.

(** A private root may refer to the table with read permission. A
    writable private root must name a heap object instead. *)
Lemma private extra m : PrivateHeap.registered extra m ->
  (exists r, object_region (global_id p) (m_regions m) = Some r /\ r_kind r = GlobalData) ->
  forall q, In q extra -> Marked.ordinary mark m (ptr_cap q).
Proof.
  intros Roots (obj & At & Kind) q I.
  destruct (Roots q I) as (i & r & F & [[E K]|[E K]]); rewrite E; exists r;
    split; [exact F| |exact F|]; split; [congruence| |congruence|intro; reflexivity].
  intro Eq. subst i. congruence.
Qed.

Definition state extra ge c := canonical_memory (c_mem c) /\ state_form (ge_module ge) c /\
  Marked.safe_state mark ge c /\ (forall q, In q extra -> Marked.ordinary mark (c_mem c) (ptr_cap q)).

(** A callee need not import the table by name. Its identity still
    prevents an allocation from creating a writable alias. *)
Lemma core_at extra ge c d : (exists r, object_region (global_id p) (m_regions (c_mem c)) = Some r) ->
  valid (ge_module ge) = Some true -> ge_free ge = free_res -> canonical_environment ge ->
  state extra ge c -> step_rel ge c d -> state extra ge d.
Proof.
  intros E V Free Env (Mem & Form & Safe & Roots) S.
    split; [exact (memory_step _ _ _ Env Mem S)|].
    split; [exact (state_step _ _ _ _ V eq_refl Env Mem S Form)|]. split.
    + eapply Marked.clean_step; [exact V|unfold Marked.deallocator; now rewrite Free|exact Mem| |exact Form|exact Safe|exact S].
      intro b. now apply fresh_mark.
    + intros q I. eapply Marked.transport; [|exact (Roots q I)].
      destruct S as [c d S|c req k b S B].
      * apply kept_ids_persists.
        -- eapply step_next_kept; [rewrite Free; exact InterpIdentity.RM.free_kept|exact S].
        -- eapply step_next_ids; [rewrite Free; exact InterpIdentity.R_free_ids|exact S].
      * eapply persists_trans; [exact (allocated_persists _ req b)|].
        apply persists_same. exact (step_fresh_regions _ _ _ _ S b).
Qed.

(** Library results use their declared packet. A compiled callee can
    instead deliver words that the caller converts to its own classes. *)
Definition response site o := (exists ys, result_packet (site_result site) o ys) \/
  exists ys, o = words_outcome ys /\ (site_result site = CVoid \/ Forall2 accepts (result_words (site_result site)) ys).

Lemma resume extra ge c site o t e : valid (ge_module ge) = Some true -> state extra ge c ->
  open_site ge c site -> returned_env (site_result site) o (fr_env (c_frame c)) = Some e ->
  persists (c_mem c) t -> canonical_memory t -> Marked.clean_aux mark t -> Marked.good_out mark t o ->
  response site o -> state extra ge (resume_external c site e t).
Proof.
  intros V (_ & Form & Safe & Roots) Site Bind Later Bytes Aux Good Result.
    split; [exact Bytes|]. split.
    + destruct Form as (Stack & M & B & D & R & Pr).
      destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind).
      split; [exact Stack|]. rewrite At in R.
      pose proof (route_ready _ _ _ _ _ _ V M R (instr _ _ i _ _)) as Next.
      assert (Defs : incl (inst_temp_defs i) (function_temps (fr_fn (c_frame c)))).
      { inversion R as [| |b k ins F Reach K Bound Scope]; subst.
        intros z Z. apply inventory_in. apply in_or_app. right. apply in_flat_map. exists b.
        split; [exact (proj1 (find_block_in _ _ _ F))|]. apply in_or_app. right. apply in_flat_map.
        exists i. split; [exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K)))|exact Z]. }
      destruct Kind as [->|[q ->]]; rewrite ?call_defs, ?raw_call_defs in Next.
      all: destruct Result as [(ys & Packet)|(ys & -> & Accept)];
        [destruct (SelectTyped.import_form _ _ (site_result site) _ _ _ _ _ V M Defs B Pr Packet Bind) as [After Present]
        |destruct (returned_form _ _ (site_result site) _ _ _ _ V M Defs B Pr Accept Bind) as [After Present]];
        exact (conj M (conj After (ex_intro _ _ (conj Next Present)))).
    + split; [|intros q I; exact (Marked.transport _ _ _ _ _ Later (Roots q I))].
      destruct Safe as (((G & _) & (Old & _) & Stack) & Points). split; [|exact Points]. split.
      * split; [intros q I; exact (Marked.transport _ _ _ _ _ Later (G q I))|]. split; [exact Aux|contradiction].
      * split.
        -- split; [|exact I]. exact (Marked.clean_returned _ _ _ _ _ _ _ (Marked.safe_later _ _ _ _ _ Later Old) Good Bind).
        -- eapply Forall_impl; [|exact Stack]. intros [fr pd] S. exact (Marked.safe_later _ _ _ _ _ Later S).
Qed.

Lemma packet_out ge site o t ys : result_packet (site_result site) o ys ->
  Marked.sources_ok mark ge ys t -> Marked.good_out mark t o.
Proof.
  intros Packet (_ & _ & Args). assert (All : Forall (Marked.clean mark t) ys).
  { apply Forall_forall. intros [n|q|a b] Member; [exact I|now apply Args|exact I]. }
  destruct (site_result site),o; try contradiction; try exact I;
    destruct Packet as [-> _]; [now inversion All|exact All].
Qed.

Lemma run extra ge first last : exposed ge p -> valid (ge_module ge) = Some true ->
  ge_free ge = free_res -> canonical_environment ge -> open_reachable (E_roots extra) ge first last ->
  state extra ge first -> state extra ge last.
Proof.
  intros E V Free Env Run. induction Run as [c d Step|c|c u d L IH R J]; [|auto|auto].
  intros Start. pose proof Start as (Mem & Form & Safe & Roots).
  destruct Step as [c d S|c site xs o t e Site X Effect Bind].
  - exact (core_at _ _ _ _ (present_table _ _ _ E (proj1 (proj1 Safe))) V Free Env Start S).
  - pose proof (Marked.site_sources _ _ _ _ _ _ V Form (proj1 Safe) Site X) as Good.
    destruct (returned _ _ _ _ _ _ _ E Good Roots Effect) as (Later & ys & Packet & After).
    destruct Effect as (bs & u & src & wr & rel & zs & _ & _ & _ & _ & Bytes & _).
    exact (resume _ _ _ _ _ _ _ V Start Site Bind Later Bytes (proj1 (proj2 After))
      (packet_out _ site _ _ _ Packet After) (or_introl (ex_intro _ ys Packet))).
Qed.

(** The existing entry policy asks aliases to agree on their permission.
    The global binding fixes that permission for this particular table. *)
Lemma entry extra ge call fr fuel : exposed ge p -> InitialCaps.initially ge call ->
  PrivateHeap.registered extra (SelectTerms.call_memory call) ->
  call_frame (SelectTerms.call_function call) (SelectTerms.call_arguments call) = Some fr ->
  canonical_memory (SelectTerms.call_memory call) ->
  state_form (ge_module ge) (mkConfig fr [] (SelectTerms.call_memory call) fuel) ->
  state extra ge (mkConfig fr [] (SelectTerms.call_memory call) fuel).
Proof.
  intros E [S [flag Flags]] Roots Frame Mem Form.
  pose proof (proj1 Flags _ E) as Read. change (flag (global_id p) = true) in Read.
  assert (Move : forall k c, Marked.registered_cap (Flavours.policy true flag)
    (SelectTerms.call_memory call) k c -> Marked.registered_cap mark (SelectTerms.call_memory call) k c).
  { intros k c. destruct c; try exact (fun x => x); intros (r & F & K & Flag);
      exists r; split; [exact F| |exact F|]; split; [exact K| |exact K|]; intro Eq; subst; auto.
    specialize (Flag eq_refl). congruence. }
  destruct (proj2 (Flavours.split_sources true flag _ _ _) (conj S (fun _ => Flags))) as (G & Aux & Args).
  split; [exact Mem|]. split; [exact Form|]. split.
  - split; [|constructor]. split.
    + split; [intros q I; apply Move; now apply G|]. split; [intro a; exact (Move _ _ (Aux a))|contradiction].
    + split; [|constructor]. assert (All : Forall (Marked.clean mark (SelectTerms.call_memory call)) (SelectTerms.call_arguments call)).
      { apply Forall_forall. intros [n|q|a b] I; [exact Logic.I|exact (Move _ _ (Args q I))|exact Logic.I]. }
      exact (Marked.clean_packet _ _ _ _ _ _ All All Frame).
  - apply private; [exact Roots|]. destruct (G _ E) as (r & F & K & _). exists r. auto.
Qed.

(** Class A holds checked addresses, including addresses of stack
    objects. The ordinary pointer invariant deliberately omits them.
    Only stores and compare-and-swap use them as write destinations. *)
Definition addresses ge c := forall l i rest j, fr_at (c_frame c) = Exec l (i::rest) j ->
  match i with
  | RawStore _ _ _ _ | RawStorePointer _ _ _ _ | Let _ _ (RawCas _ _) _ => guarded p ge (c_frame c) i
  | _ => True end.

Lemma writers extra ge c : valid (ge_module ge) = Some true -> state extra ge c ->
  addresses ge c -> guard p ge c.
Proof.
  intros V (_ & (_ & M & _ & D & R & _) & ((_ & (Env & _) & _) & _) & _) Addr l i rest j At.
  specialize (Addr l i rest j At). rewrite At in R.
  inversion R as [| |b z ins F Reach K Bound Scope]; subst.
  pose proof (proj1 (proj2 (block_checks _ _ _ V M (proj1 (find_block_in _ _ _ F))))) as U.
  apply forallb_forall with (x:=i) in U; [|exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K)))].
  destruct i; try exact Addr. intros cs xs C X.
  destruct (let_checks _ _ _ _ _ _ _ U C) as [_ [(_ & -> & _)|Uses]]; [exact I|].
  pose proof (Marked.clean_operands mark _ _ _ _ _ cs args xs V M Env Uses X) as Args.
  destruct o; try exact (Addr cs xs C X); try exact I.
  all: destruct k; try discriminate C; injection C as <-;
    inversion Args as [|h x tail ys Head Rest]; subst; destruct x as [|q|]; try exact I;
    exact (denied _ _ _ (Head ltac:(discriminate))).
Qed.

Definition atomic extra ge first last := forall c site xs o t e,
  open_reachable (E_roots extra) ge first c ->
  open_reachable (E_roots extra) ge (resume_external c site e t) last ->
  open_site ge c site -> map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs ->
  E_roots extra ge site xs (c_mem c) o t -> returned_env (site_result site) o (fr_env (c_frame c)) = Some e ->
  forall x, cell (c_mem c) p x -> x mod 8 = 0 -> atomic_address t x = atomic_address (c_mem c) x.

Theorem protect extra ge first last : exposed ge p -> valid (ge_module ge) = Some true ->
  ge_free ge = free_res -> canonical_environment ge -> state extra ge first ->
  (forall c d, open_reachable (E_roots extra) ge first c -> step_rel ge c d ->
    open_reachable (E_roots extra) ge d last -> addresses ge c) ->
  atomic extra ge first last -> protected p extra ge first last.
Proof.
  intros E V Free Env Start Addr Atomic c d Before After.
  pose proof (run _ _ _ _ E V Free Env Before Start) as S. split.
  - intro Step. exact (writers _ _ _ V S (Addr _ _ Before Step After)).
  - intros site xs o t e Site Args Effect Bind Eq. subst d. split.
    + destruct S as (_ & Form & [Safe _] & Roots). intro Offered.
      pose proof (Marked.site_sources _ _ _ _ _ _ V Form Safe Site Args) as Good.
      exact (denied _ _ _ (offered _ _ _ _ _ Good Roots Offered) eq_refl).
    + exact (Atomic _ _ _ _ _ _ Before After Site Args Effect Bind).
Qed.
End Table.

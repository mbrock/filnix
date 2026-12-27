(** The allocator can turn a pointer calculation, its [[check]] and
    an access into one instruction of the allocation plan. We
    compare all three IR steps with the emitted code. The IR binds
    an intermediate pointer and a proof. The machine needs a home
    for neither binding. A copy keeps the original address.
    Addition and subtraction can use a constant or a live integer
    in a register or frame slot. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Flight Amd64Access Amd64Fused
  Amd64Flow Amd64RawLoad Amd64RawStore Amd64IR Amd64Pair Amd64Covering Amd64IntegerPair
  Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedLoad Amd64AllocatedStore
  Amd64Shadow Amd64PointerLoad Amd64ReusedCheck Amd64PointerSpan
  Amd64AllocatedPointerLoad Amd64FlightAdd Amd64FlightIndex Amd64FlightSub.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Selecting the instruction

    Fusion leaves the pointer calculation in place and combines the
    next two instructions. The allocator then consumes the calculation
    as well if the result has only one use and the access makes
    no calls. *)

Definition select_flight reads i single before after flight test raw rest :=
  match Fuse.fused_step single before flight (test :: raw :: rest),
        Fuse.fused_step single after test (raw :: rest) with
  | Some (f,false), Some (g,true) =>
      try_fuse_flight reads i (PInst f) (i+1) (PInst g)
  | _, _ => None
  end.

Definition single_flight_use reads d :=
  name_reads d reads = 1 /\ name_eqb d FrameSlots.va_snapshot = false.

Definition flight_test d q n rights al := aligned_test d q d None n rights al.

Lemma select_form_flight reads i single before after p d form q n rights al raw ac rest :
  single_flight_use reads d -> supported_check n al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp d)) = Some ac ->
  Fuse.access_offset ac = 0 -> access_place ac = AtValue (Tmp d) ->
  access_call ac = RCallNone ->
  select_flight reads i single before after (form_flight p d form)
    (flight_test d q n rights al) raw rest =
    Some (EFlightFused i (i+1) d (form_op form) (form_args p form) (LowerOf (Tmp p))
          (mkKind n (rights_write rights) al) ac).
Proof.
  intros [Once Plain] N Access Zero Place Call.
  unfold select_flight, flight_test. rewrite select_check,
    (fuse_check_access None d q d n rights al raw ac rest N Access Zero).
  cbn [Fuse.fused_step Fuse.reusable Fuse.fused_inst Fuse.not_emitted form_flight
       aligned_check try_fuse_flight].
  rewrite Place, Call, Once, Plain. unfold name_eqb. now rewrite term_eqb_refl.
Qed.

Lemma select_offset_flight reads i single before after p d offset q n rights al raw ac rest :
  single_flight_use reads d -> supported_check n al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp d)) = Some ac ->
  Fuse.access_offset ac = 0 -> access_place ac = AtValue (Tmp d) ->
  access_call ac = RCallNone ->
  select_flight reads i single before after (offset_flight p d offset)
    (flight_test d q n rights al) raw rest =
    Some (EFlightFused i (i+1) d Add (offset_args p offset) (LowerOf (Tmp p))
          (mkKind n (rights_write rights) al) ac).
Proof.
  exact (select_form_flight reads i single before after p d (AddOffset offset)
           q n rights al raw ac rest).
Qed.

Lemma select_flight_add reads i single before after p d delta q n rights al raw ac rest :
  single_flight_use reads d -> supported_check n al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp d)) = Some ac ->
  Fuse.access_offset ac = 0 -> access_place ac = AtValue (Tmp d) ->
  access_call ac = RCallNone ->
  select_flight reads i single before after (flight_add p d delta)
    (flight_test d q n rights al) raw rest =
    Some (EFlightFused i (i+1) d Add (flight_add_args p delta) (LowerOf (Tmp p))
          (mkKind n (rights_write rights) al) ac).
Proof. apply select_offset_flight. Qed.

Definition three_steps ge start :=
  match Semantics.step ge start with
  | Semantics.Next middle => two_steps ge middle
  | result => result
  end.

Definition flight_agrees ge cfg b rest j e m flight test raw rt hs rc reads i s
    verdict failure e' m' post :=
  forall single before after,
    agree verdict (three_steps ge (at_code cfg b (flight :: test :: raw :: rest) j e m))
      (match select_flight reads i single before after flight test raw rest with
       | Some ei => run_flow rt hs (reinst_lines rc b ei) s
       | None => None
       end)
      s failure (at_code cfg b rest j e' m') post.

(** The address calculation preserves every byte and every
    allocated register. This matters on the failure path, where
    the IR stops at the check and the machine skips the access. *)
Local Lemma agree_after_calculation rt hs prefix lines s u verdict ir failure next post :
  run_flow rt hs prefix s = Some (None,u,[]) ->
  bytes u = bytes s -> scratch_only s u ->
  agree verdict ir (run_flow rt (advance hs prefix) lines u) u failure next post ->
  agree verdict ir (run_flow rt hs (prefix ++ lines) s) s failure next post.
Proof.
  intros Run Bytes Keep. destruct verdict as [[[]|why|why]|]; cbn [agree]; try trivial.
  - intros [IR [t [trace [Go Result]]]]. split; [exact IR|].
    exists t, trace. split; [|exact Result].
    exact (flow_continue rt hs prefix lines s u t [] trace None Run Go).
  - intros [IR [t [Go [B S]]]]. split; [exact IR|].
    exists t. split.
    + exact (flow_continue rt hs prefix lines s u t [] [] (Some failure) Run Go).
    + split; [congruence|]. exact (scratch_trans _ _ _ Keep S).
Qed.

(** ## Running the selected instruction

    The computed address feeds the ordinary full check. The
    original pointer still supplies the lower bound. On success
    the raw instruction can use both words in registers. *)

Definition form_flags hs rc p form n rights al :=
  advance (advance hs (rflight_addr_into rc (form_op form) (form_args p form) None "rax"))
    (flight_check rc p n rights al).

Lemma flight_form_pair ge cfg b rest j e m p d form delta q raw ac rt hs rc reads i s
    a base c z n rights al out m' (post : machine -> calls -> Prop) :
  let cx := rc_cx rc in
  let addr := raw_address a (form_delta form delta) in
  let e1 := put d (WPtr (mkPtr addr c)) e in
  let e2 := put q (WPtr (mkPtr addr c)) e1 in
  let lines := rraw_access rc b (decimal (i+1)) ac in
  single_flight_use reads d -> supported_check n al -> Z.of_nat (size_bytes z) <= n ->
  lookup p e = Some (WPtr (mkPtr a c)) -> flight_offset rc s e (form_offset form) delta ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m addr n base c None ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp d)) = Some ac ->
  Fuse.access_offset ac = 0 -> access_place ac = AtValue (Tmp d) ->
  access_call ac = RCallNone ->
  avoids (failure_label_aligned cx n rights al) lines = true ->
  (access_res m addr c n rights al = Some ok ->
    Semantics.step ge (at_code cfg b (raw :: rest) j e2 m) =
      Semantics.Next (at_code cfg b rest j out m') /\
    forall u, scratch_only s u -> bytes u = bytes s -> get_reg S64 RAX u = addr ->
      get_reg S64 RCX u = base -> ready cx u m addr z ->
      exists t trace, run_flow rt (form_flags hs rc p form n rights al) lines u =
        Some (None,t,trace) /\ post t trace) ->
  flight_agrees ge cfg b rest j e m (form_flight p d form) (flight_test d q n rights al)
    raw rt hs rc reads i s (access_res m addr c n rights al)
    (failure_label_aligned cx n rights al) out m' post.
Proof.
  intros cx addr e1 e2 lines Once N Size Env [Value Index] L E F [Ptr Root] Obj
    Access Zero Place Call Skip Good single before after.
  rewrite (select_form_flight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Once N Access Zero Place Call).
  unfold three_steps. rewrite (form_step _ _ _ _ _ _ _ _ _ _ _ _ _ Env Value).
  set (code := rflight_addr_into rc (form_op form) (form_args p form) None "rax").
  destruct (flight_form_address rt hs rc s p a form delta L E F Ptr Index)
    as [mid [Run [A [B Keep]]]]. fold addr in A.
  cbn [reinst_lines]. rewrite (app_assoc (rlower_load rc (Tmp p) "rcx")).
  refine (agree_after_calculation rt hs code _ s mid _ _ _ _ _ Run B Keep _).
  assert (Input : test_inputs e1 d d None addr c).
  { split; [|exact I]. unfold e1. rewrite lookup_put_name.
    unfold name_eqb. now rewrite term_eqb_refl. }
  refine (covering_pair_after_selection ge cfg b rest j e1 m d q d None raw rt
    (advance hs code) cx mid (flight_check rc p n rights al) lines addr base c z n rights al
    out m' post N Size Input (flight_add_exact a (form_delta form delta)) I
    (flight_checked_span rc _ s mid m p addr base c n rights al N L E F Root Obj Keep B A)
    (avoids_flight_check _ _ _ _ _ _ N) Skip _).
  intro Pass. destruct (Good Pass) as [IR Go]. split; [exact IR|].
  intros u Other Bytes. exact (Go u (scratch_trans _ _ _ Keep Other) (eq_trans Bytes B)).
Qed.

(** ## Reading and writing integers

    A register or frame slot can hold the destination of a
    successful load. A store can also use an immediate source.
    On a failed check the code does not touch either operand. *)

Theorem flight_form_load_correct ge cfg b rest j e m p d form delta q dst rt hs rc reads i s
    a base c live l t k z n rights al :
  let cx := rc_cx rc in
  let size := Z.of_nat (size_bytes z) in
  let addr := raw_address a (form_delta form delta) in
  let ptr := WPtr (mkPtr addr c) in
  let e' := put q ptr (put d ptr e) in
  let val := loaded_integer t k (load_bytes m addr size) in
  single_flight_use reads d -> integer_load t k = Some z ->
  supported_check n al -> size <= n -> Validate.rights_allow rights Read = true ->
  lookup p e = Some (WPtr (mkPtr a c)) -> flight_offset rc s e (form_offset form) delta ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m addr n base c None ->
  (access_res m addr c n rights al = Some ok ->
    allocated_represents rc live e s /\ key_pm_loc rc (KTmp dst) = Some l) ->
  flight_agrees ge cfg b rest j e m (form_flight p d form) (flight_test d q n rights al)
    (Let dst k (RawLoad t 0) [Tmp q]) rt hs rc reads i s
    (access_res m addr c n rights al) (failure_label_aligned cx n rights al)
    (put dst (WInt val) e') m
    (fun u trace => trace = [] /\ home_written rc s u dst l val /\ mapped u = mapped s /\
       allocated_represents rc (allocated_after rc live dst) (put dst (WInt val) e') u /\
       forall g, g <> RAX -> g <> RCX -> g <> RDX -> outside_register g l -> regs u g = regs s g).
Proof.
  intros cx size addr ptr e' val Once Width N Size Allow Env Index L E F Ptr Obj Valid.
  refine (flight_form_pair ge cfg b rest j e m p d form delta q _
    (ALoad dst k t 0 (AtValue (Tmp d))) rt hs rc reads i s a base c z n rights al
    _ _ _ Once N Size Env Index L E F Ptr Obj _ eq_refl eq_refl eq_refl _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. destruct k; reflexivity.
  - exact (avoids_allocated_load _ _ _ _ _ _ Width).
  - intro Access. destruct (Valid Access) as [Rep D].
    pose proof (integer_access_ok _ _ _ _ _ _ _ _ Size Allow Access) as Pass.
    split.
    + apply load_integer_step; [exact (flight_add_exact a (form_delta form delta))|].
      exact (integer_load_ok _ _ _ _ _ _ Width Pass).
    + intros u S B A _ [Acc [_ Data]].
      assert (Placed : frame_placed cx u).
      { eapply frame_placed_preserved; [exact F| |exact (proj1 S)].
        apply (proj2 S); discriminate. }
      rewrite <- A in Acc.
      destruct (allocated_raw_load rc (form_flags hs rc p form n rights al)
                  dst t k z l u Width L E Placed D Acc)
        as [v [Run [Home [Map Other]]]].
      rewrite A, Data in Home.
      pose proof (home_written_after_prefix _ _ _ _ _ _ _ S B Home) as Write.
      exists v, []. split; [now apply checked_flow|]. split; [reflexivity|].
      split; [exact Write|]. split; [now rewrite Map, (proj1 S)|]. split.
      * eapply home_written_represents; [exact L|exact Write|].
        now apply allocated_represents_checked, allocated_represents_checked.
      * intros. now rewrite Other, (proj2 S) by assumption.
Qed.

Theorem flight_form_store_correct ge cfg b rest j e m p d form delta q v rt hs rc reads i s
    a base c live w k z val n rights al :
  let cx := rc_cx rc in
  let size := Z.of_nat (size_bytes z) in
  let addr := raw_address a (form_delta form delta) in
  let ptr := WPtr (mkPtr addr c) in
  let e' := put q ptr (put d ptr e) in
  let m' := store_bytes m addr size val in
  single_flight_use reads d ->
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  supported_check n al -> size <= n -> Validate.rights_allow rights Write = true ->
  lookup p e = Some (WPtr (mkPtr a c)) -> flight_offset rc s e (form_offset form) delta ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m addr n base c None ->
  (access_res m addr c n rights al = Some ok ->
    allocated_represents rc live e s /\ operand_live live v /\
    value_x ge e' k v = Some (WInt val)) ->
  flight_agrees ge cfg b rest j e m (form_flight p d form) (flight_test d q n rights al)
    (RawStore w 0 v (Tmp q)) rt hs rc reads i s
    (access_res m addr c n rights al) (failure_label_aligned cx n rights al) e' m'
    (fun u trace => trace = [] /\ scratch_only s u /\ allocated_represents rc live e' u /\
       (forall x, bytes u x = write_at z (bytes s) addr val x) /\
       (forall x, bytes s x = m_bytes m x -> bytes u x = m_bytes m' x)).
Proof.
  intros cx size addr ptr e' m' Once Width K N Size Allow Env Index L E F Ptr Obj Valid.
  refine (flight_form_pair ge cfg b rest j e m p d form delta q _
    (AStore w 0 v (AtValue (Tmp d))) rt hs rc reads i s a base c z n rights al
    _ _ _ Once N Size Env Index L E F Ptr Obj _ eq_refl eq_refl eq_refl _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. now rewrite term_eqb_refl.
  - exact (avoids_allocated_store _ _ _ _ _ Width).
  - intro Access. destruct (Valid Access) as [Rep [Live V]].
    pose proof (integer_access_ok _ _ _ _ _ _ _ _ Size Allow Access) as Pass.
    split.
    + exact (store_integer_step ge cfg b rest j (put d ptr e) m q addr c w k v val m'
               (flight_add_exact a (form_delta form delta)) K
               (integer_store_result _ _ _ _ _ val _ Width Pass) V).
    + intros u S B A _ [Acc [Apart _]].
      assert (Placed : frame_placed cx u).
      { eapply frame_placed_preserved; [exact F| |exact (proj1 S)].
        apply (proj2 S); discriminate. }
      assert (Frame : allocated_represents rc live e' u).
      { apply allocated_represents_checked, allocated_represents_checked.
        exact (allocated_prefix_preserves _ _ _ _ _ L S B Rep). }
      rewrite <- A in Acc, Apart.
      destruct (allocated_raw_store rt (form_flags hs rc p form n rights al)
                  rc ge live e' w z k v val u Width K L E Placed Frame Live V Acc Apart)
        as [t [Run [Bytes [Map [Other New]]]]].
      rewrite A, B in Bytes.
      exists t, []. split; [exact Run|]. split; [reflexivity|]. split.
      * eapply scratch_after; [exact S|exact Map|]. intros. now apply Other.
      * split; [exact New|]. split; [exact Bytes|]. now apply store_agreement.
Qed.

(** ## Loading a pointer

    The ordinary pointer load reads the primary word and looks
    up its [[capability]] in [[aux]]. The lookup uses the new
    address and the original lower bound. This protocol makes
    no calls, so it can also follow the calculation directly. *)

Theorem flight_form_pointer_load_correct ge cfg b rest j e m p d form delta q dst rt hs rc reads i s
    a base c l root symbols n rights al :
  let cx := rc_cx rc in
  let addr := raw_address a (form_delta form delta) in
  let ptr := WPtr (mkPtr addr c) in
  let e' := put q ptr (put d ptr e) in
  single_flight_use reads d ->
  supported_check n al -> covers_operand Validate.XPtr Read n rights al ->
  lookup p e = Some (WPtr (mkPtr a c)) -> flight_offset rc s e (form_offset form) delta ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m addr n base c None ->
  (access_res m addr c n rights al = Some ok ->
    pointer_destination rc dst l root /\
    shadow_at s base addr (native_lower symbols (aux_at m addr))) ->
  flight_agrees ge cfg b rest j e m (form_flight p d form) (flight_test d q n rights al)
    (Let dst P (RawLoadPointer 0 load_effects) [Tmp q]) rt hs rc reads i s
    (access_res m addr c n rights al) (failure_label_aligned cx n rights al)
    (put dst (WPtr (loaded_ptr m addr)) e') m
    (fun t trace => trace = [] /\
      allocated_load_result rc s t dst l root (load_bytes m addr 8)
        (native_lower symbols (aux_at m addr))).
Proof.
  intros cx addr ptr e' Once N Cover Env Index L E F Ptr Heap Valid.
  refine (flight_form_pair ge cfg b rest j e m p d form delta q _
    (ALoadPointer dst 0 load_effects (AtValue (Tmp d))) rt hs rc reads i s a base c S64 n rights al
    _ _ _ Once N (proj1 Cover) Env Index L E F Ptr Heap _ eq_refl eq_refl eq_refl _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity.
  - now apply avoids_allocated_pointer_load.
  - intro Access. destruct (Valid Access) as [Dest Shadow].
    destruct (pointer_in_span _ _ _ _ _ _ _ _ _ _ _ Cover Heap Access)
      as [Pass [_ Range]]. split.
    + exact (load_pointer_step ge cfg b rest j (put d ptr e) m q addr c dst load_effects
               (loaded_ptr m addr) (flight_add_exact a (form_delta form delta)) Pass eq_refl).
    + intros u Keep B A C Ready.
      destruct (allocated_raw_pointer_load rt (form_flags hs rc p form n rights al)
        rc b (decimal (i+1)) s u m d addr base dst l root symbols
        L E F Dest Range Shadow Keep B A C Ready) as [t [Run Result]].
      exists t, []. exact (conj Run (conj eq_refl Result)).
Qed.

(** The addition rules specialize the same three steps to a
    positive sign on the offset, which may itself be negative. *)
Definition flight_flags hs rc p offset := form_flags hs rc p (AddOffset offset).

Definition flight_pair ge cfg b rest j e m p d offset :=
  flight_form_pair ge cfg b rest j e m p d (AddOffset offset).

Definition flight_add_load_correct ge cfg b rest j e m p d offset :=
  flight_form_load_correct ge cfg b rest j e m p d (AddOffset offset).

Definition flight_add_store_correct ge cfg b rest j e m p d offset :=
  flight_form_store_correct ge cfg b rest j e m p d (AddOffset offset).

Definition flight_add_pointer_load_correct ge cfg b rest j e m p d offset :=
  flight_form_pointer_load_correct ge cfg b rest j e m p d (AddOffset offset).

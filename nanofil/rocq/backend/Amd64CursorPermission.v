(** A [[raw-access|raw access]] may name a [[proof]] from an earlier
    block. We recover the fact that the [[validator]] selected at
    this instruction. We ask which ranges of the original pointer
    must still pass their checks when the machine reloads it. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Ops Semantics
  Runtime Identity Validate Coverage Walk Sites Evidence Chain Invariant.
From Backend Require Import Amd64ReusePosition Amd64ReuseCursor Amd64ReusedEvidence
  Amd64StaticUses.
Import ListNotations.
Local Open Scope Z_scope.

(** ## A small witness at one position

    The [[live-fact|live fact]] gives the original pointer, the
    endpoints of its check, the rights and the alignment. When
    the fact covers only part of the access, the validator can
    use the hull of several spans around the same pointer. We
    keep one witness for each test that the hull needs. *)

Definition cursor_span := (Z * Z * rights)%type.

Definition pick_span test (spans : list cursor_span) :=
  match find test spans with Some s => [s] | None => [] end.

Definition hull_spans off n need spans :=
  pick_span (fun '(lo,_,_) => lo <=? off) spans ++
  pick_span (fun '(_,hi,_) => off + n <=? hi) spans ++
  match need with
  | Read => []
  | Write => pick_span (fun '(_,_,r) => rights_eqb r Write) spans
  end.

(** The validator uses the alignment of the named check in
    both cases. A single covering check needs no extra span. *)
Definition cursor_ranges raw q x off need fa live once :=
  if covered_access raw q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) then Some []
  else if hull_covered raw q (f_p fa) (f_lo fa) (f_al fa) live once then
    Some (hull_spans off (fst (access_size_align x)) need
      (translated_spans (f_p fa) live once))
  else None.

(** We take the proof name and displacement from the actual
    instruction. A check paired with its next access follows
    a different rule, so it has no witness here. *)
Definition cursor_witness md f b k :=
  match skipn k (b_insts b), position_facts md f b k with
  | raw :: _, Some (live,None) =>
      match raw_access raw with
      | Some (q,x,off,need) =>
          match fact_of q live with
          | Some fa => option_map (fun extra => (fa,extra))
              (cursor_ranges raw q x off need fa live (s_once (fn_src md f)))
          | None => None
          end
      | None => None
      end
  | _, _ => None
  end.

Local Lemma pick_bound test spans : (length (pick_span test spans) <= 1)%nat.
Proof. unfold pick_span. destruct (find _ _); cbn; lia. Qed.

Theorem cursor_small md f b k fa extra :
  cursor_witness md f b k = Some (fa,extra) ->
  (length extra <= 3)%nat.
Proof.
  unfold cursor_witness.
  destruct (skipn _ _) as [|raw rest]; [discriminate|].
  destruct (position_facts _ _ _ _) as [[live [test|]]|]; try discriminate.
  destruct (raw_access raw) as [[[[q x] off] need]|]; [|discriminate].
  destruct (fact_of q live) as [fact|]; [|discriminate].
  unfold cursor_ranges. destruct (covered_access _ _ _ _ _ _).
  - intro H. injection H as _ <-. cbn. lia.
  - destruct (hull_covered _ _ _ _ _ _ _); [|discriminate].
    intro H. injection H as _ <-. unfold hull_spans.
    rewrite !length_app. change 3%nat with (1 + (1 + 1))%nat.
    apply Nat.add_le_mono; [apply pick_bound|].
    apply Nat.add_le_mono; [apply pick_bound|].
    destruct need; [cbn; lia|apply pick_bound].
Qed.

(** The scan at the selected instruction fixes the pointer.
    Unrelated facts can affect the search for hull witnesses
    but cannot change the name of the selected proof. *)
Lemma cursor_selected md f b k raw rest q x off need fa extra :
  skipn k (b_insts b) = raw :: rest ->
  raw_access raw = Some (q,x,off,need) ->
  cursor_witness md f b k = Some (fa,extra) <->
  exists live, position_facts md f b k = Some (live,None) /\
    fact_of q live = Some fa /\
    cursor_ranges raw q x off need fa live (s_once (fn_src md f)) = Some extra.
Proof.
  intros Here Raw. unfold cursor_witness. rewrite Here.
  split.
  - destruct (position_facts _ _ _ _) as [[live [test|]]|]; try discriminate.
    rewrite Raw. destruct (fact_of q live) as [fact|] eqn:Fact; [|discriminate].
    destruct (cursor_ranges _ _ _ _ _ _ _ _) eqn:Ranges; [|discriminate].
    intro Eq. injection Eq as <- <-. exists live. auto.
  - intros (live & At & Fact & Ranges). now rewrite At, Raw, Fact, Ranges.
Qed.

(** Every validated standalone access has a witness. This step
    reads only the module, block and instruction index. *)
Theorem validated_cursor md f b k raw rest q x off need :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  pending_check (b_insts b) k = None ->
  raw_access raw = Some (q,x,off,need) ->
  exists fa extra, cursor_witness md f b k = Some (fa,extra).
Proof.
  intros Valid Fn Block Here Pending Raw.
  pose proof (raw_position_checked _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Raw) as Md.
  destruct (validated_position _ _ _ _ _ _ Md Fn Block Here)
    as (entry & live & out & _ & At & _ & _ & _ & Walk).
  rewrite Pending in At, Walk. cbn [step_tail] in Walk.
  destruct (walks_cons _ _ _ _ _ Walk) as (tail & after & Step & _).
  rewrite checked_inst_rest_generic in Step by exact (raw_access_not_special _ _ Raw).
  destruct (generic_rest_shape _ _ _ _ _ _ Step) as [_ [_ Lookup]].
  destruct (Lookup _ _ _ _ Raw) as (fa & Fact & Covers).
  assert (SomeRanges : exists extra,
    cursor_ranges raw q x off need fa live (s_once (fn_src md f)) = Some extra).
  { unfold cursor_ranges. destruct (covered_access _ _ _ _ _ _); [eauto|].
    destruct Covers as [Bad|Hull]; [discriminate|]. rewrite Hull. eauto. }
  destruct SomeRanges as (extra & Ranges).
  exists fa,extra. eapply cursor_selected; [exact Here|exact Raw|].
  exists live. exact (conj At (conj Fact Ranges)).
Qed.

(** ## Testing the witness on a pointer

    The [[capability]] identifies an object in the current IR
    memory. We test the original span at its original alignment.
    Only the endpoints and rights of a supporting span matter,
    so that test uses byte alignment. *)

Definition cursor_test m pp lo hi r al :=
  match access_res m (raw_address (ptr_addr pp) lo) (ptr_cap pp) (hi-lo) r al with
  | Some ok => true
  | _ => false
  end.

Definition cursor_tests m pp (s : cursor_span) :=
  let '(lo,hi,r) := s in cursor_test m pp lo hi r 1.

Definition cursor_accepts m pp fa extra :=
  cursor_test m pp (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) &&
  forallb (cursor_tests m pp) extra.

Lemma cursor_test_ok m pp lo hi r al :
  cursor_test m pp lo hi r al = true <-> check_passes m pp lo hi r al.
Proof.
  unfold cursor_test, check_passes.
  destruct (access_res _ _ _ _ _ _) as [[[]|why|why]|]; intuition discriminate.
Qed.

Local Lemma picked_span m pp test spans :
  existsb test spans = true ->
  forallb (cursor_tests m pp) (pick_span test spans) = true ->
  exists lo hi r, In (lo,hi,r) spans /\ test (lo,hi,r) = true /\
    check_passes m pp lo hi r 1.
Proof.
  intros Present. unfold pick_span.
  destruct (find test spans) as [[[lo hi] r]|] eqn:Found.
  - apply find_some in Found as [Member Test]. cbn [forallb cursor_tests].
    rewrite andb_true_r, cursor_test_ok. intro Pass. exists lo,hi,r. auto.
  - apply existsb_exists in Present as (s & Member & H).
    rewrite (find_none _ _ Found s Member) in H. discriminate.
Qed.

(** Offsets can wrap when the machine adds them to the
    pointer. The hull rule bounds the distance between its
    witnesses so that the two endpoints have a common order. *)
Local Lemma inside_distance p live once lo hi r :
  In (lo,hi,r) (translated_spans p live once) ->
  -2 ^ 62 <= hi /\ lo <= 2 ^ 62.
Proof.
  intros Member. apply in_flat_map in Member as (fa & _ & Found).
  destruct (pointer_distance once (f_p fa) p) as [d|]; [|contradiction].
  cbv zeta in Found.
  destruct (near_offset d && near_offset (f_lo fa + d) && near_offset (f_hi fa + d))
    eqn:Near; [|contradiction].
  destruct Found as [Same|[]]. injection Same as <- <- <-.
  unfold near_offset in Near. rewrite !andb_true_iff, !Z.leb_le in Near. tauto.
Qed.

Local Lemma hull_accepts m pp raw q x off need fa live once :
  objects_fit (m_regions m) ->
  raw_access raw = Some (q,x,off,need) ->
  hull_covered raw q (f_p fa) (f_lo fa) (f_al fa) live once = true ->
  cursor_accepts m pp fa (hull_spans off (fst (access_size_align x)) need
    (translated_spans (f_p fa) live once)) = true ->
  access_res m (raw_address (ptr_addr pp) off) (ptr_cap pp)
    (fst (access_size_align x)) need (snd (access_size_align x)) = Some ok.
Proof.
  intros Fit Raw Hull Accepted.
  unfold hull_covered in Hull. rewrite Raw in Hull.
  pose proof (access_size_align_pos x) as [Size Align].
  pose proof (access_align_divides x) as Div.
  destruct (access_size_align x) as [n aa]. cbn in Size, Align, Div |- *.
  cbv zeta in Hull. fold (translated_spans (f_p fa) live once) in Hull.
  repeat rewrite andb_true_iff in Hull.
  destruct Hull as [[[[[[[_ Al] Delta] _] _] Below] Above] Writeable].
  apply Z.eqb_eq in Al, Delta.
  unfold cursor_accepts, hull_spans in Accepted.
  rewrite !forallb_app, !andb_true_iff, cursor_test_ok in Accepted.
  destruct Accepted as [Pass [Low [High W]]].
  destruct (picked_span _ _ _ _ Below Low) as (l1 & h1 & r1 & In1 & Left & L).
  destruct (picked_span _ _ _ _ Above High) as (l2 & h2 & r2 & In2 & Right & H).
  apply Z.leb_le in Left, Right.
  destruct (inside_distance _ _ _ _ _ _ In1) as [Near1 _].
  destruct (inside_distance _ _ _ _ _ _ In2) as [_ Near2].
  refine (cap_access_hull _ _ _ l1 (h1-l1) r1 1 l2 (h2-l2) r2 1 off n need aa
    Fit L H _ Near2 Left _ Size _ _); [lia|lia| |].
  - unfold check_passes, access_res in Pass. apply cap_access_aligned in Pass.
    unfold raw_address in Pass |- *.
    rewrite (Z.mod_mod_divide _ _ _ Div).
    replace (ptr_addr pp + off) with ((ptr_addr pp + f_lo fa) + (off - f_lo fa)) by lia.
    apply aligned_add; [exact Align| |exact Delta].
    rewrite <- (Z.mod_mod_divide _ _ _ Div).
    exact (aligned_divisor _ _ _ Align Pass Al).
  - destruct need; [now left|right].
    destruct (picked_span _ _ _ _ Writeable W) as (l3 & h3 & r3 & _ & Write3 & Check3).
    destruct r3; [discriminate|].
    exists (raw_address (ptr_addr pp) l3), (h3-l3), 1. exact Check3.
Qed.

(** ## The object named by the pointer

    The arithmetic lemmas assume that objects fit in the
    allocator's address space. Each of our tests looks up a
    single [[region]]. We can therefore discard every other
    region before using those lemmas. *)

Definition cursor_regions m c :=
  match c with
  | Obj base | Ro base =>
      match object_region base (m_regions m) with
      | Some reg => [reg]
      | None => []
      end
  | _ => []
  end.

Local Definition focused m c :=
  mkMem (m_bytes m) (cursor_regions m c) (m_aux m) (atomic_address m).

Lemma cursor_fits m base reg c :
  (c = Obj base \/ c = Ro base) ->
  object_region base (m_regions m) = Some reg ->
  0 <= addr base -> r_end reg <= 2 ^ 48 ->
  objects_fit (cursor_regions m c).
Proof.
  intros Choice Lookup Low High.
  pose proof (object_region_base _ _ _ Lookup) as Base.
  destruct Choice as [->| ->]; cbn [cursor_regions]; rewrite Lookup;
    intros b r Here; cbn [object_region] in Here; rewrite Base in Here;
    destruct (oid_eqb base b) eqn:Eq; try discriminate;
    injection Here as <-; apply oid_eqb_eq in Eq; now subst b.
Qed.

Local Lemma focused_access m c a n r al :
  access_res (focused m c) a c n r al = access_res m a c n r al.
Proof.
  destruct c as [|base|base| | | | ]; try reflexivity;
    cbn [access_res cap_access_res focused m_regions cursor_regions];
    destruct (object_region base (m_regions m)) as [reg|] eqn:Here; try reflexivity;
    cbn [object_region]; now rewrite (object_region_base _ _ _ Here), oid_eqb_refl.
Qed.

Local Lemma focused_tests m pp fa extra :
  cursor_accepts (focused m (ptr_cap pp)) pp fa extra = cursor_accepts m pp fa extra.
Proof.
  unfold cursor_accepts, cursor_test. rewrite focused_access. f_equal.
  induction extra as [|[[lo hi] r] extra IH]; [reflexivity|].
  cbn [forallb cursor_tests]. unfold cursor_test. now rewrite focused_access, IH.
Qed.

(** The witness asks about the earlier spans. The conclusion
    concerns the address, width, rights and alignment of this
    specific instruction. It needs no execution of the IR. *)
Theorem cursor_permission_local md f b k raw rest q x off need fa extra m pp :
  skipn k (b_insts b) = raw :: rest ->
  raw_access raw = Some (q,x,off,need) ->
  cursor_witness md f b k = Some (fa,extra) ->
  objects_fit (cursor_regions m (ptr_cap pp)) ->
  cursor_accepts m pp fa extra = true ->
  access_res m (raw_address (ptr_addr pp) off) (ptr_cap pp)
    (fst (access_size_align x)) need (snd (access_size_align x)) = Some ok.
Proof.
  intros Here Raw Witness Fit Accepted.
  destruct (proj1 (cursor_selected _ _ _ _ _ _ _ _ _ _ _ _ Here Raw) Witness)
    as (live & _ & _ & Ranges).
  rewrite <- focused_access. rewrite <- focused_tests in Accepted.
  unfold cursor_ranges in Ranges.
  destruct (covered_access _ _ _ _ _ _) eqn:Cover.
  - apply andb_true_iff in Accepted as [Pass _]. apply cursor_test_ok in Pass.
    eapply reused_access_ok; [exact Fit|exact Raw|].
    eapply SingleRange; [exact Pass|exact Cover].
  - destruct (hull_covered _ _ _ _ _ _ _) eqn:Hull; [|discriminate].
    injection Ranges as <-. eapply hull_accepts; eassumption.
Qed.

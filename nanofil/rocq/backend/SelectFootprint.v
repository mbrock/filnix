(** The collector can reclaim an object that the IR still remembers.
    We compare the machine with the IR only on a set of retained
    objects. A [[capability]] in a retained object's shadow keeps its
    live target reachable, but the collector can replace a freed target
    with a shared empty object. *)

From Stdlib Require Import ZArith Bool Lia List.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks
  Amd64NativeHeap Amd64Aux Amd64Published SelectHeap.
Local Open Scope Z_scope.

(** ## What a shadow word means

    The collector leaves the raw pointer address alone. A shadow that
    names a freed object may instead carry the [[lower]] of the runtime's
    free singleton. Its upper bound equals its lower bound and its flags
    say global, read-only and free. *)

Definition singleton_at v lw :=
  header_at (set_reg S64 RCX lw v) lw (mkRegion (global_id lw) lw GlobalData Freed) true /\
  accessible S64 (lw - 8) v = true /\ read_at S64 (bytes v) (lw - 8) = 7 * 2^48.

(** A standalone world checks only word alignment because it does not
    know who supplied the function object. The image also checks that
    compiled definitions start on sixteen-byte boundaries. The flags
    mark this read-only function as global, so the collector skips it
    before it rounds any address down to a heap allocation boundary. *)
Definition function_header v b :=
  16 <= b < 2^48 /\ b mod 8 = 0 /\ accessible S64 (b-16) v = true /\
  read_at S64 (bytes v) (b-16) = b /\ accessible S64 (b-8) v = true /\
  read_at S64 (bytes v) (b-8) = b + 131 * 2^48.

Lemma function_not_data v b obj ro : function_header v b ->
  ~ header_at (set_reg S64 RCX b v) b obj ro.
Proof.
  intros (Range & _ & _ & _ & _ & Word) Header. pose proof (data_tag _ _ _ _ Header) as Tag.
  rewrite bytes_set_reg, Word, Z.mul_comm, type_bits in Tag by lia. discriminate.
Qed.

(** Suppose a program mistakes a function pointer for a pointer to
    data. The flags at address 4094 say that the object is live and
    read-only. The type bits tell us that it is a function. *)
Example mistagged_data :
  let v := mkMachine (fun _ => 4096) (fun _ => false)
    (write_at S64 (write_at S64 (fun _ => 0) 4080 4096) 4088 (4096 + 131 * 2^48)) (fun _ => true) in
  function_header v 4096 /\ Z.testbit (read_at S8 (bytes v) 4094) 2 = false /\
  Z.testbit (read_at S8 (bytes v) 4094) 1 = true /\
  ~ header_at (set_reg S64 RCX 4096 v) 4096 (mkRegion (global_id 4096) 4096 GlobalData Live) true.
Proof.
  intro v. assert (H : function_header v 4096) by (vm_compute; repeat split; easy).
  split; [exact H|]. split; [reflexivity|]. split; [reflexivity|now apply function_not_data].
Qed.

(** The collector tracks ordinary objects by identity. The second set
    records the kind of each special handle. Existing footprints use
    [plain] because they describe only ordinary objects. *)
Record tracked := Track { members :> oid -> Prop; handles : special_kind -> oid -> Prop }.
Definition plain K := Track K (fun _ _ => False).
Definition grow K i := Track (fun b => members K b \/ b = i) (handles K).

(** The header has empty bounds. For a thread, the payload includes
    the mutable packet, so a [[handle]] claims only its two header words. *)
Definition header_target v b := read_at S64 (bytes v) (b-8) mod 2^48.
Definition handle_header v k b :=
  (16 <= b < 2^48 /\ accessible S64 (b-16) v = true /\
   read_at S64 (bytes v) (b-16) = b /\ accessible S64 (b-8) v = true) /\
  b mod 16 = 0 /\ (k <> DlHandle -> header_target v b = b) /\
  Z.land (read_at S64 (bytes v) (b-8)) special_type_mask = special_type k * 2^55.
Definition handle_word K x := exists k i, handles K k i /\ addr i-16 <= x < addr i.

Definition lower_on (K : tracked) m ro v lw c :=
  ((native_root m ro lw c /\ (c = CNone \/ exists i, c = object_cap i (ro i) /\ K i)) \/
  exists b obj, object_region b (m_regions m) = Some obj /\ r_life obj = Freed /\
    r_end obj = addr b /\ c = object_cap b (ro b) /\
    ((lw = addr b /\ header_at (set_reg S64 RCX lw v) (addr b) obj (ro b)) \/ (lw <> addr b /\ singleton_at v lw))) \/
  (exists n, c = Fn n /\ function_header v lw) \/
  (exists b, c = OpaqueFn b /\ lw = b /\ function_header v b) \/
  exists k i, c = Special k i /\ lw = addr i /\ handles K k i.

(** An odd shadow word points one byte past the start of a box.
    Its second word holds the [[lower]] that an ordinary load needs. *)
Definition resolved v tag := if tag mod 2 =? 0 then tag else read_at S64 (bytes v) (tag-1+8).

(** The box holds the atomic address even when a scalar store has
    overwritten the primary bytes. Direct entries have no saved address. *)
Definition pair_entry m a v tag :=
  if tag mod 2 =? 0 then atomic_address m a = None
  else let q := tag-1 in 0 < q /\ q mod 16 = 0 /\ q+16 <= size_modulus S64 /\
    accessible S64 q v = true /\ accessible S64 (q+8) v = true /\
    atomic_address m a = Some (read_at S64 (bytes v) q).

(** A retained object claims a box only through the tag at a valid
    pointer position in its current shadow array. *)
Definition box_at m (arrays : oid -> Z) v b a q := exists obj,
  object_region b (m_regions m) = Some obj /\ pointer_position (addr b) obj a /\ arrays b <> 0 /\
  q mod 16 = 0 /\ read_at S64 (bytes v) (arrays b + (a-addr b)) = q+1.

Definition shadow_on K m ro v array base a :=
  if array =? 0 then aux_at m a = CNone /\ atomic_address m a = None
  else let slot := array + (a - base) in
       let tag := read_at S64 (bytes v) slot in let lw := resolved v tag in
       0 <= slot /\ slot + 8 <= size_modulus S64 /\ accessible S64 slot v = true /\
       pair_entry m a v tag /\ lw mod 2 = 0 /\ lower_on K m ro v lw (aux_at m a).

(** Only retained objects claim machine storage. The IR region table
    still supplies the lifetime of a capability whose lower changed. *)
Record heap_on (K : tracked) m ro arrays v : Prop := {
  headers_on : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    header_at (set_reg S64 RCX (addr b) v) (addr b) obj (ro b);
  disjoint_on : forall b obj d other, K b -> K d ->
    object_region b (m_regions m) = Some obj -> object_region d (m_regions m) = Some other ->
    b <> d -> Z.max (addr b) (r_end obj) <= addr d - 16 \/ Z.max (addr d) (r_end other) <= addr b - 16;
  payload_on : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    forall x, addr b <= x < r_end obj -> bytes v x = m_bytes m x /\ 0 <= m_bytes m x < 256;
  mapped_on : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    forall x, addr b <= x < r_end obj -> mapped v x = true;
  array_on : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    accessible S64 (addr b - 8) v = true /\ aux_address (bytes v) (addr b) = arrays b;
  space_on : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    forall x, in_array arrays b obj x -> forall d other, K d ->
      object_region d (m_regions m) = Some other ->
      (x < addr d - 16 \/ Z.max (addr d) (r_end other) <= x) /\ (b <> d -> ~ in_array arrays d other x);
  shadows_on : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    forall a, pointer_position (addr b) obj a -> shadow_on K m ro v (arrays b) (addr b) a;
  (** The runtime tests the first byte of an aligned word against the
      upper bound. A live native object ends on a word boundary, so
      the remaining seven bytes fit as well. The validator in
      filc_runtime.c:4313–4314 checks both ends of every ordinary
      object, including globals that another file publishes. *)
  ends_aligned : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    r_life obj = Live -> r_end obj mod 8 = 0;
  (** A store to a payload or shadow array cannot change a box. Two
      pointer positions cannot share even part of the same box. *)
  boxes_on : forall b a q, K b -> box_at m arrays v b a q ->
    (forall d obj x, K d -> object_region d (m_regions m) = Some obj -> q <= x < q+16 ->
      (x < addr d-16 \/ Z.max (addr d) (r_end obj) <= x) /\ ~ in_array arrays d obj x) /\
    forall d y r, K d -> box_at m arrays v d y r ->
      (d = b /\ y = a) \/ r+16 <= q \/ q+16 <= r;
  special_headers : forall k i, handles K k i -> handle_header v k (addr i);
  special_unique : forall k i h j, handles K k i -> handles K h j ->
    addr i = addr j -> k = h /\ i = j;
  special_space : forall x, handle_word K x -> forall b obj, K b ->
    object_region b (m_regions m) = Some obj ->
    (x < addr b-16 \/ Z.max (addr b) (r_end obj) <= x) /\ ~ in_array arrays b obj x /\
    forall a q, box_at m arrays v b a q -> x < q \/ q+16 <= x
}.

(** A private write must preserve both the tag and the words to
    which it points. We check only the boxes that this object owns. *)
Definition shadow_bytes m arrays v b obj x := in_array arrays b obj x \/
  exists a q, box_at m arrays v b a q /\ q <= x < q+16.

Lemma same_tag arrays v t b obj a : pointer_position (addr b) obj a -> arrays b <> 0 ->
  (forall x, in_array arrays b obj x -> bytes t x = bytes v x) ->
  read_at S64 (bytes t) (arrays b + (a-addr b)) = read_at S64 (bytes v) (arrays b + (a-addr b)).
Proof.
  intros Pos NZ Same. apply read_at_agree. intros i Bound. change (0 <= i < 8) in Bound.
  apply Same. unfold pointer_position in Pos. split; [assumption|lia].
Qed.

Lemma same_box m m' arrays v t b a q : m_regions m' = m_regions m ->
  (forall obj, object_region b (m_regions m) = Some obj ->
    forall x, in_array arrays b obj x -> bytes t x = bytes v x) ->
  box_at m' arrays t b a q -> box_at m arrays v b a q.
Proof.
  intros Regions Same (obj & F & P & NZ & Align & Read). rewrite Regions in F.
  exists obj. rewrite (same_tag _ _ _ _ _ _ P NZ (Same _ F)) in Read. auto.
Qed.

Lemma same_lower K m ro arrays v t b obj a : heap_on K m ro arrays v -> K b ->
  object_region b (m_regions m) = Some obj -> pointer_position (addr b) obj a -> arrays b <> 0 ->
  (forall x, shadow_bytes m arrays v b obj x -> bytes t x = bytes v x) ->
  resolved t (read_at S64 (bytes t) (arrays b + (a-addr b))) =
  resolved v (read_at S64 (bytes v) (arrays b + (a-addr b))).
Proof.
  intros H B F P NZ Same. rewrite (same_tag arrays v t b obj a P NZ (fun x A => Same x (or_introl A))).
  pose proof (shadows_on _ _ _ _ _ H b obj B F a P) as S. unfold shadow_on in S.
  rewrite (proj2 (Z.eqb_neq _ _) NZ) in S. destruct S as (_ & _ & _ & Pair & _).
  unfold pair_entry in Pair. unfold resolved. destruct (_ =? 0); [reflexivity|].
  destruct Pair as (_ & Align & _). apply read_at_agree. intros i I. change (0 <= i < 8) in I.
  apply Same. right. exists a,(read_at S64 (bytes v) (arrays b + (a-addr b))-1).
  split; [exists obj; repeat split; try tauto; unfold pointer_position in *; lia|lia].
Qed.

(** The old relation suffices on the full footprint. The converse
    needs exact shadow words because [heap] does not admit redirection. *)
Theorem heap_on_all m ro arrays v : heap m ro arrays v -> heap_on (plain (fun _ => True)) m ro arrays v.
Proof.
  intros [Head Apart Data Map Array Space Shadow Aligned Plain]. constructor.
  - intros b obj _. apply Head.
  - intros b obj d other _ _. apply Apart.
  - intros b obj _. apply Data.
  - intros b obj _. apply Map.
  - intros b obj _. apply Array.
  - intros b obj _ Found x Inside d other _. exact (Space b obj Found x Inside d other).
  - intros b obj _ Found a Pos. specialize (Shadow b obj Found a Pos).
    specialize (Plain b obj Found a Pos).
    unfold shadow_on, shadow_word in *. destruct (arrays b =? 0); [auto|].
    destruct Shadow as (Lo & Hi & Mapped & Even & Root).
    cbn zeta in *. unfold pair_entry,resolved. rewrite (proj2 (Z.eqb_eq _ _) Even).
    repeat split; try assumption. left; left. split; [exact Root|]. destruct Root; [now left|right; eexists; split; [reflexivity|exact I]].
  - intros b obj _. apply Aligned.
  - intros b a q _ (obj & F & P & NZ & Align & Read).
    specialize (Shadow b obj F a P). unfold shadow_word in Shadow.
    rewrite (proj2 (Z.eqb_neq _ _) NZ), Read in Shadow.
    destruct Shadow as (_ & _ & _ & Even & _).
    pose proof (Z.div_mod q 16 ltac:(lia)). pose proof (Z.div_mod (q+1) 2 ltac:(lia)). lia.
  - intros k i Bad. contradiction.
  - intros k i h j Bad. contradiction.
  - intros x (k & i & Bad & _). contradiction.
Qed.

Lemma native_word K m ro arrays v b obj a : heap_on K m ro arrays v -> K b ->
  object_region b (m_regions m) = Some obj -> r_life obj = Live ->
  addr b <= a < r_end obj -> a mod 8 = 0 -> pointer_position (addr b) obj a.
Proof.
  intros H Keep Found LiveObj Range Aligned.
  pose proof (ends_aligned _ _ _ _ _ H b obj Keep Found LiveObj).
  pose proof (Z.div_mod a 8 ltac:(lia)).
  pose proof (Z.div_mod (r_end obj) 8 ltac:(lia)).
  unfold pointer_position. lia.
Qed.

(** ## Consuming a stale pointer

    Both empty headers make every positive-width access fail. The IR
    reports a bounds failure, while the native reporter tests the free
    flag first. A second free can even change which check rejects it. *)

Lemma empty_access m b obj ro a n r al : object_region b (m_regions m) = Some obj ->
  r_end obj = addr b -> 0 < n -> access_res m a (object_cap b ro) n r al = Some (RTrap OutOfBounds).
Proof.
  intros Found End Positive. assert (Bad : ((addr b <=? a) && (a + n <=? addr b)) = false).
  { apply andb_false_iff. rewrite !Z.leb_gt. lia. }
  destruct ro; unfold access_res, cap_access_res, object_cap; now rewrite Found, End, Bad.
Qed.

(** We run the actual check with the physical lower. A one-region
    memory lets [access_check_correct] read either empty header without
    requiring the singleton to appear in the program's region table. *)
Lemma empty_check cx v lw obj ro n r al : header_at v lw obj ro -> r_end obj = lw ->
  supported_check n al -> let k := mkKind n (rights_write r) al in
  decides (access_check cx k) v (check_fail_label cx k) false.
Proof.
  intros H End Supported k. set (o := mkRegion (global_id lw) lw (r_kind obj) (r_life obj)).
  assert (Header : header_at v lw o ro).
  { destruct H. constructor; try assumption; [exact (eq_trans end_word End)|reflexivity]. }
  set (m := mkMem (fun _ => 0) (o :: nil) (fun _ => CNone) (fun _ => None)).
  assert (Found : object_region (global_id lw) (m_regions m) = Some o).
  { cbn [m m_regions object_region o r_id]. now rewrite oid_eqb_refl. }
  destruct (access_check_correct cx v m (global_id lw) o ro n r al Header Found Supported) as [pass [E Run]].
  rewrite (empty_access m (global_id lw) o ro _ n r al Found eq_refl (proj1 (proj1 Supported))) in E.
  injection E as <-. exact Run.
Qed.

Lemma freed_function ge a b ro :
  function_check_res ge (mkPtr a (object_cap b ro)) = Some (RTrap NotAFunction).
Proof. now destruct ro. Qed.

Lemma same_address a b d ro : pointer_address (WPtr (mkPtr a (object_cap b ro))) =
  pointer_address (WPtr (mkPtr a (Ro d))).
Proof. reflexivity. Qed.

(** The checked free entry rejects a global object before testing for
    a double free. Substituting the singleton thus changes the reason
    when the address is the original nonzero base. *)
Theorem free_disagrees m b d : addr b <> 0 ->
  object_region b (m_regions m) = Some (mkRegion b (addr b) Heap Freed) ->
  object_free_res b (addr b) m = Some (RTrap DoubleFree,m) /\
  let physical := mkMem (m_bytes m) (mkRegion d (addr d) GlobalData Freed :: m_regions m) (m_aux m) (atomic_address m) in
  object_free_res d (addr b) physical = Some (RTrap InvalidFree,physical).
Proof.
  intros Nonzero Found. unfold object_free_res. rewrite (proj2 (Z.eqb_neq _ _) Nonzero), Found.
  cbn [object_region m_regions r_id]. rewrite oid_eqb_refl, Z.eqb_refl. now split.
Qed.

(** A report describes a trap, never a successful return. We classify
    ordinary reports by the IR reason, independent of the text printed
    by the runtime. Only a redirected lower permits a different reason. *)
Inductive report := Classified (why : reason) | PointerToFree | CannotFreeGlobal.

Definition trap_matches m ro v lw c why diagnostic :=
  diagnostic = Classified why \/
  (exists b obj, object_region b (m_regions m) = Some obj /\ r_life obj = Freed /\
    c = object_cap b (ro b) /\ lw <> addr b /\ singleton_at v lw /\
    ((why = OutOfBounds /\ diagnostic = PointerToFree) \/
     (why = DoubleFree /\ diagnostic = CannotFreeGlobal) \/
     (why = InvalidFree /\ diagnostic = CannotFreeGlobal))).

Lemma own_reason m ro v b why diagnostic :
  trap_matches m ro v (addr b) (object_cap b (ro b)) why diagnostic -> diagnostic = Classified why.
Proof.
  intros [Eq|(d & obj & _ & _ & Same & Other & _)]; [exact Eq|].
  unfold object_cap in Same. destruct (ro b), (ro d); congruence.
Qed.

Lemma null_free m b ro : cap_free_res (object_cap b ro) 0 m = Some (ok,m).
Proof. now destruct ro. Qed.

(** A positive-width access and both forms of invalid free are the
    only exceptions to exact reporting. None can resume execution. *)
Theorem redirected_reports m (ro : oid -> bool) v b d a n r al :
  object_region b (m_regions m) = Some (mkRegion b (addr b) Heap Freed) ->
  singleton_at v d -> d <> addr b -> 0 < n -> a <> 0 ->
  let c := object_cap b (ro b) in let why := if a =? addr b then DoubleFree else InvalidFree in
  access_res m a c n r al = Some (RTrap OutOfBounds) /\
  trap_matches m ro v d c OutOfBounds PointerToFree /\
  cap_free_res c a m = Some (RTrap why,m) /\ trap_matches m ro v d c why CannotFreeGlobal.
Proof.
  intros Found Single Different Positive Nonzero c why.
  split; [exact (empty_access m b _ _ _ _ _ _ Found eq_refl Positive)|].
  split.
  - right. exists b, (mkRegion b (addr b) Heap Freed). split; [exact Found|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Different|]. split; [exact Single|].
    left. now split.
  - split.
    + unfold c, why, object_cap. destruct (ro b); cbn [cap_free_res]; unfold object_free_res;
        rewrite (proj2 (Z.eqb_neq _ _) Nonzero), Found; destruct (a =? addr b); reflexivity.
    + right. exists b, (mkRegion b (addr b) Heap Freed). split; [exact Found|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Different|]. split; [exact Single|].
      right. unfold why. destruct (a =? addr b); auto.
Qed.

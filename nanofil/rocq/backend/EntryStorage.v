(** A library may already hold a pointer when the program starts. A
    compiled file may also copy a global address before its first call.
    We check both against the initial heap, then check that the space
    reserved for local objects does not overlap anything already there. *)
From Stdlib Require Import List ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectTerms SelectRuntime SelectCrossEdge ImageViews Frozen.
From Backend Require HeapCheck EntryHeap EntryPacket InitialCaps SelectLocalSpace
  PrivateHeap ImageGlobals ImageExtended NextChoice DirectManifest Ownership Joint JointRoot LocalRoot.
Import ListNotations.
Local Open Scope Z_scope.

Definition has_kind m b k := HeapCheck.region_test m b (fun r => kind_eqb (r_kind r) k).
Lemma found m b k : has_kind m b k = true ->
  exists r, object_region b (m_regions m) = Some r /\ r_kind r = k.
Proof.
  unfold has_kind,HeapCheck.region_test. destruct (object_region _ _) as [r|]; [|discriminate].
  intro Kind. exists r. split; [reflexivity|]. destruct (r_kind r),k; easy.
Qed.

(** The library registers writable heap cells and read-only global
    objects. Registration checks the [[identity]] in the capability,
    so a pointer into the middle of an object uses the same test. *)
Definition private_root m p := match ptr_cap p with
  | Obj b => has_kind m b Heap | Ro b => has_kind m b GlobalData | _ => false end.
Lemma registered extra m : forallb (private_root m) extra = true -> PrivateHeap.registered extra m.
Proof.
  rewrite forallb_forall. intros All p I. specialize (All p I). unfold private_root in All.
  destruct (ptr_cap p); try discriminate.
  all: destruct (found _ _ _ All) as (r & At & Kind); eexists; exists r; split; [exact At|auto].
Qed.

(** A cold cache contains no address yet. We inspect the loader's
    binding for each copied import, even if its cache is still cold. *)
Definition copied m w op := match op with
  | Let _ P Copy [Global n] => ImageGlobals.foreign_fn w n ||
      match imported_data w n with
      | Some (g,_) => has_kind m (global_id (payload_base g)) GlobalData
      | None => true end
  | _ => true end.
Definition imports m w md := forallb (fun it => match it with
  | IFunc f => forallb (fun b => forallb (copied m w) (b_insts b)) (fn_blocks f)
  | _ => true end) md.

Lemma globals {count} (files : Fin.t count -> file) V data hs s :
  let m := memory data hs s in
  forallb (fun i => imports m (at_file V i) (program (files i))) (Ownership.enumerate count) = true ->
  ImageExtended.globals files V m.
Proof.
  intros m All i n g flag w [(f & b & d & F & B & Op) _] NotFn Row.
  pose proof (proj1 (forallb_forall _ _) All i (Ownership.full _ i)) as File.
  pose proof (proj1 (forallb_forall _ _) File _ F) as Body.
  cbn beta iota in Body. pose proof (proj1 (forallb_forall _ _) Body _ B) as Block.
  pose proof (proj1 (forallb_forall _ _) Block _ Op) as Test.
  cbn [copied] in Test. fold w in Test. rewrite NotFn,Row in Test.
  destruct (found _ _ _ Test) as (r & At & Kind). exists r.
  exact (conj At (conj Kind (proj1 (EntryHeap.frozen data hs s) _ _ At))).
Qed.

(** Even a zero-sized object occupies its base address. An object
    below the reserve must therefore start strictly below it. *)
Definition vacant (space : Z * Z) m n := let '(lo,hi) := space in
  (0 <? lo) && (lo mod 16 =? 0) && (lo+n <=? hi) && (hi <=? 2^48) &&
  forallb (fun r => (lo+n <=? Values.addr (r_id r)) ||
    ((Values.addr (r_id r) <? lo) && (r_end r <=? lo))) (m_regions m).
Lemma room space m n : vacant space m n = true -> SelectLocalSpace.room space m n.
Proof.
  destruct space as [lo hi]. unfold vacant,SelectLocalSpace.room.
  rewrite !andb_true_iff,Z.ltb_lt,Z.eqb_eq,!Z.leb_le,forallb_forall.
  intros [[[[L A] N] H] All]. refine (conj L (conj A (conj N (conj H _)))).
  intros x Range i r At _. apply lookup_id in At as [Eq InR]. specialize (All r InR).
  rewrite orb_true_iff,andb_true_iff,!Z.leb_le,Z.ltb_lt,Eq in All. lia.
Qed.

Definition global_pointer m p := match ptr_cap p with
  | Obj b | Ro b => has_kind m b GlobalData | _ => true end.
Lemma global_ok m p : global_pointer m p = true ->
  InitialCaps.registered_cap m (eq GlobalData) (ptr_cap p).
Proof.
  unfold global_pointer. destruct (ptr_cap p); try easy; intro H;
    destruct (found _ _ _ H) as (r & At & Kind); exists r; auto.
Qed.

(** Every data capability in the initial shadow map comes from the
    object list itself. No entry can name a future local allocation. *)
Lemma ordinary data hs s b r : object_region b (m_regions (memory data hs s)) = Some r ->
  InitialCaps.ordinary (memory data hs s) (Obj b).
Proof.
  intro At. exists r. split; [exact At|].
  apply lookup_id in At as [_ I]. apply in_map_iff in I as ([[[[q z] tag] xs] ys] & <- & _).
  cbn [region_of r_kind]. destruct (Z.testbit tag 48); discriminate.
Qed.
Lemma shadow data hs s a : let m := memory data hs s in InitialCaps.ordinary m (m_aux m a).
Proof.
  intro m. unfold m. cbn [memory m_aux].
  destruct (a mod 8 =? 0); [|exact I]. destruct (M.find _ _) as [b|]; [|exact I].
  unfold classify. destruct (b =? 0); [exact I|].
  destruct (find _ data) as [[[[[p u] t] bs] ws]|] eqn:F.
  - apply find_some in F as [InD E]. apply Z.eqb_eq in E. subst b.
    destruct (registered_id _ _ (in_map region_of _ _ InD)) as (r & At).
    pose proof (ordinary data hs s _ r At) as Ok.
    unfold Amd64Checks.object_cap. destruct (Z.testbit t 49); exact Ok.
  - destruct (find (fun '(p,_,_,_) => p =? b) hs) as [[[[p u] t] ws]|]; exact I.
Qed.

Section Image.
Context {count : nat} (raw : Fin.t count -> file) (V : @views count)
  (names : list (name * Fin.t count)).
Let files := NextChoice.image raw (DirectManifest.owner names) V.
(** All files share one reserve. If any function needs it, its first
    address must lie in the upper half of the 48-bit address space. *)
Definition locals first := let m := call_memory first in
  negb (Joint.locals raw V names) ||
  ((2^47 <=? fst (local_space (shared_world V))) &&
   vacant (local_space (shared_world V)) m (Joint.bound raw V names first) &&
   forallb (fun i => forallb (global_pointer m) (map snd (ge_globals (env (files i)))))
     (Ownership.enumerate count)).

Theorem local_root start label f n a data hs s v ks e :
  let m := memory data hs s in let first := mkFunctionCall label f (EntryPacket.converted n a) m v in
  locals first = true -> EntryPacket.check ks m (HeapCheck.ro v) v n a e = true ->
  (Joint.locals raw V names = true -> SelectRuntime.stable (shared_world V)) ->
  Joint.LocalRoot raw V names start first.
Proof.
  intros m first Test Packet Stable Has. unfold locals in Test. rewrite Has in Test.
  cbn [negb orb] in Test. apply andb_true_iff in Test as [Both All].
  apply andb_true_iff in Both as [High Space]. apply Z.leb_le in High.
  assert (Ids : Joint.identities raw V names m).
  { intros i p I. apply global_ok. exact (proj1 (forallb_forall _ _)
      (proj1 (forallb_forall _ _) All i (Ownership.full _ i)) p I). }
  split; [intro i; split; intros _; [exact High|exact (Stable Has)]|].
  refine (conj (room _ _ _ Space) (conj Ids (conj (Ids start) (conj (shadow data hs s) _)))).
  intros p [Bad|[Eq|[]]]; [discriminate|]. injection Eq as <-.
  unfold EntryPacket.check in Packet. apply andb_true_iff in Packet as [Packet _].
  apply andb_true_iff in Packet as [_ Arg]. unfold EntryPacket.word_ok in Arg.
  destruct (object_region a (m_regions m)) as [r|] eqn:At.
  - exact (ordinary data hs s a r At).
  - rewrite andb_false_r in Arg. discriminate.
Qed.

(** The first call can draw on the same reserve as a nested call.
    Following a chain of calls to a local declaration shows that the
    loader had to check the reserve, even if the first file has none. *)
Lemma requirements start first :
  In (IFunc (call_function first)) (program (files start)) ->
  ImageExtended.globals files V (call_memory first) -> Joint.LocalRoot raw V names start first ->
  local_requirements (at_file V start) (program (files start)) first.
Proof.
  intros Member Globals Reserve.
  pose proof (LocalRoot.entry files V first (NextChoice.links files (DirectManifest.owner names))
    start first Member (or_introl eq_refl) Globals) as Entry.
  apply (ImageExtended.requirements files V start (registered_frame (at_file V start)) first
    (JointRoot.laws raw V names start first Reserve start) Member).
  refine (proj1 (proj1 (Entry _))).
  intro Need. assert (Has : Joint.locals raw V names = true).
  { clear Member Entry Reserve. induction Need as [i f Here Local|i j Edge Need IH].
    - exact (JointRoot.local_file raw V names i f Here Local).
    - exact IH. }
  destruct (Reserve Has) as (_ & Space & Ids & Sources). exact (conj Space (conj Sources Ids)).
Qed.
End Image.

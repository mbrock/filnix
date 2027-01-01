(** The IR sees the initialized table before the first getter runs.
    The machine still holds zeros. We build a separate IR store and
    check the retained objects against the original machine. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64Step Amd64Aux SelectRuntime SelectFootprint HeapCheck Frozen EntryHeap GetterRelocProbe.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition target (resolve : name -> option (Z * Z)) it := match it with
  | Sym n 0 => match resolve n with Some (_,b) => b | None => 0 end
  | _ => 0 end.

Definition replace_shadow p ws (x : object) := let '(b,u,t,bs,old) := x in
  (b,u,t,bs,if b =? p then ws else old).

Definition logical data hs s (patch : option (Z * list Z)) := match patch with
  | None => memory data hs s
  | Some (p,ws) => memory (map (replace_shadow p ws) data) hs (words p ws s) end.

Lemma ordinary data hs fs frames gs : let s := storage data hs fs in
  heap_ok (retained data frames gs hs) (logical data hs s None) (machine_of s) =
  Frozen.check data hs fs frames gs.
Proof. reflexivity. Qed.

Lemma regions data hs s patch : fresh (logical data hs s patch) /\
  m_regions (logical data hs s patch) = m_regions (memory data hs s).
Proof.
  destruct patch as [[p ws]|]; split; try apply frozen; [|reflexivity].
  change (map region_of (map (replace_shadow p ws) data) = map region_of data).
  rewrite map_map. apply map_ext. now intros [[[[b u] t] bs] old].
Qed.

(** We check the physical header as well as the IR region. A writable
    target at the same address cannot justify a read-only pointer. *)
Definition global_ok m v b :=
  (24 <=? b) && (b <? 2^48) && (b mod 8 =? 0) && accessible S64 (b-16) v &&
  accessible S64 (b-8) v && Z.testbit (word_at v (b-8)) 48 && ro v (global_id b) &&
  match object_region (global_id b) (m_regions m) with
  | Some (mkRegion _ u GlobalData Live) => (word_at v (b-16) =? u) && (b <? u) && (u <=? 2^48)
  | _ => false end.

Definition zero v a := accessible S64 a v && (word_at v a =? 0).
Definition cold_slot m v p off b := global_ok m v b && expected m (p+off) b &&
  zero v (p+off) && zero v (aux_address (bytes v) p + off).

Definition cold (ks : keys) m v p resolve its :=
  let u := p + 8 * Z.of_nat (List.length its) in let q := aux_address (bytes v) p in
  negb (existsb (oid_eqb (global_id p)) (fst ks)) && global_ok m v p &&
  (word_at v (p-16) =? u) && (0 <? q) && (q mod 8 =? 0) &&
  ((u <=? q) || (q + (u-p) <=? p-16)) &&
  forallb (fun i => match nth_error its i with
    | Some x => cold_slot m v p (8 * Z.of_nat i) (target resolve x)
    | None => false end) (seq 0 (List.length its)).

(** The caller supplies the defining module and its resolver. The same
    resolver supplies the IR words and checks the getter table. *)
Definition test_array md resolve table n its p ks m v :=
  checked md resolve v table p m n (IData n (LRo (TAtom "export")) 8 its) &&
  cold ks m v p resolve its && heap_ok ks m v.

Theorem retained_heap md resolve table n its p ks m v :
  test_array md resolve table n its p ks m v = true ->
  heap_on (keep ks) m (ro v) (arr v) v /\ ~ keep ks (global_id p) /\ global_ok m v p = true.
Proof.
  unfold test_array,cold. cbv zeta. rewrite !andb_true_iff.
  intros [[_ [[[[[[Absent Source] _] _] _] _] _]] Heap].
  split; [now apply heap_sound|]. split; [|exact Source].
  intro Hit. apply negb_true_iff in Absent.
  assert (existsb (oid_eqb (global_id p)) (fst ks) = true).
  { apply existsb_exists. exists (global_id p). split; [exact Hit|now apply oid_eqb_eq]. }
  congruence.
Qed.

Theorem represented md resolve table n its p ks m v i x :
  test_array md resolve table n its p ks m v = true -> nth_error its i = Some x ->
  let b := target resolve x in let off := 8 * Z.of_nat i in
  entry md resolve v table p m i x = true /\ global_ok m v b = true /\
  read_at S64 (m_bytes m) (p+off) = b /\ aux_at m (p+off) = Ro (global_id b) /\
  (accessible S64 (p+off) v = true /\ word_at v (p+off) = 0) /\
  (accessible S64 (aux_address (bytes v) p+off) v = true /\
   word_at v (aux_address (bytes v) p+off) = 0).
Proof.
  intros Check Hit b off. apply andb_true_iff in Check as [Pair _].
  apply andb_true_iff in Pair as [Rows Cold]. split; [eapply selected; eassumption|].
  apply andb_true_iff in Cold as [_ All]. apply forallb_forall with (x:=i) in All.
  2: { apply in_seq. assert (i < List.length its)%nat by (apply nth_error_Some; congruence). lia. }
  rewrite Hit in All. unfold cold_slot,expected,zero in All. fold b off in All.
  rewrite !andb_true_iff,!Z.eqb_eq in All. destruct All as [[[G [Value Cap]] A] B].
  destruct (aux_at m (p+off)); try discriminate. apply oid_eqb_eq in Cap. rewrite Cap. tauto.
Qed.

Lemma permission m v b : global_ok m v b = true -> ro v (global_id b) = true.
Proof. unfold global_ok. rewrite !andb_true_iff. tauto. Qed.

(** The loader supplies the physical store, including the relocation
    table. Only the IR receives the initialized pointer words. *)
Definition start data hs s frames gs md resolve table n its p :=
  let ks := retained data frames gs hs in
  let m := logical data hs s (Some (p,map (target resolve) its)) in
  test_array md resolve table n its p ks m (machine_of s).

(** A warm neighbor exercises the retained heap check. Both array
    entries refer to the same leaf, through the same getter. *)
Definition trial flags warm rows :=
  let n := TAtom "table" in let k := TAtom "leaf" in let its := [Sym k 0;Sym k 0] in
  let md := [IData n (LRo (TAtom "export")) 8 its; IData k (LRo (TAtom "local")) 1 [Zero 8]] in
  let data := [(4096,4112,19*2^48+12288,repeat 0 16,[0;0]);
               (8192,8200,flags*2^48,repeat 0 8,[]);
               (16384,16392,3*2^48,repeat 0 8,[])] in
  let gs := [(0,"neighbor",0,16384,[16384;16384]);(0,"table",0,4096,warm)] in
  start data [] (words 128 rows (storage data [] [])) [] gs md
    (fun _ => Some (256,8192)) 128 n its 4096.

Example controls : let rows := [0;0;256;8;0;256] in
  trial 3 [0;0] rows = true /\ trial 1 [0;0] rows = false /\
  trial 3 [4096;4096] rows = false /\ trial 3 [0;0] [] = false.
Proof. vm_compute. repeat split. Qed.

(** A lazy initializer writes the pointer and its lower together. The
    abstract object must already describe the result, even when the
    loader sees two zero words in the machine. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Run.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64Step Amd64Aux SelectFootprint SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** Only direct references to read-only objects qualify. The raw
    address alone does not determine the permission. *)
Definition expected m a b := (read_at S64 (m_bytes m) a =? b) &&
  match aux_at m a with Ro id => oid_eqb id (global_id b) | _ => false end.

Definition row v table base i (r : reloc) getter b m :=
  let entry := table + 24*i in
  (r_addend r =? 0) && (0 <? b) &&
  accessible S64 entry v && accessible S32 (entry+8) v && accessible S64 (entry+16) v &&
  (word_at v entry =? r_off r) && (read_at S32 (bytes v) (entry+8) =? 0) &&
  (word_at v (entry+16) =? getter) && expected m (base+r_off r) b.

(** The loader checks the table and the runtime supplies the getter
    contract. This lemma concerns one entry at the helper call. *)
Theorem installed w v t i r getter b m :
  let base := reg64_at v RSI + 16 in let a := base + r_off r in
  row v (reg64_at v RDX) base i r getter b m = true ->
  getter_pair w getter = (b,b) -> relocation_effect w v t -> 0 <= i < reg64_at v RCX ->
  word_at t a = read_at S64 (m_bytes m) a /\
  word_at t (aux_address (bytes v) base + r_off r) = b /\ aux_at m a = Ro (global_id b).
Proof.
  intros base a Check Get (_ & _ & _ & Batch & _) Range.
  unfold row,expected in Check. cbv zeta in Check.
  rewrite !andb_true_iff,!Z.eqb_eq in Check.
  destruct Check as ((((((((_ & _) & _) & _) & _) & Off) & Kind) & Target) & Value & Tag).
  specialize (Batch i Range). unfold relocated in Batch. cbv zeta in Batch.
  rewrite Off,Kind,Target,Z.eqb_refl,Get in Batch.
  destruct Batch as (_ & _ & _ & X & Y). split; [exact (eq_trans X (eq_sym Value))|].
  split; [exact Y|]. fold a in Tag. destruct (aux_at m a); try discriminate.
  apply oid_eqb_eq in Tag. now rewrite Tag.
Qed.

(** Resolve each name in the defining file. Only a local read-only
    leaf can supply a target. The caller must still link the two
    addresses to the getter label and the payload of that leaf. *)
Definition leaf n it := match it with
  | IData k (LRo (TAtom "local")) _ its => name_eqb n k &&
      match snd (payload_items its 0 []) with [] => true | _ => false end
  | _ => false end.

Definition entry md (resolve : name -> option (Z * Z)) v table base m i it :=
  match it with
  | Sym n 0 => match resolve n with
    | Some (getter,b) => existsb (leaf n) md && row v table base (Z.of_nat i)
        (mkReloc (8 * Z.of_nat i) n 0) getter b m
    | None => false end
  | _ => false end.

Definition checked md resolve v table base m n it := match it with
  | IData k (LRo (TAtom "export")) 8 its => name_eqb n k &&
      (0 <? Z.of_nat (List.length its)) && (Z.of_nat (List.length its) <? 2^31) &&
      forallb (fun i => match nth_error its i with
        | Some x => entry md resolve v table base m i x | None => false end)
        (seq 0 (List.length its))
  | _ => false end.

Lemma selected md resolve v table base m n its i x :
  checked md resolve v table base m n (IData n (LRo (TAtom "export")) 8 its) = true ->
  nth_error its i = Some x -> entry md resolve v table base m i x = true.
Proof.
  intros Check Hit. apply andb_true_iff in Check as [_ All].
  apply forallb_forall with (x:=i) in All.
  - now rewrite Hit in All.
  - apply in_seq. assert (i < List.length its)%nat by (apply nth_error_Some; congruence). lia.
Qed.

(** When the object becomes reachable, the retained heap compares every
    payload byte with the IR. A cold snapshot cannot serve as that IR
    if the initializer writes a nonzero pointer. *)
Theorem cold_snapshot_impossible K m ro arrays t base obj a :
  object_region (global_id base) (m_regions m) = Some obj -> base <= a -> a+8 <= r_end obj ->
  read_at S64 (m_bytes m) a = 0 -> word_at t a <> 0 ->
  heap_on K m ro arrays t -> ~ K (global_id base).
Proof.
  intros Found Lo Hi Zero Changed Heap Kept. apply Changed. rewrite <- Zero.
  apply read_at_agree. intros i Range. change (0 <= i < 8) in Range.
  apply (proj1 (payload_on _ _ _ _ _ Heap _ _ Kept Found (a+i) ltac:(change (base <= a+i < r_end obj); lia))).
Qed.

Definition sample cap := mkMem (write_at S64 (fun _ => 0) 4096 8192) [] (fun _ => cap) (fun _ => None).
Example same_address : expected (sample (Ro (global_id 8192))) 4096 8192 = true /\
  expected (sample (Obj (global_id 8192))) 4096 8192 = false /\
  expected (sample CNone) 4096 8192 = false /\ expected empty_mem 4096 8192 = false.
Proof. vm_compute. repeat split. Qed.

Definition test getter lk add :=
  let s := TAtom "s" in let key := TAtom "table" in
  let src := IData key (LRo (TAtom "export")) 8 [Sym s add] in
  let v := mkMachine (fun _ => 0) (fun _ => false) (write_at S64 (fun _ => 0) 144 getter) (fun _ => true) in
  checked [src; IData s lk 1 [Zero 8]] (fun _ => Some (256,8192)) v 128 4096
    (sample (Ro (global_id 8192))) key src.
Example controls : test 256 (LRo (TAtom "local")) 0 = true /\
  test 264 (LRo (TAtom "local")) 0 = false /\ test 256 LLocal 0 = false /\
  test 256 (LRo (TAtom "local")) 1 = false.
Proof. vm_compute. repeat split. Qed.

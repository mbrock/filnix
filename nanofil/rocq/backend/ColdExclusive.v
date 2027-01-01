(** The heap check compares retained objects with one another. A cold
    table is outside that set, so we compare its payload with every
    other IR region before the first instruction runs. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import HeapCheck Frozen FrozenCold ColdPublication SelectLocalFrame
  OpenIR ColdCut.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** Empty regions own no bytes. Two nonempty payloads may meet at an
    endpoint because each region excludes its upper bound. *)
Definition check rs p hi := forallb (fun r =>
  oid_eqb (r_id r) (global_id p) || (r_end r <=? addr (r_id r)) ||
  apart p hi (addr (r_id r)) (r_end r)) rs.

Lemma sound m p hi r : object_region (global_id p) (m_regions m) = Some r ->
  hi <= r_end r -> check (m_regions m) p hi = true ->
  forall x, p <= x < hi -> exclusive m (global_id p) x.
Proof.
  unfold check. rewrite forallb_forall. intros At End All x X. split.
  - exists (global_id p),r. split; [exact At|change (p <= x < r_end r); lia].
  - intros d obj F Y. apply lookup_id in F as [Id Member]. specialize (All obj Member).
    rewrite Id,!orb_true_iff,oid_eqb_eq,Z.leb_le in All.
    destruct All as [[E|Empty]|Away]; [exact E|lia|apply separated in Away; lia].
Qed.

(** Installing the logical pointers changes neither the region list nor
    the atomic map. The loader can scan the original data rows once. *)
Theorem at_cut data hs s frames gs md resolve table n its p extra ge first last :
  start data hs s frames gs md resolve table n its p = true ->
  check (map region_of data) p (p + 8 * Z.of_nat (length its)) = true ->
  c_mem first = logical data hs s (Some (p,map (target resolve) its)) ->
  ge_free ge = free_res -> protected p extra ge first last ->
  open_reachable (E_roots extra) ge first last -> contents (c_mem last) p resolve its.
Proof.
  intros Test Scan Initial Free Guard Run. unfold start in Test. cbv zeta in Test.
  destruct (regions data hs s (Some (p,map (target resolve) its))) as [Fresh Rows].
  rewrite <- Initial in Test,Fresh,Rows.
  eapply ColdCut.at_cut; [exact Test|exact Fresh| |exact Free|exact Guard|exact Run].
  unfold test_array,cold in Test. cbv zeta in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[_ [[[[[[_ Source] Size] _] _] _] _]] _]. apply Z.eqb_eq in Size.
  destruct (bounds _ _ _ Source) as (_ & r & At & _ & _ & End).
  eapply sound; [exact At|lia|now rewrite Rows].
Qed.

(** A neighbor starts eight bytes before the table. Extending it by
    one byte gives two identities access to the first table byte.
    Neither object is a root, so the original check accepts both cases. *)
Definition sample u : list object :=
  [(4096,4112,19*2^48+12288,repeat 0 16,[0;0]);
   (8192,8200,3*2^48,repeat 0 8,[]);
   (4088,u,2^48,repeat 0 (Z.to_nat (u-4088)),[])].
Definition trial u :=
  let n := TAtom "table" in let k := TAtom "leaf" in let its := [Sym k 0;Sym k 0] in
  let md := [IData n (LRo (TAtom "export")) 8 its; IData k (LRo (TAtom "local")) 1 [Zero 8]] in
  let data := sample u in let s := words 128 [0;0;256;8;0;256] (storage data [] []) in
  (start data [] s [] [] md (fun _ => Some (256,8192)) 128 n its 4096,
   check (map region_of data) 4096 4112).

Example adjacent : trial 4096 = (true,true).
Proof. vm_compute. reflexivity. Qed.
Example overlap : trial 4097 = (true,false).
Proof. vm_compute. reflexivity. Qed.
Example shared_byte m : m_regions m = map region_of (sample 4097) ->
  ~ exclusive m (global_id 4096) 4096.
Proof.
  intros Rows [_ Only]. specialize (Only (global_id 4088) (mkRegion (global_id 4088) 4097 GlobalData Live)).
  rewrite Rows in Only. specialize (Only eq_refl ltac:(cbn; lia)). discriminate.
Qed.

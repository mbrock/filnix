(** A caller can pass an environment pointer even when main accepts only
    two arguments. We check both pointers before dropping the third cell
    and narrowing the argument count. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Checks Amd64NativeHeap
  SelectRep SelectTerms SelectRuntime SelectFootprint.
From Backend Require BufferEntry LocatedTyped LocatedMemory SelectGenericSend.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ptr b := WPtr (mkPtr (addr b) (Obj b)).
Definition sent n a e := [WInt n;ptr a;ptr e].
Definition converted n a := [WInt (n mod 2^32);ptr a].
Definition site f n a e := mkCallSite (TAtom "entry") (CResult (TAtom "r") W) (fn_name f)
  [Arg L (Const n);Arg P (Const (addr a));Arg P (Const (addr e))] [] JRetVoid.
Definition word_ok ks m (ro:oid -> bool) b :=
  existsb (oid_eqb b) ks && negb (ro b) &&
  match object_region b (m_regions m) with Some _ => true | None => false end &&
  (0 <=? addr b) && (addr b <? 2^64).
Definition check ks m ro v n a e :=
  let get off := read_at S64 (bytes v) (tls v + off) in
  (get_reg S64 RDX v =? 24) && (get 128 =? n) && (get 384 =? 0) && (wrap S64 n =? n) &&
  (get 136 =? addr a) && (get 392 =? addr a) && (get 144 =? addr e) && (get 400 =? addr e) &&
  word_ok ks m ro a && word_ok ks m ro e.

Lemma lower w ks m ro v b (K:tracked) : (forall i, In i ks -> K i) -> word_ok ks m ro b = true ->
  home_lower w K m ro v (addr b) (Obj b) /\ 0 <= addr b < 2^64.
Proof.
  unfold word_ok. rewrite !andb_true_iff,existsb_exists,negb_true_iff,Z.leb_le,Z.ltb_lt.
  intros Inc [[[[[j [J E]] R] F] Lo] Hi]. apply oid_eqb_eq in E. subst j.
  destruct (object_region _ _) eqn:At; [|discriminate]. split; [|easy]. left. left.
  replace (Obj b) with (object_cap b (ro b)) by (unfold object_cap; now rewrite R).
  split; [econstructor; exact At|right; exists b; auto].
Qed.

Theorem cells w ks m ro v n a e (K:tracked) label f x y :
  fn_params f = [(W,x);(P,y)] -> fn_ret f = RClass W -> fn_blocks f <> [] ->
  (forall i, In i ks -> K i) -> check ks m ro v n a e = true ->
  let c := mkFunctionCall label f (converted n a) m v in
  BufferEntry.cells w (mkFunctionCall label f (sent n a e) m v) K ro (site f n a e) (call_arguments c) None /\
  exists fr, packet_frame f (call_arguments c,sent n a e) = Some fr.
Proof.
  unfold check. cbv zeta. rewrite !andb_true_iff,!Z.eqb_eq.
  intros Params Ret Blocks Inc [[[[[[[[[Size N] Zero] Wrap] A] A'] E] E'] KA] KE].
  destruct (lower w ks m ro v a K Inc KA) as [LA BA].
  destruct (lower w ks m ro v e K Inc KE) as [LE BE].
  split.
  - unfold BufferEntry.cells. cbn [call_machine call_arguments call_memory call_function].
    split; [unfold BufferEntry.check; rewrite Params,Ret; reflexivity|].
    split; [rewrite Params; cbn; lia|]. split; [unfold indirect_call_conv; rewrite Params,Ret; reflexivity|].
    split; [exact Size|]. split.
    + split; [exists n,0; exact (conj (conj N Zero) (conj eq_refl (conj eq_refl Wrap)))|].
      split; [exists (addr a),(addr a); exact (conj (conj A A') (conj eq_refl LA))|].
      split; [exists (addr e),(addr e); exact (conj (conj E E') (conj eq_refl LE))|exact I].
    + split.
      * constructor; [exact I|]. constructor; [exact BA|]. constructor; [exact BE|constructor].
      * unfold LocatedTyped.canonical_args. rewrite Params. constructor.
        -- split; [apply Z.mod_pos_bound; lia|exact I].
        -- constructor; [split; exact I|constructor].
  - unfold packet_frame. rewrite Params. destruct (fn_blocks f); [contradiction|]. eexists. reflexivity.
Qed.

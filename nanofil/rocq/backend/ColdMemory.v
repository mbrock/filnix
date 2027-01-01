(** The machine leaves each pointer table full of zeros until its
    [[getter]] runs. The IR needs all the pointers before the first
    call. We install them together in a copy of the loader's store
    and compare each table with the one its provider checked. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Frozen.
From Backend Require FrozenCold ColdContents ColdPermission ColdAliases ColdExclusive
  Marked InitialCaps HeapCheck LocatedReuse.
Import ListNotations.
Local Open Scope Z_scope.

Definition patch := (Z * list Z)%type.
Definition shadows data (ps : list patch) :=
  fold_right (fun '(p,ws) => map (FrozenCold.replace_shadow p ws)) data ps.
Definition payload s (ps : list patch) := fold_right (fun '(p,ws) => words p ws) s ps.
Definition logical data hs s ps := memory (shadows data ps) hs (payload s ps).

(** Replacing the shadow words leaves each object's identity, bounds
    and lifetime unchanged. The startup checks can still use the
    original list of [[region|regions]]. *)
Lemma regions data hs s ps : m_regions (logical data hs s ps) = m_regions (memory data hs s).
Proof.
  change (map region_of (shadows data ps) = map region_of data).
  induction ps as [|[p ws] ps IH]; [reflexivity|].
  transitivity (map region_of (shadows data ps)); [|exact IH].
  exact (proj2 (FrozenCold.regions (shadows data ps) hs s (Some (p,ws)))).
Qed.

(** Two callers may request the same table. They must agree on the
    entire list of targets, even if their first entries agree. *)
Definition agrees p ws (other : patch) := let '(q,vs) := other in
  if p =? q then if list_eq_dec Z.eq_dec ws vs then true else false
  else true.

Definition matches (m t : mem) x :=
  (m_bytes t x =? m_bytes m x) && cap_eqb (m_aux t x) (m_aux m x).

(** The table must fill its region exactly. This bounds the comparison
    by the number of words in the request, even if a loader row claims
    an enormous upper bound. *)
Definition check data hs s ps :=
  let rows := shadows data ps in let t := logical data hs s ps in
  forallb (fun '(p,ws) =>
    let hi := p + 8 * Z.of_nat (List.length ws) in
    let m := FrozenCold.logical data hs s (Some (p,ws)) in
    forallb (agrees p ws) ps && ColdAliases.flag rows (global_id p) &&
    ColdExclusive.check (m_regions t) p hi &&
    match object_region (global_id p) (m_regions t) with
    | Some (mkRegion _ u GlobalData Live) => (u =? hi) && HeapCheck.every p hi (matches m t)
    | _ => false end) ps.

Theorem consistent data hs s ps p ws vs : check data hs s ps = true ->
  In (p,ws) ps -> In (p,vs) ps -> ws = vs.
Proof.
  unfold check. cbv zeta. rewrite forallb_forall. intros All W V.
  specialize (All _ W). rewrite !andb_true_iff in All. destruct All as [[[Agree _] _] _].
  apply forallb_forall with (x:=(p,vs)) in Agree; [|exact V].
  unfold agrees in Agree. rewrite Z.eqb_refl in Agree. destruct (list_eq_dec _ _ _); congruence.
Qed.

(** A pointer anywhere in the combined shadow map can name the table.
    The loader takes its [[capability]] from the target's row, so the
    read-only flag there rules out a writable alias at every address. *)
Lemma clean data hs s p : ColdAliases.flag data (global_id p) = true ->
  Marked.clean_aux (ColdPermission.mark p) (memory data hs s).
Proof.
  intros Read a. destruct (ColdAliases.shadow data hs s a) as [Reg Flag].
  destruct (m_aux (memory data hs s) a); try exact I;
    destruct Reg as (r & At & Kind); exists r; split; [exact At| |exact At|];
    split; [exact Kind| |exact Kind|]; intro Eq; subst; [|reflexivity].
  change (ColdAliases.flag data (global_id p) = false) in Flag. congruence.
Qed.

(** Each caller can start from the same memory. Its proof uses the
    bytes and shadows of its own table and the permissions of all
    the others. Neither memory contains an atomic cell. *)
Theorem root data hs s ps p ws :
  let t := logical data hs s ps in let m := FrozenCold.logical data hs s (Some (p,ws)) in
  check data hs s ps = true -> In (p,ws) ps ->
  m_regions t = m_regions m /\ Marked.clean_aux (ColdPermission.mark p) t /\
  (forall x, ColdContents.cell m p x -> ColdContents.same m t x).
Proof.
  intros t m Test Member. unfold check in Test. cbv zeta in Test.
  apply forallb_forall with (x:=(p,ws)) in Test; [|exact Member].
  rewrite !andb_true_iff in Test. destruct Test as [[[_ Read] _] Compare].
  assert (Rows : m_regions t = m_regions m).
  { unfold t,m. rewrite regions. symmetry. apply FrozenCold.regions. }
  split; [exact Rows|]. split; [now apply clean|].
  intros x [_ (r & [At [Kind Life]] & Range)]. fold t m in Compare.
  rewrite Rows,At in Compare. destruct r as [b u k l]. cbn [r_kind r_life r_end] in Kind,Life,Range.
  subst k l. apply andb_true_iff in Compare as [End All]. apply Z.eqb_eq in End. subst u.
  pose proof (HeapCheck.at_byte _ _ _ All x Range) as Hit. unfold matches in Hit.
  apply andb_true_iff in Hit as [Byte Cap]. split; [now apply Z.eqb_eq|].
  split; [now apply LocatedReuse.equal_cap|reflexivity].
Qed.

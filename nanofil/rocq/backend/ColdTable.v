(** The loader checks one table against every file that the linker can
    enter. The files need not name the table. Each check compares the
    file's aliases with the same read-only loader row. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Validate Identity.
From Backend Require Import Amd64Memory Amd64Published LocatedBindings LocatedMemory OpenIR LinkedIR
  HeapCheck Frozen FrozenCold ColdPublication ColdContents ColdPermission ColdWalk.
From Backend Require ColdAliases ColdExclusive ColdLinked ColdAddress EntryFinite EntryHeap
  Marked PrivateHeap Flavours LinkedRows.
Import ListNotations.
Local Open Scope Z_scope.

(** The extra word is an input to the check alone. It fixes the
    permission at the table identity without passing a new argument. *)
Definition aliases data p ge xs := ColdAliases.check data ge (WPtr (mkPtr p (Ro (global_id p))) :: xs).

Lemma sources data hs s patch p ge xs (f : func) : aliases data p ge xs = true ->
  Marked.sources_ok (mark p) ge xs (logical data hs s patch).
Proof.
  intro Test. destruct (ColdAliases.sound data hs s patch ge _ EmptyString f (machine_of s) Test)
    as [S [flag Flags]].
  pose proof (proj2 (proj2 Flags) _ (or_introl eq_refl)) as Read.
  change (flag (global_id p) = true) in Read.
  assert (Move : forall k c, Marked.registered_cap (Flavours.policy true flag)
    (logical data hs s patch) k c -> Marked.registered_cap (mark p) (logical data hs s patch) k c).
  { intros k c. destruct c; try exact (fun x => x); intros (r & F & K & Flag);
      exists r; split; [exact F| |exact F|]; split; [exact K| |exact K|]; intro Eq; subst; auto.
    specialize (Flag eq_refl). congruence. }
  destruct (proj2 (Flavours.split_sources true flag _ _ _) (conj S (fun _ => Flags))) as (G & Aux & Args).
  split; [intros q I; apply Move; now apply G|]. split; [intro a; exact (Move _ _ (Aux a))|].
  intros q I. apply Move. apply Args. now right.
Qed.

(** The first caller installs the table once. A nested caller starts
    with the permissions and the memory that its parent passed on. *)
Lemma initial data hs s frames gs md resolve table n its p extra ge f xs fr fuel L :
  let m := logical data hs s (Some (p,map (target resolve) its)) in
  let first := mkConfig fr [] m fuel in
  start data hs s frames gs md resolve table n its p = true ->
  aliases data p ge xs = true ->
  (forall src name dst g, L src name = Some (dst,g) -> aliases data p dst [] = true) ->
  PrivateHeap.registered extra m -> valid (ge_module ge) = Some true -> In (IFunc f) (ge_module ge) ->
  call_frame f xs = Some fr -> state_form (ge_module ge) first ->
  catalog p L m /\ cursor p extra ge m first.
Proof.
  intros m first Test Main Files Roots V Member Frame Form.
  unfold start in Test. cbv zeta in Test. fold m in Test.
  destruct (regions data hs s (Some (p,map (target resolve) its))) as [Fresh Rows]. fold m in Fresh,Rows.
  unfold test_array,cold in Test. cbv zeta in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[_ [[[[[[_ Source] _] _] _] _] _]] _].
  destruct (bounds _ _ _ Source) as (_ & r & At & Kind & _).
  assert (G : catalog p L m).
  { split; [now exists r|]. intros src name dst g Link.
    exact (proj1 (sources data hs s (Some (p,map (target resolve) its)) p dst [] g (Files _ _ _ _ Link))). }
  split; [exact G|].
  { destruct (sources data hs s (Some (p,map (target resolve) its)) p ge xs f Main) as (Globals & Aux & Args).
    split.
    - split; [apply EntryFinite.canonical|]. split; [exact Form|]. split; [|exact (private p _ _ Roots (proj1 G))].
      split; [|constructor]. split.
      + exact (conj Globals (conj Aux (fun _ H => False_rect _ H))).
      + split; [|constructor]. assert (All : Forall (Marked.clean (mark p) m) xs).
        { apply Forall_forall. intros [a|q|a b] I; [exact Logic.I|now apply Args|exact Logic.I]. }
        exact (Marked.clean_packet _ _ _ _ _ _ All All Frame).
    - split; [split; [exact (ColdAddress.packet p _ _ (xs,xs) _ V Member Frame)|constructor]|].
      split; [|apply ColdContents.refl]. eapply (LinkedRows.enter_book m m [] f (xs,xs) fr); [|exact Frame].
      apply LinkedRows.begin_book; [|intros b (? & [] & _)].
      intros b obj F Dead. pose proof (proj1 Fresh _ _ F). congruence. }
Qed.

(** A compiled call can change the stack and allocate new objects.
    The linked path preserves the table's live region and the bytes
    that the initial scan assigned exclusively to that region. *)
Lemma carried data hs s frames gs md resolve table n its p last :
  let m := logical data hs s (Some (p,map (target resolve) its)) in
  start data hs s frames gs md resolve table n its p = true ->
  ColdExclusive.check (map region_of data) p (p + 8 * Z.of_nat (length its)) = true ->
  ColdContents.preserves p m last -> contents last p resolve its.
Proof.
  intros m Test Scan [Keep Same].
  unfold start in Test. cbv zeta in Test. fold m in Test.
  destruct (regions data hs s (Some (p,map (target resolve) its))) as [Fresh Rows]. fold m in Fresh,Rows.
  pose proof (cold_contents _ _ _ _ _ _ _ _ _ Test Fresh) as Slots.
  unfold test_array,cold in Test. cbv zeta in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[_ [[[[[[_ Source] Size] _] _] _] _]] _]. apply Z.eqb_eq in Size.
  destruct (bounds _ _ _ Source) as (_ & r & At & Kind & Life & End).
  pose proof (ColdExclusive.sound m p (p + 8 * Z.of_nat (length its)) r At ltac:(lia) ltac:(now rewrite Rows)) as Own.
  intros i x Hit. destruct (Slots i x Hit) as [(obj & F & Pos) [Value [Cap [Plain (leaf & LiveLeaf)]]]].
  rewrite At in F. injection F as <-.
  assert (Live : live_global m (global_id p) r) by (unfold live_global; auto).
  assert (Inside : (i < length its)%nat) by (apply nth_error_Some; congruence).
  assert (Bytes : forall j, 0 <= j < 8 -> same m last (p + 8 * Z.of_nat i + j)).
  { intros j Range. apply Same. unfold pointer_position in Pos. split; [apply Own; lia|].
    exists r. split; [exact Live|lia]. }
  specialize (Bytes 0 ltac:(lia)) as Head. rewrite Z.add_0_r in Head.
  destruct Head as [_ [Aux Atomic]]. split.
  - exists r. split; [exact (proj1 (Keep _ _ Live))|exact Pos].
  - split; [rewrite <- Value; apply read_at_agree; intros j J; exact (proj1 (Bytes j J))|].
    split; [unfold aux_at; now rewrite Aux|]. split.
    + now rewrite Atomic by exact (proj2 (proj2 Pos)).
    + exists leaf. exact (Keep _ _ LiveLeaf).
Qed.

(** The entry file can use the loader's memory directly. Each step
    of the framed execution preserves its table until the cut. *)
Theorem at_cut data hs s frames gs md resolve table n its p extra ge f xs fr fuel L last :
  let m := logical data hs s (Some (p,map (target resolve) its)) in
  let first := mkConfig fr [] m fuel in
  start data hs s frames gs md resolve table n its p = true ->
  ColdExclusive.check (map region_of data) p (p + 8 * Z.of_nat (length its)) = true ->
  aliases data p ge xs = true ->
  (forall src name dst g, L src name = Some (dst,g) -> aliases data p dst [] = true) ->
  PrivateHeap.registered extra m -> valid (ge_module ge) = Some true -> In (IFunc f) (ge_module ge) ->
  ge_free ge = free_res -> canonical_environment ge -> ColdLinked.targets L ->
  call_frame f xs = Some fr -> state_form (ge_module ge) first ->
  open_reachable (ColdLinked.framed extra L) ge first last -> contents (c_mem last) p resolve its.
Proof.
  intros m first Test Scan Main Files Roots V Member Free Env Targets Frame Form Run.
  destruct (initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Test Main Files Roots V Member Frame Form) as [G Start].
  destruct (ColdWalk.path p extra L _ ge m _ _ V Free Env (ColdLinked.returns extra L p Targets) G Run Start)
    as (_ & _ & _ & Keep).
  exact (carried _ _ _ _ _ _ _ _ _ _ _ _ Test Scan Keep).
Qed.

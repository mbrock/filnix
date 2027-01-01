(** Promotion replaces a load by a copy of the last value stored in
    its slot. We therefore check the names of globals in stores as
    well as in pointer copies. Temporary names remain unrestricted. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Transport Cfg.
From Backend Require Import Order Pizlonate TermCfg Escape Promote GetterSource GetterCopies Amd64Compiled.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Section Names.
Variable N : term -> Prop.
Definition operand v := forall n, dvalue v = Some (Global n) -> N n.
Definition input i := original N i /\ forall w v a, store_parts i = Some (w,v,a) -> operand v.

Lemma single d k o v : operand v -> input (let_term d k o [v]).
Proof.
  intro V. split; [|intros; discriminate]. intros x n E. cbn [let_term dinst map_option] in E.
  destruct (dtmp d), (dclass k), (dop o), (dvalue v) eqn:D; try discriminate.
  injection E as _ _ _ ->. now apply V.
Qed.
Lemma binary d k o v w : input (let_term d k o [v;w]).
Proof.
  split; [|intros; discriminate]. intros x n E. cbn [let_term dinst map_option] in E.
  destruct (dtmp d), (dclass k), (dop o), (dvalue v), (dvalue w); discriminate.
Qed.
Lemma stored k v a : operand v -> input (store_term k v a).
Proof.
  intro V. split; [|intros w u b E; now injection E as _ <- _]. intros x n E.
  cbn [store_term dinst] in E. repeat match type of E with (match ?t with _ => _ end) = _ => destruct t end; discriminate.
Qed.

Lemma split_one splits addrs counts fuel k i n : input i ->
  Forall input (fst (split_inst splits addrs counts fuel k i n)).
Proof.
  intro I. unfold split_inst. destruct (store_parts i) as [[[w v] a]|] eqn:S.
  - destruct (_ && _); [|now constructor]. repeat apply Forall_cons; auto using binary, stored.
    + apply stored. exact (proj2 I _ _ _ S).
    + apply stored. intros x E. discriminate.
  - destruct (load_parts i) as [[[[d kl] t] x]|]; [|now constructor].
    destruct (_ && _); [|now constructor]. repeat apply Forall_cons; auto using binary;
      apply single; intros u E; discriminate.
Qed.

(** Promotion splits wide accesses and then renames slots along the
    dominator tree. Both passes keep an instruction property if the
    replacements they emit have it. *)
Section Traversal.
Variable keep : term -> Prop.
Hypothesis split_step : forall splits addrs counts fuel k i n, keep i ->
  Forall keep (fst (split_inst splits addrs counts fuel k i n)).
Hypothesis store_value : forall i w v a, keep i -> store_parts i = Some (w,v,a) -> operand v.
Hypothesis load_step : forall d k t op v, load_op t k = Some op -> operand v -> keep (let_term d k op [v]).
Hypothesis shift_step : forall d v w, keep (let_term d (TAtom "w") (TAtom "shr") [v;w]).

Lemma split_all filc splits addrs counts fuel bs : Forall (holds keep) bs ->
  Forall (holds keep) (fst (split_words filc splits addrs counts fuel bs)).
Proof.
  intro A. unfold split_words. cbn [fst]. unfold rev'. rewrite <- rev_alt. apply Forall_rev.
  eapply folded with (P:=holds keep) (Q:=fun st => Forall (holds keep) (fst st)); [|exact A|constructor].
  intros st b H B. constructor; [|exact H]. unfold holds. cbn [tb_insts]. rewrite <- rev_alt. apply Forall_rev.
  eapply folded with (P:=keep) (Q:=fun st => Forall keep (fst st)); [|exact B|constructor].
  intros s i G I. cbn [fst]. rewrite rev_append_rev,Forall_app. split; [apply Forall_rev,split_step; exact I|exact G].
Qed.

Lemma zeros cur vs : table operand cur ->
  table operand (fold_left (fun c v => nm_add v (const_term 0) c) vs cur).
Proof.
  intro C. eapply folded with (P:=fun _ => True); [|apply Forall_forall; auto|exact C].
  intros. apply add; [assumption|intros n E; discriminate].
Qed.

Definition state (r : nmap term * list term) := table operand (fst r) /\ Forall keep (snd r).
Lemma rename slots alloc cur i : table operand cur -> keep i -> success state (inst_renamed slots alloc cur i).
Proof.
  intros C I. unfold inst_renamed. assert (K : state (cur,[i])) by (split; [exact C|now constructor]).
  destruct (let_parts i) as [[[[d k] o] vs]|].
  - destruct (if is_alloc o then _ else _); [split; [apply zeros; exact C|constructor]|].
    destruct (existsb _ _); [split; [exact C|constructor]|]. destruct (load_parts i) as [[[[u kl] t] x]|]; [|exact K].
    destruct (nm_find x slots) as [[var shift]|]; [|exact K]. destruct (nm_find var cur) eqn:V; [|exact Logic.I].
    destruct (load_op _ _) eqn:Op; [|exact Logic.I]. destruct (Z.eqb shift 0).
    + split; [exact C|constructor; [eapply load_step; [exact Op|exact (C _ _ V)]|constructor]].
    + match goal with |- success _ (match ?p with _ => _ end) => destruct p end; [|exact Logic.I].
      split; [exact C|]. constructor; [apply shift_step|]. constructor; [|constructor].
      eapply load_step; [exact Op|intros n E; discriminate].
  - destruct (store_parts i) as [[[w v] a]|] eqn:S; [|exact K]. destruct (tmp_name a) as [|x [|]]; try exact K.
    destruct (nm_find x slots) as [[var shift]|]; [|exact K]. split; [apply add; [exact C|eapply store_value; eassumption]|constructor].
Qed.

Definition good (r : renamed) := holds keep (fst r).
Definition valid (block : name -> nmap term -> option (nmap term * renamed)) :=
  forall l cur, table operand cur -> success (fun r => table operand (fst r) /\ good (snd r)) (block l cur).
Lemma block_ok slots alloc phi by_label succs : table (holds keep) by_label ->
  valid (block_renamed slots alloc phi by_label succs).
Proof.
  intros B l cur C. unfold block_renamed. destruct (nm_find l by_label) as [b|] eqn:F; [|exact I].
  match goal with |- success _ (match ?run with _ => _ end) =>
    assert (R : success state run); [|destruct run as [r|]; [|exact I]] end.
  - eapply folded with (P:=keep); [|exact (B _ _ F)|].
    + intros [s|] i H G; [|exact I]. destruct H as [M A]. pose proof (rename slots alloc _ _ M G) as V.
      cbn beta iota zeta. destruct (inst_renamed _ _ _ _) as [o|]; [|exact I]. destruct V as [T L].
      split; [exact T|]. cbn [snd]. rewrite rev_append_rev,Forall_app. split; [now apply Forall_rev|exact A].
    + split; [|constructor]. cbn [fst]. eapply folded with (P:=fun _ => True); [|apply Forall_forall; auto|exact C].
      intros. apply add; [assumption|intros n E; discriminate].
  - destruct (nm_find l succs); [|exact I]. destruct R as [T A]. split; [exact T|].
    unfold good,holds,rev'. cbn [fst snd tb_insts]. rewrite <- rev_alt. now apply Forall_rev.
Qed.

Lemma subtree fuel block kids l cur done : valid block -> table operand cur -> Forall good done ->
  success (Forall good) (subtree_renamed fuel block kids l cur done).
Proof.
  intro B. revert l cur done. induction fuel as [|fuel IH]; intros l cur done C D; [exact I|].
  cbn [subtree_renamed]. pose proof (B l cur C) as R. destruct (block l cur) as [r|]; [|exact I].
  destruct (nm_find l kids); [|exact I]. destruct R as [T G].
  eapply folded with (P:=fun _ => True); [|apply Forall_forall; auto|now constructor].
  intros [d|] k A _; [now apply IH|exact I].
Qed.

Lemma roots rs addrs counts fuel bs g idom ys : Forall (holds keep) bs ->
  promote_roots rs addrs counts fuel bs g idom = Some ys -> Forall (holds keep) ys.
Proof.
  intro A. unfold promote_roots.
  match goal with |- context [Liveness.live_rounds ?k ?step ?m] => generalize (Liveness.live_rounds k step m) end.
  intros live E.
  destruct (snd live); [discriminate|].
  destruct (cfg_frontiers _ _); [|discriminate]. destruct (map_option _ _) eqn:P; [|discriminate].
  destruct (dom_children _ _); [|discriminate].
  match type of E with context [subtree_renamed ?f ?b ?k ?l ?z []] =>
    set (block := b) in *; set (zero := z) in *;
    assert (B : valid block) by (apply block_ok, build, Forall_map; exact A);
    assert (Z : table operand zero) by (apply zeros, empty);
    pose proof (subtree f block k l zero [] B Z (Forall_nil _)) as R;
    destruct (subtree_renamed f block k l zero []) as [reached_bs|]; [|discriminate] end.
  match type of E with (match ?run with _ => _ end) = _ =>
    assert (All : success (Forall good) run); [|destruct run as [all|]; [|discriminate]] end.
  - refine (folded _ _ _ _ _ _ A R). intros [done|] b H _; [|exact I]. cbn beta iota zeta.
    destruct (nm_mem _ _); [exact H|]. pose proof (B (tb_label b) zero Z) as U.
    destruct (block _ _) as [r|]; [|exact I]. constructor; [exact (proj2 U)|exact H].
  - refine (mapped _ _ _ _ _ _ A E). intros b y _ Y.
    match type of Y with context [nm_find ?l (nm_of_list ?ps)] =>
      assert (M : table (holds keep) (nm_of_list ps)) by (apply build,Forall_map; exact All);
      destruct (nm_find l (nm_of_list ps)) eqn:F; [|discriminate] end.
    injection Y as <-. exact (M _ _ F).
Qed.

Lemma promote filc params bs ys : Forall (holds keep) bs ->
  promote_blocks filc params bs = Some ys -> Forall (holds keep) ys.
Proof.
  intros A E. unfold promote_blocks in E. destruct (calls_setjmp _); [now injection E as <- |].
  destruct (negb _); [now injection E as <- |]. destruct (promotable _ _ _) as [an|]; [|discriminate].
  match type of E with (match ?split with _ => _ end) = _ =>
    destruct split as [[[bs' an']|]|] eqn:S; [| |discriminate] end.
  1: assert (H : Forall (holds keep) bs').
    { destruct (split_roots _ _ _) as [|r rs]; [discriminate|].
      match type of S with (match ?test with _ => _ end) = _ => destruct test; [|discriminate] end.
      destruct (promotable _ _ _); [|discriminate]. destruct (_ && _); [|discriminate].
      injection S as <- _. now apply split_all. }
  1: clear A; rename H into A.
  all: destruct (an_roots _) as [|r rs]; [now injection E as <- |];
    match type of E with (match ?test with _ => _ end) = _ => destruct test as [[g idom]|] end;
    [eapply roots; eassumption|now injection E as <-].
Qed.
End Traversal.

Lemma forget src : source N input src -> source N (original N) src.
Proof.
  destruct src as [| |f [|[| | |items] [|]]|]; try easy. cbn [source]. apply Forall_impl.
  intros [| |h [|n [|lk [|r [|ps [|[| | |bs] [|]]]]]]|]; try easy.
  intros H F. destruct (H F) as [Name A]. split; [exact Name|]. eapply Forall_impl; [|exact A].
  intros [| |g [|lab [|ph [|[| | |ins] [|j [|]]]]]|]; try easy.
  cbn [in_block]. apply Forall_impl. intros i [I _]. exact I.
Qed.

Theorem final mode src md : source N input src -> final_module mode src = Some md -> result N md.
Proof.
  intros H E. unfold final_module in E. destruct (promote_module src) eqn:P; [|discriminate].
  destruct (Copy.copy_module _) eqn:C; [|discriminate].
  refine (checked N mode _ _ (pass N _ _ _ _ (copies _ (instruction N)) (forget _ (pass N _ _ _ _ _ H P)) C) E).
  apply promote; [exact split_one| | |].
  - intros i w v a I. exact (proj2 I w v a).
  - intros d k ty op v _. apply single.
  - intros. apply binary.
Qed.
End Names.

(** Splitting a word introduces shifts, arithmetic and ordinary loads
    and stores. Reading a promoted slot needs only a copy or an extension. *)
Lemma unstaged_split splits addrs counts fuel k i n : unstaged i ->
  Forall unstaged (fst (split_inst splits addrs counts fuel k i n)).
Proof.
  intro H. unfold split_inst. destruct (store_parts i) as [[[w v] a]|].
  - destruct (_ && _); [repeat constructor|now constructor].
  - destruct (load_parts i) as [[[[d kl] t] x]|]; [|now constructor].
    destruct (_ && _); [|now constructor]. repeat constructor; cbn; intuition discriminate.
Qed.

Lemma unstaged_load d k t op v : load_op t k = Some op -> unstaged (let_term d k op [v]).
Proof.
  destruct t; try discriminate. cbn [load_op]. intro E.
  repeat match type of E with (if ?b then _ else _) = _ => destruct b; try discriminate end;
    injection E as <-; cbn; intuition discriminate.
Qed.

Theorem unstaged_passes N src mid dst : source N unstaged src -> promote_module src = Some mid ->
  Copy.copy_module mid = Some dst -> source N unstaged dst.
Proof.
  intros H P C. refine (unstaged_copy N _ _ (pass N _ _ _ _ _ H P) C).
  apply (promote (fun _ => True) unstaged); [exact unstaged_split| | |].
  - intros i w v a _ _ n _. exact I.
  - intros d k t op v E _. exact (unstaged_load d k t op v E).
  - intros. exact I.
Qed.

(** The optimizing frontend has already promoted local objects. The
    other path promotes them here. In either case we can recover the
    module just before the first check optimization runs. *)
Theorem before_optimization (opt : bool) mode src md : source (fun _ => True) unstaged src ->
  (if opt then checked_final else final_module) mode src = Some md ->
  exists initial, FreshChecks.unstaged_checks_module initial = true /\ md = Checks.checks_module mode initial.
Proof.
  intros U Final.
  assert (Copied : exists dst, source (fun _ => True) unstaged dst /\ checked_final mode dst = Some md).
  { destruct opt; [now exists src|]. unfold final_module in Final.
    destruct (promote_module src) eqn:P; [|discriminate]. destruct (Copy.copy_module _) eqn:C; [|discriminate].
    eexists. split; [exact (unstaged_passes _ _ _ _ U P C)|exact Final]. }
  destruct Copied as (dst & Clean & Run). unfold checked_final in Run.
  destruct (pizlonate_module dst) eqn:R; [|discriminate]. destruct (decode_module _) eqn:D; [|discriminate].
  injection Run as <-. eexists. split; [exact (before_checks _ _ _ Clean R D)|reflexivity].
Qed.

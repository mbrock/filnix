(** A file finds a global object in one of two ways. It reads a pair
    of words at a private label or calls a [[getter]] in another file.
    The loader can check the labels directly. For each import it can
    supply an input on which the modeled getter returns the promised
    address and permissions. The runtime still owes its contract on
    every call the program actually makes. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Step Amd64Procedure Amd64Checks Gimso SelectRuntime.
From Backend Require ImageEnvironment.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** Both registers must name the same payload. Its header must describe
    live data, and the read-only bit must agree with the caller's view.
    The link contract does not prescribe the object's length, so we
    take its end address from the header. *)
Definition returned t b flag :=
  (get_reg S64 RAX t =? b) && (get_reg S64 RDX t =? b) &&
  (16 <=? b) && (b <? 2^48) && (b mod 2 =? 0) &&
  accessible S64 (b-16) t && accessible S64 (b-8) t && accessible S8 (b-2) t &&
  negb (Z.testbit (read_at S8 (bytes t) (b-2)) 2) &&
  Bool.eqb (Z.testbit (read_at S8 (bytes t) (b-2)) 1) flag &&
  (Z.land (read_at S64 (bytes t) (b-8)) special_type_mask =? 0).

Lemma result t b flag : returned t b flag = true <->
  exists obj, get_reg S64 RAX t = b /\ get_reg S64 RDX t = b /\
    header_at (set_reg S64 RCX b t) b obj flag /\ r_kind obj = GlobalData /\ r_life obj = Live.
Proof.
  unfold returned. rewrite !andb_true_iff,!Z.eqb_eq,Z.leb_le,Z.ltb_lt,negb_true_iff,Bool.eqb_true_iff.
  split.
  - intros [[[[[[[[[[A D] L] U] E] M] N] P] F] R] Tag].
    exists (mkRegion (global_id b) (read_at S64 (bytes t) (b-16)) GlobalData Live).
    split; [exact A|]. split; [exact D|]. split; [|easy].
    constructor; try assumption; try reflexivity; try discriminate.
    + rewrite get_set_reg_same by lia. apply wrap_small. change (0 <= b < 2^64). lia.
    + now split.
  - intros (obj & A & D & H & _ & LiveObj).
    destruct H as [_ [L U] M _ P F R _ E N Tag]. unfold live_bit in F. rewrite LiveObj in F.
    repeat split; assumption.
Qed.

Definition matches (x : option Z) y := match x with Some z => z =? y | None => false end.
Lemma matches_ok x y : matches x y = true <-> x = Some y.
Proof. destruct x; [unfold matches; rewrite Z.eqb_eq; split; congruence|easy]. Qed.

Definition binding w rt (sample : name -> machine) n :=
  match data_cache w n with
  | None => true
  | Some (g,flag) => let b := payload_base g in
    if existsb (name_eqb n) (imported_data_names w) then
      negb (imported w n) &&
      match function_lower w n, call_helper rt (getter_symbol (name_text n)) (sample n) with
      | None,Some t => returned t b flag
      | _,_ => false end
    else let gp := ".LpizlonatedGP_" ++ name_text n in
      matches (linked_word rt gp 0) (address g) && matches (linked_word rt gp 8) (address g+8) &&
      matches (symbol_address rt (data_object_symbol (name_text n))) (b-16) &&
      (16 <=? b) && (b <? 2^48)
  end.

Definition check T i w rt sample := forallb (fun p => binding w rt sample (fst p))
  (ImageEnvironment.caches T i).

Theorem sound T i w rt sample : data_cache w = ImageEnvironment.cache_at T i ->
  check T i w rt sample = true -> data_links w rt.
Proof.
  unfold check. rewrite forallb_forall. intros Table All n g flag Row.
  pose proof Row as Hit. rewrite Table in Hit. unfold ImageEnvironment.cache_at in Hit.
  destruct (filter _ _) as [|[k p] [|x xs]] eqn:E; try discriminate.
  assert (I : In (k,p) (filter (fun r => name_eqb n (fst r)) (ImageEnvironment.caches T i)))
    by (rewrite E; now left).
  apply filter_In in I as [I Key]. apply term_eqb_eq in Key. specialize (All _ I).
  rewrite <- Key in All. unfold binding in All. rewrite Row in All. cbv zeta in All |- *.
  destruct (existsb _ _) eqn:External.
  - rewrite andb_true_iff,negb_true_iff in All. destruct All as [NotFn Test].
    destruct (function_lower w n) eqn:Lower; [discriminate|].
    destruct (call_helper _ _ _) as [t|] eqn:Call; [|discriminate].
    apply result in Test as (obj & A & D & H & Kind & Life).
    split; [exact (lower_range _ _ _ _ H)|]. split; [exact NotFn|]. split; [reflexivity|].
    exists (sample n),t,obj. auto 6.
  - rewrite !andb_true_iff,!matches_ok,Z.leb_le,Z.ltb_lt in All. tauto.
Qed.

(** Each imported name may need a different input. The inventory is
    finite, so we can collect all the witnesses without an axiom of
    choice. Repeated names use the same lookup and the same input. *)
Theorem exact_check T i w rt : data_cache w = ImageEnvironment.cache_at T i ->
  ((exists sample, check T i w rt sample = true) <-> data_links w rt).
Proof.
  intro Table. split; [intros [s Ok]; exact (sound _ _ _ _ s Table Ok)|].
  intro Links. unfold check. set (rows := ImageEnvironment.caches T i).
  induction rows as [|[n p] rows IH].
  - exists (fun _ => ImageEnvironment.witness 0 false). reflexivity.
  - destruct IH as [s All]. cbn [forallb fst].
    destruct (data_cache w n) as [[g flag]|] eqn:Row.
    2: { exists s. unfold binding at 1. now rewrite Row. }
    specialize (Links n g flag Row). cbv zeta in Links.
    destruct (existsb _ _) eqn:External.
    + destruct Links as (_ & NotFn & Lower & u & t & obj & Call & H).
      exists (fun k => if name_eqb k n then u else s k).
      assert (Good : returned t (payload_base g) flag = true) by (apply result; now exists obj).
      apply andb_true_iff. split.
      * unfold binding. now rewrite Row,External,NotFn,Lower,term_eqb_refl,Call,Good.
      * rewrite forallb_forall in All |- *. intros [k q] I. specialize (All _ I).
        cbn [fst]. unfold binding. destruct (name_eqb k n) eqn:Eq; [|exact All].
        apply term_eqb_eq in Eq. subst k. now rewrite Row,External,NotFn,Lower,Call,Good.
    + exists s. apply andb_true_iff. split; [|exact All]. unfold binding. rewrite Row,External.
      rewrite !andb_true_iff,!matches_ok,Z.leb_le,Z.ltb_lt. tauto.
Qed.

(** A bit field shares its storage with other fields. The lowerer reads
    the containing word, replaces some bits and writes the word back.
    We track global names through that sequence and through the retry
    loop that implements an atomic update. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerBuiltins CLower
  CGlobalTerms CLowerGlobals CLowerScope CGlobalState CGlobalEmit CGlobalFrame CGlobalMemory.
From Frontend Require CScopeMemory CScopeHelpers CScopeCalls CGlobalParams.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Opaque l_offset l_let l_label l_here l_fresh.

Lemma member a t n c s : clean a -> result (fun p => clean (fst p)) s (member_lv a t n c s).
Proof.
  intro A. apply lift; [apply CScopeCalls.member|]. intros [H _] x u.
  unfold member_lv. destruct t; try discriminate.
  all: destruct (member_type_offset _ _ _) as [[ty off]|];
    [take; intros [= <- <-]; now split|destruct (smap_find _ _) as [[]|]; discriminate].
Qed.

Lemma load t a c s : clean a -> result value s (loaded_val t a c s).
Proof.
  intro A. apply lift; [apply CScopeMemory.load|]. intros [H _] [x ty] u.
  exact (CGlobalMemory.load CGlobalParams.slot t a c s H A x ty u).
Qed.
Lemma abi t v s : clean v -> result clean s (abi_source t v s).
Proof.
  intro V. apply lift; [apply CScopeMemory.abi|]. intros [H _].
  exact (CGlobalMemory.abi CGlobalParams.slot t v s H V).
Qed.
Lemma arm t v s : clean v -> result clean s (arm_value t v s).
Proof.
  intro V. apply lift; [apply CScopeMemory.arm|]. intros [H _].
  exact (CGlobalMemory.arm CGlobalParams.slot t v s H V).
Qed.

Lemma shifted k o v n s : good s -> clean v ->
  clean (fst (l_shifted k o v n s)) /\ good (snd (l_shifted k o v n s)).
Proof.
  intros [H S] V. pose proof (CScopeHelpers.shifted k o v n s) as E.
  unfold CScopeMemory.unchanged in E. unfold good, safe. rewrite E.
  unfold l_shifted. destruct (n =? 0); [now auto|]. take. now auto.
Qed.
Local Opaque l_shifted.

Lemma put k o vs s : good s -> clean o -> Forall clean vs ->
  clean (fst (l_let k o vs s)) /\ good (snd (l_let k o vs s)).
Proof.
  intros [H S] O V. destruct (let_value k o vs s H O V) as [A B].
  split; [exact A|]. split; [exact B|]. unfold safe. rewrite (CScopeMemory.put k o vs s). exact S.
Qed.
Ltac assign := match goal with |- context [l_let ?k ?o ?vs ?s] =>
  take_pair (l_let k o vs s) (put k o vs s ltac:(assumption) ltac:(assemble)
    ltac:(try unfold ir_const; assemble)) end.

Ltac shift := match goal with |- context [l_shifted ?k ?o ?v ?n ?s] =>
  take_pair (l_shifted k o v n s) (shifted k o v n s ltac:(assumption) ltac:(assumption)) end.

Lemma fetch t a c s : clean a -> result clean s (load_typed t a c s).
Proof.
  intro A. apply lift; [apply CScopeMemory.typed|]. intros [H _]. now apply typed.
Qed.

Lemma save t v a s : clean v -> clean a -> result any s (store_typed t v a s).
Proof.
  intros V A. apply lift; [apply CScopeMemory.store|]. intros [H _] x u E.
  split; [exact I|exact (store _ _ _ _ H V A _ _ E)].
Qed.

Section Fields.
Hypothesis convert : forall v t s, value v -> result value s (convert_val v t s).

Lemma extended t w v s : clean v -> result value s (bits_extended t w v s).
Proof.
  intros V H x u. unfold bits_extended. destruct (type_class t), (int_info t) as [[sz sg]|]; try discriminate.
  shift. apply convert; assumption.
Qed.

Lemma read_place p c s : place p -> result value s (place_read p c s).
Proof.
  intros P H x u. destruct p as [a t|a t|a t pos w]; cbn [place] in P; cbn [place_read]; try discriminate.
  - destruct t; try solve [now apply load]; try solve [intros [= <- <-]; now split].
    all: try (destruct (complex_type _) ; [intros [= <- <-]; now split|]).
    all: destruct (load_typed _ _ _ _) eqn:E; [intros [= <- <-]; exact (fetch _ _ _ _ P H _ _ E)|discriminate].
  - destruct (load_typed _ _ _ _) eqn:E; [|discriminate].
    destruct (fetch _ _ _ _ P H _ _ E). destruct (type_class _); [|discriminate].
    shift. apply extended; assumption.
Qed.

Lemma loaded p t c s : place p -> result value s (place_loaded p t c s).
Proof.
  intros P H x u. destruct p as [a ty|a ty|a ty pos w]; cbn [place_loaded]; try discriminate.
  - destruct ty; try solve [now apply load].
    destruct (loaded_val _ _ _ _) as [[v r] z|] eqn:E; [|discriminate].
    intros [= <- <-]. exact (load _ _ _ _ P H _ _ E).
  - apply read_place; assumption.
Qed.

Hypothesis converted : forall v t s, value v -> result value s (converted_val v t s).
Lemma write_place p v c s : place p -> value v -> result value s (place_write p v c s).
Proof.
  intros P V H x u. destruct p as [a t|a t|a t pos w]; cbn [place] in P; cbn [place_write]; try discriminate.
  - destruct (converted_val _ _ _) as [[y ty] r|] eqn:E; [|discriminate].
    destruct (converted _ _ _ V H _ _ E) as [Y G].
    destruct (store_typed _ _ _ _) eqn:D; [|discriminate]. intros [= <- <-].
    split; [exact Y|exact (proj2 (save _ _ _ _ Y P G _ _ D))].
  - destruct (convert_val _ _ _) as [[y ty] r|] eqn:E; [|discriminate].
    destruct (convert _ _ _ V H _ _ E) as [Y G]. cbn [value] in Y.
    destruct (load_typed _ _ _ _) as [z q|] eqn:F; [|discriminate].
    destruct (fetch _ _ _ _ P G _ _ F) as [Z B]. destruct (type_class _); [|discriminate].
    assign. shift. assign. assign.
    destruct (store_typed _ _ _ _) eqn:D; [|discriminate].
    match type of D with store_typed _ ?nw _ ?q0 = _ =>
      destruct (save t nw a q0 ltac:(assumption) P ltac:(assumption) _ _ D) end.
    shift. apply extended; assumption.
Qed.
End Fields.

(** An atomic aggregate fits in one machine word. The lowerer clears
    a temporary before copying the object so that padding cannot supply
    an operand to the atomic instruction. *)
Lemma copy t a b s : clean a -> clean b -> result any s (copy_object t a b s).
Proof.
  intros A B. apply lift; [apply CScopeMemory.copy|]. intros [H _] x u E.
  split; [exact I|exact (CGlobalMemory.copy _ _ _ _ H A B _ _ E)].
Qed.
Lemma temporary t s : result clean s (l_local_slot t s).
Proof.
  apply lift; [apply CScopeMemory.temporary|]. intros [H _]. exact (CGlobalParams.slot t 1 s H).
Qed.
Lemma atomic_word_value t p v c s : value v -> result clean s (atomic_su_word t p v c s).
Proof.
  destruct v as [a ty]. intros V G x u. unfold atomic_su_word. destruct (atomic_word _); [|discriminate].
  destruct (l_local_slot _ _) eqn:E; [|discriminate]. destruct (temporary _ _ G _ _ E) as [A H].
  destruct (store_typed _ _ _ _) eqn:D; [|discriminate].
  destruct (save _ (ir_const 0) _ _ ltac:(unfold ir_const; assemble) A H _ _ D) as [_ S].
  destruct (copy_object _ _ _ _) eqn:F; [|discriminate].
  destruct (copy _ _ _ _ V A S _ _ F). apply fetch; assumption.
Qed.
Lemma atomic_load t p a c s : clean a -> result value s (atomic_su_loaded t p a c s).
Proof.
  intros A G x u. unfold atomic_su_loaded. destruct (atomic_word _); [|discriminate].
  destruct (l_local_slot _ _) eqn:E; [|discriminate]. destruct (temporary _ _ G _ _ E) as [B H].
  destruct (load_typed _ _ _ _) eqn:D; [|discriminate]. destruct (fetch _ _ _ _ A H _ _ D) as [V S].
  destruct (store_typed _ _ _ _) eqn:F; [|discriminate]. intros [= <- <-].
  split; [exact B|exact (proj2 (save _ _ _ _ V B S _ _ F))].
Qed.
Local Opaque store_typed.
Lemma atomic t x a o s : clean x -> clean a -> result any s (atomic_stored t x a o s).
Proof.
  intros X A. apply lift; [apply CScopeCalls.atomic|]. intros [H _] y u.
  unfold atomic_stored. destruct t; try solve [match goal with |- LOk _ _ = _ -> _ =>
    intros [= _ <-]; split; [exact I|apply emit; [exact H|unfold ir_atomic_store; assemble]] end].
  all: destruct (store_typed _ _ _ _) eqn:E; [|discriminate];
    pose proof (store _ _ _ _ H X A _ _ E) as B; destruct (o =? 5); intros [= _ <-];
    split; first [exact I|exact B|apply emit; [exact B|unfold ir_fence; assemble]].
Qed.
Lemma aligned x c s : result any s (rmw_aligned x c s).
Proof.
  intros G y u. unfold rmw_aligned. destruct (type_size_align _ _) as [[w a]|];
    [destruct (underaligned_member_b _ _ _); [discriminate|]|]; intros [= _ <-]; split; first [exact I|exact G].
Qed.

(** The computation of the replacement can finish the loop header.
    The patch therefore searches both the current block and the blocks
    already emitted. Only the replacement edge introduces a new operand. *)
Lemma patch ll old new got s : clean got -> built s -> built (patch_rmw_phi ll old new got s).
Proof.
  intros G (D & I & P & A & C). unfold patch_rmw_phi.
  cbv zeta. match goal with |- context [@map (list Z * term) _ ?fn _] => set (fix_phi := fn) end.
  assert (M : forall ps, Forall clean (map snd ps) -> Forall clean (map snd (map fix_phi ps))).
  { intros ps H. rewrite Forall_map in H. rewrite Forall_map, Forall_map.
    eapply Forall_impl; [|exact H]. intros [os t] T. cbn [snd] in T.
    destruct t as [| |f [|d [|k [|[| | |es] [|]]]]|]; try exact T.
    unfold fix_phi. cbv beta iota zeta. destruct (String.eqb _ _); [|exact T].
    cbn [snd]. unpack. constructor; [intros; discriminate|assumption|].
    constructor; [assumption|]. constructor; [assumption|]. constructor; [|constructor].
    constructor. apply Forall_map. eapply Forall_impl; [|eassumption].
    intros e E. destruct e as [| |ef [|[|l| |] [|v [|]]]|]; try exact E.
    destruct (_ && _); [unfold ir_edge; assemble|exact E]. }
  cbv beta iota zeta. unfold built. cbn [fs_blocks fs_cur fs_build fs_computed_goto].
  split.
  - apply Forall_map. eapply Forall_impl; [|exact D]. intros [[[l ps] ins] [os j]] (B & F & J).
    cbv beta iota zeta. destruct (String.eqb _ _); split; [now apply M|now split|exact B|now split].
  - split; [exact I|]. split; [|now split]. destruct (fs_cur s) as [[l ps]|]; [|exact P].
    destruct (String.eqb _ _); [now apply M|exact P].
Qed.

Lemma bits b v s : good s -> clean v -> clean (fst (to_bits_v b v s)) /\ good (snd (to_bits_v b v s)).
Proof.
  intros H V. unfold to_bits_v. destruct b; [|now split].
  destruct (String.eqb _ _); apply put; assemble.
Qed.
Lemma from_bits b v s : good s -> clean v -> clean (fst (from_bits_v b v s)) /\ good (snd (from_bits_v b v s)).
Proof. intros H V. unfold from_bits_v. destruct b; [apply put; assemble|now split]. Qed.
Lemma compare_bits k a b s : good s -> clean a -> clean b ->
  clean (fst (cas_equal k a b s)) /\ good (snd (cas_equal k a b s)).
Proof.
  intros H A B. unfold cas_equal. destruct (String.eqb _ _); [assign; assign|]; apply put; assemble.
Qed.
Local Opaque to_bits_v from_bits_v cas_equal.

Lemma first_load t k b a s : good s -> clean a ->
  let p := if String.eqb t "p" then l_let "p" (TApp "atomic_load" [TAtom "p"]) [a] s
           else let '(v,u) := l_let k (TApp "load" [TAtom t]) [a] s in from_bits_v b v u in
  clean (fst p) /\ good (snd p).
Proof.
  intros H A. destruct (String.eqb _ _); [apply put; assemble|]. assign. apply from_bits; assumption.
Qed.

(** The arithmetic operations can emit more blocks. We only need their
    guarantees about the returned operand and the resulting state. *)
Section Update.
Hypothesis convert : forall v t s, value v -> result value s (convert_val v t s).
Hypothesis unary : forall o v c s, value v -> result value s (unary_op o v c s).
Hypothesis binary : forall o x y c s, value x -> value y -> result value s (binary_op o x y c s).

Lemma replacement o old v t c s : value old -> value v -> result value s (rmw_new o old v t c s).
Proof.
  intros O V G x u. unfold rmw_new.
  repeat lazymatch goal with
  | |- convert_val _ _ _ = _ -> _ => apply convert; assumption
  | |- (if ?b then _ else _) = _ -> _ => destruct b
  | |- (match rmw_binop_of ?op with _ => _ end) = _ -> _ => destruct (rmw_binop_of op); [|discriminate]
  | |- (match ?r with _ => _ end) = _ -> _ =>
    let K := fresh "K" in let E := fresh "E" in
    let F := lazymatch r with
      | binary_op ?op ?a ?b ?ctx ?st => constr:(binary op a b ctx st ltac:(assumption) ltac:(assumption) ltac:(assumption))
      | unary_op ?op ?a ?ctx ?st => constr:(unary op a ctx st ltac:(assumption) ltac:(assumption))
      | convert_val ?a ?ty ?st => constr:(convert a ty st ltac:(assumption) ltac:(assumption))
      end in
    pose proof F as K; destruct r eqn:E; [destruct (K _ _ eq_refl)|discriminate]
  end.
Qed.

Ltac advance op law scope :=
  let B := fresh "B" in let S := fresh "S" in let H := fresh "H" in
  match goal with G : good ?s |- context [op ?s] =>
    assert (H : good (snd (op s))) by
      (split; [apply law; exact (proj1 G)|unfold safe; rewrite (scope s); exact (proj2 G)]);
    destruct (op s) as [B S]; cbn [snd] in H; cbv beta iota zeta end.

Lemma modify t a o v c s : clean a -> value v ->
  result (fun p => value (fst p) /\ value (snd p)) s (rmw t a o v c s).
Proof.
  intros A V. apply lift; [apply CScopeHelpers.modify|]. intros G x u.
  unfold rmw. destruct (cas_repr t) as [[[ty k] b]|]; [|discriminate].
  destruct (type_class t) as [ku|]; [|discriminate].
  match goal with |- (let '(_,_) := ?r in _) = _ -> _ => take_pair r (first_load ty k b a s G A) end.
  advance l_here CGlobalEmit.here CScopeHelpers.here.
  advance l_label CGlobalEmit.label CScopeHelpers.label.
  advance l_label CGlobalEmit.label CScopeHelpers.label.
  match goal with H : good ?st |- context [l_fresh ?st] =>
    assert (Saved : safe (snd (l_fresh st))) by
      (unfold safe; rewrite (CScopeMemory.fresh_value st); exact (proj2 H));
    take_pair (l_fresh st) (CGlobalEmit.fresh st (proj1 H)); cbn [snd] in Saved end.
  match goal with |- context [rmw_new _ ?old _ _ _ ?st] =>
    assert (R : good st) by
      (split; [apply start_phi; [apply finish; [assumption|unfold ir_goto; assemble]|unfold ir_phi, ir_edge, ir_const; assemble]|
       unfold safe, operands; cbn [l_start_phi set_fs_cur fs_lscope]; rewrite CLowerScope.finish; exact Saved]);
    pose proof (replacement o old v t c st ltac:(assumption) V R) as K end.
  destruct (rmw_new _ _ _ _ _ _) as [[y z] q|]; [|discriminate].
  destruct (K _ _ eq_refl) as [Y Q]. cbn [value] in Y.
  do 2 match goal with |- context [to_bits_v b ?w ?r] =>
    take_pair (to_bits_v b w r) (bits b w r ltac:(assumption) ltac:(assumption)) end.
  assign.
  match goal with |- context [cas_equal k ?i ?j ?r] =>
    take_pair (cas_equal k i j r) (compare_bits k i j r ltac:(assumption) ltac:(assumption) ltac:(assumption)) end.
  match goal with |- context [from_bits_v b ?i ?r] =>
    take_pair (from_bits_v b i r) (from_bits b i r ltac:(assumption) ltac:(assumption)) end.
  advance l_here CGlobalEmit.here CScopeHelpers.here.
  intros [= <- <-]. split; [now split|]. apply start, finish; [apply patch; [assumption|]|unfold ir_branch; assemble].
  match goal with H : good ?r |- built ?r => exact (proj1 H) end.
Qed.
End Update.

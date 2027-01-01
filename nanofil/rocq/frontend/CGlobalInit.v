(** A local declaration can allocate storage, evaluate an array bound
    or run an initializer. We check the instructions that each step
    emits and the addresses passed from one step to the next. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerInit CLower
  CGlobalTerms CLowerGlobals CLowerScope CGlobalState CGlobalEmit CGlobalFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Opaque type_size_align elaborate_loc lookup_ordinary complete_array init_leaves decl_types.

Lemma slot_min t a s : result clean s (l_local_slot_min t a s).
Proof.
  intros [B S] x u E. assert (Safe : safe u) by (unfold safe,operands; now rewrite (local_slot _ _ _ _ _ E)).
  unfold l_local_slot_min in E. destruct (type_size_align _ _) as [[sz al]|]; [|discriminate].
  pose proof (fresh _ B) as H. destruct (l_fresh s) as [d st]. destruct H as [D U].
  cbn [fst snd] in D,U. injection E as <- <-. split; [exact D|]. split; [|exact Safe].
  apply add_alloc; [exact U|unfold ir_let,ir_const; assemble].
Qed.

Lemma slot t s : result clean s (l_local_slot t s).
Proof. apply slot_min. Qed.

Local Lemma instruction k op args s : clean op -> Forall clean args -> good s ->
  clean (fst (l_let k op args s)) /\ good (snd (l_let k op args s)).
Proof.
  intros O A [B S]. destruct (let_value k _ _ _ B O A) as [C U].
  split; [exact C|]. split; [exact U|]. unfold safe,operands. now rewrite let_scope.
Qed.

(** An array bound is either a constant or a temporary. Multiplying
    it by the element size can reuse the bound or emit a fresh result. *)
Local Lemma product a b s : clean a -> clean b -> good s ->
  clean (fst (l_product a b s)) /\ good (snd (l_product a b s)).
Proof.
  intros A B G. pose proof (instruction "l" (TAtom "mul") [a;b] s (symbol _)
    (Forall_cons _ A (Forall_cons _ B (Forall_nil _))) G) as M.
  unfold l_product. repeat match goal with |- clean (fst (match ?r with _ => _ end)) /\ _ =>
    destruct r; try exact M end; split; try assumption; unfold ir_const; assemble.
Qed.

Lemma extent_ok t c s : result clean s (extent t c s).
Proof.
  unfold extent. generalize (Z.to_nat 128). intro fuel. revert t.
  induction fuel as [|f IH]; intros t G x u E; [discriminate|]. cbn [extent_aux] in E.
  destruct (vla_type t).
  - destruct t; try discriminate.
    destruct (extent_aux _ _ _ _) as [sz st|] eqn:R; [|discriminate].
    destruct (IH _ G _ _ R) as [C U].
    match type of E with (match ?len with _ => _ end) = _ => destruct len; try discriminate end.
    all: match type of E with context [l_product ?a _ _] =>
      assert (A : clean a); [|pose proof (product _ _ _ A C U) as M;
        destruct (l_product _ _ _); injection E as <- <-; exact M] end.
    all: try unfold dyn_str_to_term; repeat match goal with |- clean (match ?r with _ => _ end) => destruct r end;
      unfold ir_const,ir_tmp; assemble.
  - destruct (type_size_align _ _) as [[sz al]|[]]; try discriminate.
    injection E as <- <-. split; [unfold ir_const; assemble|exact G].
Qed.

Lemma vla t a c s : result clean s (vla_slot t a c s).
Proof.
  intros G x u E. unfold vla_slot in E. destruct (extent _ _ _) as [sz st|] eqn:R; [|discriminate].
  destruct (extent_ok _ _ _ G _ _ R) as [C U]. destruct (type_size_align _ _) as [[n al]|[]]; try discriminate.
  match type of E with context [l_let ?k ?op ?args ?state] =>
    pose proof (instruction k op args state ltac:(assemble) ltac:(assemble) U) as H end.
  destruct (l_let _ _ _ _). injection E as <- <-. exact H.
Qed.

Local Lemma shifted a n s : clean a -> good s ->
  clean (fst (l_offset a n s)) /\ good (snd (l_offset a n s)).
Proof.
  intros A [B S]. destruct (CGlobalEmit.offset a n s B A) as [C U].
  split; [exact C|]. split; [exact U|]. unfold safe,operands. now rewrite CLowerScope.offset.
Qed.

Local Lemma constant_store w n p s : clean p -> good s -> good (l_emit (ir_store w (ir_const n) p) s).
Proof.
  intros P [B S]. split; [apply emit; [exact B|unfold ir_store,ir_const; assemble]|].
  unfold safe,operands. now rewrite CLowerScope.emit.
Qed.

(** Each leaf of an initializer starts at an offset from the same
    object. An array of constants emits one store per element. An
    expression can also run code before the store or update a bit field. *)
Lemma init_step f (F : Frame f)
  (Zero : forall a t s, clean a -> result any s (zero_object a t s))
  (Assign : forall e v t l s, value v -> result value s (assign_convert e v t l s))
  (Store : forall t v a s, clean v -> clean a -> result any s (store_typed t v a s))
  (Write : forall p v c s, place p -> value v -> result value s (place_write p v c s))
  a t i c s : clean a -> result any s (init_f (S f) a t i c s).
Proof.
  intro A. cbn [init_f]. destruct (init_leaves _ _ _ _ _) as [leaves|]; [|intros ? ? ? E; discriminate].
  revert s. induction leaves as [|lv rest IH]; intros s G x u E.
  - injection E as <- <-. now split.
  - cbn beta iota zeta in E.
    lazymatch type of E with (match ?run with _ => _ end) = _ =>
      assert (Leaf : forall y v, run = LOk y v -> good v);
        [|destruct run as [y v|] eqn:L; [exact (IH v (Leaf y v eq_refl) x u E)|discriminate]] end.
    clear E. intros y v L. destruct lv as [off ty|off ty n|off ty ns|off ty e|off ty pos w e].
    3: { destruct (int_info ty) as [[sz sg]|]; [|discriminate]. destruct (store_width ty) as [width|]; [|discriminate].
      revert off s G L. induction ns as [|n ns Step]; intros off s G L.
      - now injection L as _ <-.
      - cbn beta iota zeta in L. pose proof (shifted a off s A G) as H.
        destruct (l_offset _ _ _) as [p st]. destruct H as [P U].
        exact (Step _ _ (constant_store width n p st P U) L). }
    all: pose proof (shifted a off s A G) as H; destruct (l_offset _ _ _) as [p st];
      destruct H as [P U]; cbn [fst snd] in P,U.
    + exact (proj2 (Zero _ _ _ P U _ _ L)).
    + destruct (store_width ty); [|discriminate]. injection L as _ <-. now apply constant_store.
    + destruct (elaborate_loc _ _ _) as [[node|]|]; try discriminate.
      destruct (lower_f _ _ _ _) as [v0 s0|] eqn:D; [|discriminate].
      destruct (eval _ F _ _ (set_fs_env (expression_tags e (fs_env st)) st) U _ _ D) as [V0 G0].
      destruct (assign_convert _ _ _ _ _) as [[term ty'] s1|] eqn:R; [|discriminate].
      destruct (Assign _ _ _ _ _ V0 G0 _ _ R) as [V1 G1]. destruct (_ && _).
      * injection L as _ <-. now apply constant_store.
      * exact (proj2 (Store ty term p s1 V1 P G1 _ _ L)).
    + destruct (elaborate_loc _ _ _) as [[node|]|]; try discriminate.
      destruct (lower_f _ _ _ _) as [v0 s0|] eqn:D; [|discriminate].
      destruct (eval _ F _ _ (set_fs_env (expression_tags e (fs_env st)) st) U _ _ D) as [V0 G0].
      destruct (assign_convert _ _ _ _ _) as [v1 s1|] eqn:R; [|discriminate].
      destruct (Assign _ _ _ _ _ V0 G0 _ _ R) as [V1 G1].
      destruct (place_write _ _ _ _) as [v2 s2|] eqn:W; [|discriminate].
      injection L as _ <-. exact (proj2 (Write (PBits p ty pos w) _ _ _ P V1 G1 _ _ W)).
Qed.

(** A declaration can introduce a new scope or register a cleanup.
    Both operations save information for a later jump without changing
    the operands already present in the function. *)
Local Lemma enter_scope t s : good s -> good (vm_scope_enter t s).
Proof.
  intro G. unfold vm_scope_enter. destruct (vm_type t); [destruct (next_env_id _)|]; exact G.
Qed.

Local Lemma bound_name n b s : good s -> good (l_bind_ord n b s).
Proof.
  intros [B S]. split; [now apply CGlobalEmit.bind|]. unfold safe,operands. now rewrite CLowerScope.bind.
Qed.

Local Lemma register_var l n fn c s : result any s (cleanup_var_register l n fn c s).
Proof.
  intros G x u E. unfold cleanup_var_register in E.
  repeat match type of E with (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
  injection E as _ <-. split; [exact I|exact G].
Qed.

Local Lemma origin l d s : good s -> good (snd (l_enter_origin l d s)).
Proof.
  intros [B S]. split; [apply CGlobalEmit.record; exact B|].
  cbn [l_enter_origin snd]. unfold safe,operands. now rewrite CLowerScope.record.
Qed.

Local Opaque l_bind_ord vm_scope_enter.
Local Ltac state :=
  lazymatch goal with
  | |- good (vm_scope_enter ?t ?s) => refine (enter_scope t s _); state
  | |- good (l_bind_ord ?n ?b ?s) => refine (bound_name n b s _); state
  | |- good (set_fs_env _ ?s) => change (good s); state
  | |- good (set_fs_globals _ ?s) => change (good s); state
  | |- good (l_restore_origin _ ?s) => change (good s); state
  | _ => assumption
  end.

Local Ltac advance rule :=
  let v := fresh "v" in let u := fresh "u" in let A := fresh "A" in let G := fresh "G" in
  lazymatch goal with
  | |- good ?s -> forall x t, (match ?r with _ => _ end) = LOk x t -> _ =>
    let H := fresh "H" in intro H; generalize (rule H); case r;
    [intros v u G; specialize (G v u eq_refl); destruct G as [A G]; revert G|intros ? ? ? ? E; discriminate]
  end.

Local Ltac local_step F :=
  cbv beta iota zeta;
  lazymatch goal with
  | |- good _ -> forall x u, LOk _ _ = LOk x u -> _ => intros ? ? ? E; injection E as _ <-; split; [exact I|state]
  | |- good _ -> forall x u, LErr _ = LOk x u -> _ => intros ? ? ? E; discriminate
  | |- good _ -> forall x u, l_err _ _ _ = LOk x u -> _ => intros ? ? ? E; discriminate
  | |- good _ -> forall x u, (match realized_f ?f ?t ?c ?s with _ => _ end) = LOk x u -> _ =>
    advance (realized f F t c s); local_step F
  | |- good _ -> forall x u, (match ?r with _ => _ end) = LOk x u -> _ =>
    lazymatch type of r with
    | l_res term =>
      let K := fresh "Slot" in lazymatch goal with |- good ?s -> _ =>
        assert (K : result clean s r);
        [repeat match goal with |- result _ _ (match ?q with _ => _ end) => destruct q end;
          first [apply vla|apply slot_min|intros ? ? ? E; discriminate]
        |advance K; local_step F] end
    | _ => destruct r; local_step F
    end
  | |- good _ -> forall x u, init_f ?f ?a ?t ?i ?c ?s = LOk x u -> _ =>
    intro; apply (initialize f F a t i c s); [assumption|state]
  end.

(** A typedef can evaluate a bound before the first local variable
    gets its slot. We thread the resulting state through the declarations
    and register each cleanup only after its initializer succeeds. *)
Lemma item_step f (F : Frame f) x c s : result any s (item_f (S f) x c s).
Proof.
  destruct x as [[loc specs inits| | | |]|stmt]; cbn [item_f]; try solve [intros G y u E; injection E as _ <-; now split].
  2: { destruct (static_assert_check _ _ _); intros G y u E; [injection E as _ <-; now split|discriminate]. }
  2: { exact (statement _ F stmt c s). }
  destruct (decl_types _ _ _) as [[ds env]|[]]; try solve [intros ? ? ? E; discriminate].
  intros G y u E. lazymatch type of E with context [l_enter_origin ?l ?d ?st] =>
    pose proof (origin l d st G) as First; destruct (l_enter_origin l d st) as [saved s1] end.
  cbn [snd] in First. cbv beta iota zeta in E.
  lazymatch type of E with (match ?run with _ => _ end) = _ =>
    assert (TD : result any s1 run); [|destruct run as [v s2|] eqn:T; [|discriminate]] end.
  - clear E. destruct (has_storage_spec _ _); [|intros ? ? ? H; injection H as _ <-; now split].
    clear First. revert s1. induction inits as [|d rest IH]; intros s1 U z s2 R.
    + injection R as _ <-. now split.
    + cbn beta iota zeta in R. repeat match type of R with
      | (match realized_f _ _ _ _ with _ => _ end) = _ =>
        destruct (realized_f _ _ _ _) as [realty st|] eqn:L; [|discriminate];
        destruct (realized _ F _ _ _ U _ _ L) as [_ D]
      | (match ?q with _ => _ end) = _ => destruct q
      end; (eapply IH; [|exact R]; state).
  - destruct (TD First _ _ eq_refl) as [_ Second]. cbv beta iota zeta in E.
    lazymatch type of E with (match ?r with _ => _ end) = _ => destruct r as [fn|]; [|discriminate] end.
    lazymatch type of E with (match ?loop ds s2 with _ => _ end) = _ =>
      assert (Decls : forall xs st, result any st (loop xs st));
        [|destruct (loop ds s2) as [z st|] eqn:D; [|discriminate]] end.
    + clear E. induction xs as [|d rest IH]; intros st U z w R.
      * injection R as _ <-. now split.
      * cbn beta iota zeta in R. lazymatch type of R with (match ?run with _ => _ end) = _ =>
          assert (One : result any st run); [|destruct run as [b st1|] eqn:L; [|discriminate]] end.
        -- unfold result. local_step F.
        -- destruct (One U _ _ eq_refl) as [_ Ready]. destruct fn as [name|]; [|exact (IH _ Ready _ _ R)].
           destruct (is_automatic_decl _); [|exact (IH _ Ready _ _ R)].
           destruct (cleanup_var_register _ _ _ _ _) as [r st2|] eqn:C; [|discriminate].
           exact (IH _ (proj2 (register_var _ _ _ _ _ Ready _ _ C)) _ _ R).
    + injection E as <- <-. exact (Decls ds s2 Second _ _ D).
Qed.

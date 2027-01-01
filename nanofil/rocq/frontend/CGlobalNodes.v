(** A typed expression can pass an operand to its caller or leave it
    in the current function. The node rules check both paths, using
    the smaller fuel bound for recursive calls. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerInit CLowerBuiltins
  CLower CGlobalTerms CLowerGlobals CLowerScope CGlobalState CGlobalEmit CGlobalControl CGlobalFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma put k op args s : good s -> clean op -> Forall clean args ->
  clean (fst (l_let k op args s)) /\ good (snd (l_let k op args s)).
Proof.
  intros [B S] O A. destruct (let_value k op args s B O A) as [D U].
  split; [exact D|split; [exact U|]]. unfold safe,operands. now rewrite let_scope.
Qed.

Lemma shifted a n s : clean a -> good s -> clean (fst (l_offset a n s)) /\ good (snd (l_offset a n s)).
Proof.
  intros A [B S]. destruct (CGlobalEmit.offset a n s B A) as [D U].
  split; [exact D|split; [exact U|]]. unfold safe,operands. now rewrite CLowerScope.offset.
Qed.

Lemma note i s : good s -> good (l_record i s).
Proof.
  intros [B S]. split; [now apply record|]. unfold safe,operands. now rewrite CLowerScope.record.
Qed.

Lemma bound b s p u : good s -> binding_obj b s = Some (p,u) -> place p /\ good u.
Proof.
  intros G. destruct b as [| |[]| |ty sym]; cbn [binding_obj]; try discriminate;
    try solve [intro E; injection E; intros; subst; split; [first [apply temporary|apply global_name]|exact G]].
  match goal with |- context [l_let ?k ?op [ir_global ?n] s] =>
    pose proof (put k op _ s G (symbol _) (Forall_cons _ (global_name n) (Forall_nil _))) as P end.
  destruct (l_let _ _ _ _) as [v r]. intro E. injection E. intros; subst. exact P.
Qed.

Lemma identifier n c s : result place s (id_place n c s).
Proof.
  intros G x u. unfold id_place. destruct (lookup_ordinary _ _) as [b|]; [|discriminate].
  destruct (binding_obj b s) as [[p r]|] eqn:E; [|discriminate].
  destruct (bound _ _ _ _ G E) as [P R]. clear E.
  repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v end;
    intro H; injection H; intros; subst; split; try assumption.
  apply note. cbn [l_binding_context]. destruct (nm_mem _ _); [exact R|now apply note].
Qed.

Lemma literal l s : good s -> good (snd (l_new_literal l s)).
Proof. intro G. unfold l_new_literal. destruct (new_literal_g _ _ _) as [[? ?] ?]. exact G. Qed.
Lemma predefined n s : good s -> good (snd (l_func_literal n s)).
Proof. intro G. unfold l_func_literal. destruct (func_literal_g _ _ _) as [[? ?] ?]. exact G. Qed.

Lemma here s : good s -> good (snd (l_here s)).
Proof.
  intros [B S]. split; [now apply CGlobalEmit.here|]. unfold l_here.
  destruct (fs_cur _) as [[? ?]|]; cbn [snd]; unfold safe,operands; now rewrite CLowerScope.live.
Qed.
Lemma label_state s : good s -> good (snd (l_label s)).
Proof. trivial. Qed.
Lemma marked n s : good s -> good (snd (l_goto_label n (vm_label_mark n s))).
Proof. intro G. unfold l_goto_label. destruct (smap_find _ _); exact G. Qed.
Lemma new_temp s : good s -> clean (fst (l_fresh s)) /\ good (snd (l_fresh s)).
Proof. intro G. split; [apply temporary|exact G]. Qed.
Lemma phi l ps s : good s -> Forall clean ps -> good (l_start_phi l ps s).
Proof. intros [B S] P. split; [now apply start_phi|exact S]. Qed.
Lemma emitted i s : good s -> clean i -> good (l_emit i s).
Proof. intros [B S] I. split; [now apply emit|]. unfold safe,operands. now rewrite CLowerScope.emit. Qed.
Lemma restored s e u : good s -> good u -> good (set_fs_lscope (fs_lscope s) (set_fs_env e u)).
Proof. intros [_ S] [B _]. split; [exact B|exact S]. Qed.

Section Nodes.
Variable f : nat.
Variable F : Frame f.
Hypothesis slot : forall t s, result clean s (l_local_slot t s).
Hypothesis callee : forall v s, clean v -> good s -> clean (fst (callee_temp v s)) /\ good (snd (callee_temp v s)).
Hypothesis member : forall a t n c s, clean a -> result (fun p => clean (fst p)) s (member_lv a t n c s).
Hypothesis pointer : forall v t i c s, value v -> value i -> result value s (ptr_offset BAdd v t i convert_val c s).

(** A builder returns an operand and a state together. A recursive
    call can also fail. In the success branch we keep the facts about
    both components before inspecting the next operation. *)
Local Ltac operand := first [assumption | solve [cbn [value place];
  repeat first [assumption | apply global_name | solve [intros; discriminate] | constructor]]].
Local Ltac state := first [assumption | lazymatch goal with
  | |- good (l_term _ _) => apply finish; [state|operand]
  | |- good (l_start _ _) => apply start; state
  | |- good (l_start_phi _ _ _) => apply phi; [state|operand]
  | |- good (l_emit _ _) => apply emitted; [state|operand]
  | |- good (safety_error _ _) => apply safety; state
  | |- good (set_fs_lscope _ _) => apply restored; assumption
  end].
Local Ltac pair r law :=
  let H := fresh in let a := fresh "a" in let u := fresh "u" in
  pose proof law as H; repeat match type of H with
  | good _ -> _ => specialize (H ltac:(state))
  | _ -> _ => specialize (H ltac:(operand)) end;
  destruct r as [a u]; cbn [fst snd] in H; try match type of H with _ /\ _ => destruct H as [? ?] end.
Local Ltac invoke r law :=
  let H := fresh in let x := fresh "x" in let u := fresh "u" in let E := fresh "E" in
  pose proof law as H; repeat match type of H with
  | result _ _ _ => fail 1
  | _ -> _ => specialize (H ltac:(operand)) end;
  specialize (H ltac:(state)); destruct r as [x u|] eqn:E; [|discriminate];
  specialize (H _ _ eq_refl); clear E; destruct H as [? ?].
Local Ltac basic r := lazymatch r with
    | lower_f _ ?x ?c ?s => invoke r (eval f F x c s)
    | place_f _ ?x ?c ?s => invoke r (address f F x c s)
    | realized_f _ ?t ?c ?s => invoke r (realized f F t c s)
    | init_f _ ?a ?t ?i ?c ?s => invoke r (initialize f F a t i c s)
    | l_local_slot ?t ?s => invoke r (slot t s)
    | member_lv ?a ?t ?n ?c ?s => invoke r (member a t n c s)
    | ptr_offset _ ?v ?t ?i _ ?c ?s => invoke r (pointer v t i c s)
    | callee_temp ?v ?s => pair r (callee v s)
    | l_offset ?a ?n ?s => pair r (shifted a n s)
    | l_let ?k ?op ?args ?s => pair r (put k op args s)
    | l_new_literal ?l ?s => pair r (literal l s)
    | l_func_literal ?n ?s => pair r (predefined n s)
    | l_fresh ?s => pair r (new_temp s)
    | l_here ?s => pair r (here s)
    | l_label ?s => pair r (label_state s)
    | l_goto_label ?n (vm_label_mark _ ?s) => pair r (marked n s)
    | binding_obj ?b ?s => let E := fresh in destruct r as [[? ?]|] eqn:E; [destruct (bound b s _ _ ltac:(state) E)|discriminate]
    | _ => destruct r; cbn [value place fst snd] in *
    end.
Local Ltac step := lazymatch goal with
  | |- LOk _ _ = _ -> _ => let E := fresh in intro E; injection E; intros; subst; split; [operand|state]
  | |- LErr _ = _ -> _ => discriminate
  | |- l_err _ _ _ = _ -> _ => discriminate
  | |- (match ?r with _ => _ end) = _ -> _ => basic r
  | |- id_place _ _ _ = _ -> _ => apply identifier; state
  end.

Lemma location x c s : result place s (place_node_f (S f) x c s).
Proof.
  destruct x as [cat t form]. intros G y u. destruct form; cbn [place_node_f]; try discriminate.
  all: destruct cat; try discriminate; repeat step.
Qed.

Lemma decay p t c s : place p -> result value s (decayed_place p t c s).
Proof. intros P G x u. unfold decayed_place. repeat step. Qed.

Lemma join t l a v b w s : clean v -> clean w -> result value s (join_arms t l a v b w s).
Proof.
  intros V W G x u. unfold join_arms. repeat step.
Qed.

Hypothesis complex : forall t a b s, value a -> value b -> result value s (cx_made t a b s).
Hypothesis load : forall t a c s, clean a -> result value s (loaded_val t a c s).
Hypothesis loaded : forall p t c s, place p -> result value s (place_loaded p t c s).
Hypothesis atomic_load : forall t n a c s, clean a -> result value s (atomic_su_loaded t n a c s).
Hypothesis unary : forall o v c s, value v -> result value s (unary_op o v c s).
Hypothesis binary : forall o v w c s, value v -> value w -> result value s (binary_op o v w c s).
Hypothesis truth : forall v c s, value v -> result clean s (truth_val v c s).
Hypothesis convert : forall v t s, value v -> result value s (convert_val v t s).
Hypothesis converted : forall v t s, value v -> result value s (converted_val v t s).
Hypothesis assign : forall e v t l s, value v -> result value s (assign_convert e v t l s).
Hypothesis arm : forall t v s, clean v -> result clean s (arm_value t v s).
Hypothesis atomic : forall t v a o s, clean v -> clean a -> result any s (atomic_stored t v a o s).
Hypothesis word : forall t n v c s, value v -> result clean s (atomic_su_word t n v c s).
Hypothesis aligned : forall x c s, result any s (rmw_aligned x c s).
Hypothesis modify : forall t a o v c s, clean a -> value v ->
  result (fun p => value (fst p) /\ value (snd p)) s (rmw t a o v c s).
Hypothesis read_place : forall p c s, place p -> result value s (place_read p c s).
Hypothesis write_place : forall p v c s, place p -> value v -> result value s (place_write p v c s).
Hypothesis store : forall t v a s, clean v -> clean a -> result any s (store_typed t v a s).
Hypothesis size : forall t c s, result clean s (extent t c s).
Hypothesis copy : forall t a b s, clean a -> clean b -> result any s (copy_object t a b s).
Hypothesis builtin : forall cb, (forall e c s, result value s (be_rval cb e c s)) ->
  forall n args c s, result value s (lower_builtin cb n args c s).
Hypothesis vector : forall cb, (forall e c s, result value s (be_rval cb e c s)) ->
  forall e t c s, result value s (generic_vector_convert cb e t c s).
Hypothesis packed : forall cal t args n c s, clean cal -> Forall padded args ->
  result value s (call_result cal t (pad_args_aux args n []) c s).
Hypothesis variadic : forall es p t s, clean p -> result value s
  (let '(ws,u) := va_words es p s in
   match l_local_slot t u with
   | LErr m => LErr m
   | LOk tmp r => LOk (CVal tmp t) (store_words es ws tmp r)
   end).

(** The inline copy table can redirect a direct call. The replacement
    symbol comes from a string, so the new global still names an atom. *)
Lemma inline_target cal s : clean cal -> clean
  (match cal with
   | TApp gf [TAtom sym] => if String.eqb gf "global" then
       match smap_find sym (lg_inline_copy (fs_globals s)) with
       | Some n => ir_global n | None => cal end else cal
   | _ => cal end).
Proof.
  intro C. destruct cal as [| |g [|[|n| |] [|]]|]; try exact C.
  destruct (String.eqb _ _); [|exact C]. destruct (smap_find _ _); [apply global_name|exact C].
Qed.
Hypothesis unprototyped : forall cal, clean cal -> clean
  (match cal with
   | TApp g [TAtom n] => if String.eqb g "global" && negb (is_setjmp_sym n) then ir_unproto n else cal
   | _ => cal end).

Local Ltac run r := lazymatch r with
  | l_err _ _ _ => discriminate
  | lower_node_f _ ?x ?c ?s => invoke r (CGlobalFrame.node f F x c s)
  | truth_val ?v ?c ?s => invoke r (truth v c s)
  | converted_val ?v ?t ?s => invoke r (converted v t s)
  | convert_val ?v ?t ?s => invoke r (convert v t s)
  | assign_convert ?e ?v ?t ?l ?s => invoke r (assign e v t l s)
  | arm_value ?t ?v ?s => invoke r (arm t v s)
  | atomic_stored ?t ?v ?a ?o ?s => invoke r (atomic t v a o s)
  | atomic_su_word ?t ?n ?v ?c ?s => invoke r (word t n v c s)
  | rmw_aligned ?x ?c ?s => invoke r (aligned x c s)
  | rmw ?t ?a ?o ?v ?c ?s => invoke r (modify t a o v c s); match goal with H : _ /\ _ |- _ => destruct H end
  | place_read ?p ?c ?s => invoke r (read_place p c s)
  | binary_op ?o ?v ?w ?c ?s => invoke r (binary o v w c s)
  | place_write ?p ?v ?c ?s => invoke r (write_place p v c s)
  | store_typed ?t ?v ?a ?s => invoke r (store t v a s)
  | extent ?t ?c ?s => invoke r (size t c s)
  | copy_object ?t ?a ?b ?s => invoke r (copy t a b s)
  | call_args_f _ ?a ?ts ?c ?s => invoke r (arguments f F a ts c s)
  | stmt_f _ ?x ?c ?s => invoke r (statement f F x c s)
  | item_f _ ?x ?c ?s => invoke r (item f F x c s)
  | label_cleanups_f _ ?n ?l ?s => invoke r (label f F n l s)
  | run_cleanups_f _ ?ks ?s => invoke r (cleanup f F ks s)
  | va_words _ _ _ => apply variadic; assumption
  | leaving_cleanups _ _ => unfold leaving_cleanups
  | _ => lazymatch type of r with
    | option (l_res c_val) => fail
    | (list c_type * term)%type => lazymatch r with match ?ops with _ => _ end => destruct ops end
    | l_res _ => lazymatch r with
       | member_lv _ _ _ _ _ => basic r
       | lower_f _ _ _ _ => basic r
       | place_f _ _ _ _ => basic r
       | realized_f _ _ _ _ => basic r
       | l_local_slot _ _ => basic r
       | ptr_offset _ _ _ _ _ _ _ => basic r
       | match ?q with _ => _ end => run q
       | _ => fail
       end
    | _ => basic r
    end
  end.

Local Ltac advance := lazymatch goal with
  | |- LOk (if ?b then _ else _) _ = _ -> _ => destruct b
  | |- (match ?r with _ => _ end) = _ -> _ => run r
  | |- lower_f _ _ _ _ = _ -> _ => apply (eval f F); state
  | |- cx_made _ _ _ _ = _ -> _ => apply complex; [operand|operand|state]
  | |- loaded_val _ _ _ _ = _ -> _ => apply load; [operand|state]
  | |- place_loaded _ _ _ _ = _ -> _ => apply loaded; [operand|state]
  | |- atomic_su_loaded _ _ _ _ _ = _ -> _ => apply atomic_load; [operand|state]
  | |- decayed_place _ _ _ _ = _ -> _ => apply decay; [operand|state]
  | |- unary_op _ _ _ _ = _ -> _ => apply unary; [operand|state]
  | |- binary_op _ _ _ _ _ = _ -> _ => apply binary; [operand|operand|state]
  | |- join_arms _ _ _ _ _ _ _ = _ -> _ => apply join; [operand|operand|state]
  | |- place_write _ _ _ _ = _ -> _ => apply write_place; [operand|operand|state]
  | |- converted_val _ _ _ = _ -> _ => apply converted; [operand|state]
  | |- call_result _ _ _ _ _ = _ -> _ => apply packed;
    [try apply unprototyped; try apply inline_target; operand|assumption|state]
  | _ => step
  end.

Lemma selected {A : Type} (x y : A) : Some x = Some y -> x = y.
Proof. now injection 1. Qed.

(** Ordinary expressions use the recursive frame and the helper laws.
    Calls first try an intrinsic. Runtime offsets walk a designator
    list, and statement expressions walk a block and its final labels.
    Each local loop has its own induction bound. *)
Lemma node x c s : result value s (lower_node_f (S f) x c s).
Proof.
  destruct x as [cat t form]. intros G y u. destruct form; cbn [lower_node_f]; try discriminate.
  all: try solve [first [apply builtin | apply vector]; [intros; cbn [be_rval]; intros ? ? ?; repeat advance|assumption]].
  all: repeat advance.
  - match goal with |- (match ?special with _ => _ end) = _ -> _ =>
      destruct special as [z|] eqn:E end.
    + revert E. repeat lazymatch goal with
      | |- (match l_let ?k ?op ?args ?s with _ => _ end) = _ -> _ =>
          pair (l_let k op args s) (put k op args s)
      | |- (match ?r with _ => _ end) = _ -> _ => destruct r
      end.
      all: try discriminate.
      all: intro E; apply selected in E; rewrite <- E; clear E.
      all: repeat advance.
    + clear E. repeat advance.
  - match goal with |- (match ?loop ?ps ?ty ?v ?st with _ => _ end) = _ -> _ =>
      assert (Off : forall ds t0 a r, clean a -> result clean r (loop ds t0 a r)) end.
    { induction ds as [|d ds IH]; intros t0 a r A R z w; cbv beta iota zeta;
        repeat advance; apply IH; assumption. }
    match goal with |- (match ?loop ?ps ?ty ?v ?st with _ => _ end) = _ -> _ =>
      invoke (loop ps ty v st) (Off ps ty v st) end. advance.
  - match goal with |- (match ?loop ?items ?st with _ => _ end) = _ -> _ =>
      assert (Items : forall xs r, result value r (loop xs r)) end.
    { induction xs as [|it xs IH]; intros r R z w; cbv beta iota zeta; [advance|].
      destruct xs as [|it' xs].
      - destruct it; cbv beta iota zeta; repeat advance.
        match goal with |- ?last statement_label_fuel ?st ?ctx ?r = _ -> _ =>
          assert (Last : forall k x q, result value q (last k x ctx q)) end.
        { induction k as [|k Ind]; intros [l form] q Q v p; [discriminate|].
          destruct form; cbv beta iota zeta; repeat advance. apply Ind. state. }
        apply Last. assumption.
      - advance. apply IH. assumption. }
    match goal with |- (match ?loop ?items ?st with _ => _ end) = _ -> _ =>
      invoke (loop items st) (Items items st) end. repeat advance.
Qed.
End Nodes.

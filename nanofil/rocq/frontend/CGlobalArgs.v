(** A call can pass a pointer unchanged, split an object into words or
    copy it into a temporary. We track global references in the values
    that reach the call and in the instructions that prepare them. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLower CGlobalTerms
  CLowerGlobals CLowerScope CGlobalState CGlobalFrame.
From Frontend Require CGlobalEmit CGlobalParams CGlobalMemory CScopeMemory CScopeCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma put k op args s : clean op -> Forall clean args -> good s ->
  clean (fst (l_let k op args s)) /\ good (snd (l_let k op args s)).
Proof.
  intros O A [B S]. destruct (CGlobalEmit.let_value k op args s B O A) as [V U].
  split; [exact V|]. split; [exact U|]. unfold safe. now rewrite (CScopeMemory.put k op args s).
Qed.

Lemma slot t s : result clean s (l_local_slot t s).
Proof.
  apply lift; [apply CScopeMemory.temporary|]. intros [B _]. exact (CGlobalParams.slot t 1 s B).
Qed.

(** An indirect call needs a [[temporary]] for its target. A direct
    call without a prototype can instead relabel its global name. *)
Lemma callee v s : clean v -> good s -> clean (fst (callee_temp v s)) /\ good (snd (callee_temp v s)).
Proof.
  intros V G. pose proof (put "p" (TAtom "copy") [v] s ltac:(constructor) ltac:(now constructor) G) as P.
  destruct v as [| |f [|x [|]]|]; try exact P.
  unfold callee_temp. destruct (String.eqb _ _); [now split|exact P].
Qed.

Lemma unproto cal : clean cal -> clean
  (match cal with
   | TApp f [TAtom n] => if String.eqb f "global" && negb (is_setjmp_sym n) then ir_unproto n else cal
   | _ => cal
   end).
Proof.
  intro C. destruct cal as [| |f [|[|n| |] [|]]|]; try exact C.
  destruct (_ && _); [unfold ir_unproto; assemble|exact C].
Qed.

(** Each read from the variadic cursor yields a fresh word. The
    lowerer stores these words in the slot for the requested object. *)
Lemma variadic_words_ok es p s : clean p -> good s ->
  Forall clean (fst (va_words es p s)) /\ good (snd (va_words es p s)).
Proof.
  intros P. revert s. induction es as [|e es IH]; intros s G; [now split|].
  cbn [va_words]. pose proof (put (eb_class e) (TAtom "va_arg") [p] s
    ltac:(constructor) ltac:(now constructor) G) as H.
  destruct (l_let _ _ _ _) as [x u]. destruct H as [X U]. specialize (IH u U).
  destruct (va_words es p u). split; [constructor; [exact X|apply IH]|apply IH].
Qed.

Lemma variadic es p t s : clean p -> result value s
  (let '(ws,u) := va_words es p s in
   match l_local_slot t u with
   | LErr m => LErr m
   | LOk tmp r => LOk (CVal tmp t) (store_words es ws tmp r)
   end).
Proof.
  intros P G x u E. pose proof (variadic_words_ok es p s P G) as H.
  destruct (va_words es p s) as [ws r]. destruct H as [W R].
  destruct (l_local_slot t r) as [a z|] eqn:L; [|discriminate]. injection E as <- <-.
  destruct (slot _ _ R _ _ L) as [A [B S]]. split; [exact A|].
  split; [now apply CGlobalMemory.stores|]. unfold safe,operands. now rewrite CLowerScope.stores.
Qed.

(** The setjmp intrinsics take the contents of the argument wrappers
    rather than the wrappers themselves. Only sigsetjmp has a second
    argument. The other forms supply a zero mask. *)
Lemma jump k args ops : Forall clean args -> setjmp_args_of k args = Some ops -> Forall clean ops.
Proof.
  intro A. unfold setjmp_args_of. destruct (String.eqb _ _).
  - destruct args as [|[| |f [|[|a| |] [|v [|]]]|] rest]; try discriminate.
    destruct rest as [|[| |g [|[|b| |] [|w [|]]]|] [|]]; try discriminate.
    destruct (_ && _); [|discriminate]. intros [= <-]. unpack. assemble.
  - destruct (_ || _); [|discriminate].
    destruct args as [|[| |f [|[|a| |] [|v [|]]]|] [|]]; try discriminate.
    destruct (_ && _); [|discriminate]. intros [= <-]. unpack. unfold ir_const. assemble.
Qed.

Local Opaque store_words.

(** The caller supplies the result slot for a large structure. For a
    small structure it fills the slot from one or two registers. *)
Lemma aggregate t cal args loc s : clean cal -> Forall clean args ->
  result value s (struct_call t cal args loc s).
Proof.
  intros C A. apply lift; [apply CScopeCalls.aggregate|]. intros G x u E.
  unfold struct_call in E. destruct (ret_shape _ _ _) as [shape|] in E; [|discriminate].
  destruct (l_local_slot _ _) as [tmp r|] eqn:L in E; [|discriminate].
  destruct (slot _ _ G _ _ L) as [T [B _]].
  destruct shape as [|[|a [|b [|]]]]; cbn [l_fresh] in E; injection E as <- <-;
    split; try exact T; try exact B.
  all: try (apply CGlobalMemory.stores; [|unfold ir_tmp; assemble|exact T]).
  all: apply CGlobalEmit.emit; [exact B|]; unfold ir_call,ir_arg,ir_result,ir_tuple,ir_tmp; assemble.
Qed.

Lemma normalized t v s : clean v -> built s ->
  clean (fst (normalize_call_result t v s)) /\ built (snd (normalize_call_result t v s)).
Proof.
  intros V B. unfold normalize_call_result. destruct (int_info _) as [[sz sg]|]; [|now split].
  destruct (Z.ltb _ _); [|now split]. destruct (narrow_type_atom _ _); [|now split].
  apply CGlobalEmit.let_value; assemble.
Qed.

Lemma call cal t args ctx s : clean cal -> Forall clean args -> result value s (call_result cal t args ctx s).
Proof.
  intros C A. apply lift; [apply CScopeCalls.call|]. intros G x u E.
  unfold call_result in E. match type of E with (match ?sj with _ => _ end) = _ => destruct sj as [k|] in E end.
  - destruct (c_type_eqb _ _) in E; [|discriminate].
    destruct (setjmp_args_of _ _) as [ops|] eqn:J in E; [|discriminate].
    injection E as <- <-. apply (CGlobalEmit.let_value "w" (TApp "setjmp" [TAtom k]) ops s (proj1 G));
      [assemble|eapply jump; eassumption].
  - match type of E with context [if is_memtype t then ?a else ?b] =>
      set (normal := if is_memtype t then a else b) in E end.
    assert (N : normal = LOk x u).
    { destruct (complex_type _) as [[]|] in E; try exact E.
      match type of E with context [match ?k with _ => _ end] => destruct k in E; try exact E; discriminate end. }
    clear E. unfold normal in N. destruct (is_memtype _) in N.
    + destruct (aggregate _ _ _ _ _ C A G _ _ N) as [X [U _]]. now split.
    + destruct (c_type_eqb _ _) in N.
      * destruct (struct_call _ _ _ _ _) as [[v ty] r|] eqn:R in N; [|discriminate].
        destruct (aggregate _ _ _ _ _ C A G _ _ R) as [V [B _]]. injection N as <- <-.
        apply (CGlobalEmit.let_value "x" (TApp "load" [TAtom "x"]) [v] r B); [assemble|now constructor].
      * destruct (c_type_eqb _ _) in N.
        -- injection N as <- <-. split; [unfold value,ir_const; assemble|].
           apply CGlobalEmit.emit; [exact (proj1 G)|unfold ir_call; assemble].
        -- destruct (type_class _) in N; [|discriminate]. cbn [l_fresh] in N.
           match type of N with context [normalize_call_result _ ?v ?r] =>
             pose proof (normalized t v r ltac:(unfold ir_tmp; assemble)
               ltac:(apply CGlobalEmit.emit; [exact (proj1 G)|unfold ir_call,ir_result,ir_tmp; assemble])) as H end.
           destruct (normalize_call_result _ _ _) in H,N. injection N as <- <-. exact H.
Qed.

Lemma packed cal t args n ctx s : clean cal -> Forall padded args ->
  result value s (call_result cal t (pad_args_aux args n []) ctx s).
Proof. intros C A. apply call; [exact C|apply CLowerGlobals.padding; [exact A|constructor]]. Qed.

(** An aggregate argument can need a temporary before the lowerer
    loads its words. Each load must leave the scope usable because
    the next argument can read the variadic cursor. *)
Lemma source t v s : clean v -> result clean s (abi_source t v s).
Proof.
  intro V. apply lift; [apply CScopeMemory.abi|]. intros [B _].
  exact (CGlobalMemory.abi CGlobalParams.slot t v s B V).
Qed.

Lemma words es a s ws u : clean a -> good s -> load_words es a s = (ws,u) -> good u.
Proof.
  intros A [B S] W. split.
  - pose proof (CGlobalMemory.words es a s B A) as H. rewrite W in H. apply H.
  - pose proof (CScopeMemory.words es a s) as H. rewrite W in H. change (operands u = operands s) in H.
    unfold safe. now rewrite H.
Qed.

Section Arguments.
Hypothesis Convert : forall v t s, value v -> result value s (convert_val v t s).
Hypothesis Converted : forall v t s, value v -> result value s (converted_val v t s).

(** A transparent union accepts a value of its member type. In that
    case the lowerer stores the converted member in a new union slot
    and passes the slot to the code that reads the argument words. *)
Lemma fixed t x v s : value v -> result clean s
  (match transparent_argument t x (fs_env s) with
   | Some m =>
       match l_local_slot t s with
       | LErr msg => LErr msg
       | LOk a r =>
           match converted_val v m r with
           | LErr msg => LErr msg
           | LOk (CVal w _) z =>
               match store_typed m w a z with LErr msg => LErr msg | LOk _ u => LOk a u end
           end
       end
   | None => match converted_val v t s with LErr msg => LErr msg | LOk (CVal w _) r => LOk w r end
   end).
Proof.
  intros V G y u E. destruct (transparent_argument _ _ _) as [m|] in E.
  - destruct (l_local_slot _ _) as [a r|] eqn:L in E; [|discriminate].
    destruct (slot _ _ G _ _ L) as [A R].
    destruct (converted_val _ _ _) as [[w ty] z|] eqn:C in E; [|discriminate].
    destruct (Converted _ _ _ V R _ _ C) as [W [B S]].
    destruct (store_typed _ _ _ _) eqn:D in E; [|discriminate]. injection E as <- <-.
    split; [exact A|]. split; [exact (CGlobalMemory.store _ _ _ _ B W A _ _ D)|].
    exact (transfer _ _ _ _ (CScopeMemory.store _ _ _ _) S D).
  - destruct (converted_val _ _ _) as [[w ty] z|] eqn:C in E; [|discriminate].
    injection E as <- <-. exact (Converted _ _ _ V G _ _ C).
Qed.

(** The recursive evaluator spends fuel once per argument expression.
    The loop over the remaining arguments instead gets shorter at each
    step. A prototype supplies the conversion type until it runs out
    of parameters, at which point the default promotions apply. *)
Theorem step f (F : Frame f) xs ts ctx s : result (Forall padded) s (call_args_f (S f) xs ts ctx s).
Proof.
  revert ts s. induction xs as [|x xs IH]; intros ts s G args u E.
  - injection E as <- <-. now split.
  - cbn [call_args_f] in E. match type of E with context [?loop xs] =>
      change (forall ts s, result (Forall padded) s (loop xs ts s)) in IH;
      set (go := loop xs) in E,IH; clearbody go end.
    destruct ts as [|t ts].
    2: match type of E with context [if is_abi_memory t then ?a else ?b] =>
         set (fixed_arg := if is_abi_memory t then a else b) in E end.
    2: assert (N : fixed_arg = LOk args u) by (destruct t; try exact E; discriminate).
    2: clear E; unfold fixed_arg in N; clear fixed_arg; rename N into E; destruct (is_abi_memory t) in E.
    all: destruct (lower_f _ _ _ _) as [[v ty] r|] eqn:L in E; try discriminate.
    all: destruct (CGlobalFrame.eval f F _ _ _ G _ _ L) as [V R].
    + destruct (is_abi_memory _) in E.
      * destruct (abi_source _ _ _) as [a z|] eqn:D in E; [|discriminate].
        destruct (source _ _ _ V R _ _ D) as [A Z].
        destruct (holds_vec _ _) in E; [discriminate|].
        destruct (variadic_words _ _ _) in E; [|discriminate].
        destruct (load_words _ _ _) eqn:W in E. destruct (go _ _) eqn:K in E; [|discriminate].
        destruct (IH _ _ (words _ _ _ _ _ A Z W) _ _ K) as [Tail U]. injection E as <- <-.
        split; [apply Forall_app; split; [eapply CLowerGlobals.aggregate; exact W|exact Tail]|exact U].
      * match type of E with (match ?run with _ => _ end) = _ =>
          destruct run as [[w t] z|] eqn:D in E; [|discriminate] end.
        assert (H : clean w /\ good z).
        { destruct (arithmetic_type _) in D.
          - destruct (convert_val _ _ _) as [[a b] q|] eqn:C in D; [|discriminate].
            injection D as <- _ <-. exact (Convert _ _ _ V R _ _ C).
          - destruct ty; try discriminate. injection D as <- _ <-. now split. }
        destruct (type_class _) in E; [|discriminate]. destruct (go _ _) eqn:K in E; [|discriminate].
        destruct (IH _ _ (proj2 H) _ _ K) as [Tail U]. injection E as <- <-.
        split; [constructor; [apply argument; exact (proj1 H)|exact Tail]|exact U].
    + match type of E with (match ?run with _ => _ end) = _ =>
        destruct run as [w q|] eqn:P in E; [|discriminate] end.
      destruct (fixed t x _ _ V R _ _ P) as [Clean Q].
      destruct (abi_source _ _ _) as [a z|] eqn:D in E; [|discriminate].
      destruct (source _ _ _ Clean Q _ _ D) as [A Z].
      destruct (arg_words _ _ _) in E; [|discriminate].
      destruct (load_words _ _ _) eqn:W in E. destruct (go _ _) eqn:K in E; [|discriminate].
      destruct (IH _ _ (words _ _ _ _ _ A Z W) _ _ K) as [Tail U]. injection E as <- <-.
      split; [apply Forall_app; split; [eapply CLowerGlobals.aggregate; exact W|exact Tail]|exact U].
    + destruct (converted_val _ _ _) as [[w b] z|] eqn:D in E; [|discriminate].
      destruct (Converted _ _ _ V R _ _ D) as [W Z].
      destruct (type_class _) in E; [|discriminate]. destruct (go _ _) eqn:K in E; [|discriminate].
      destruct (IH _ _ Z _ _ K) as [Tail U]. injection E as <- <-.
      split; [constructor; [apply argument; exact W|exact Tail]|exact U].
Qed.
End Arguments.

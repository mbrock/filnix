(** An indirect call to free checks the argument count before it
    touches the heap. After a successful free, the adapter returns
    one zero word to a caller that expects a value. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
Import ListNotations.

Section Free.
Context (ge : genv) (fr : frame) (m : mem) (q g : name) (base : Z)
  (r : call_result) (args : list arg) (xs : list word).
Let call := RawCall r (Tmp q) args.
Hypothesis Target : value_x ge (fr_env fr) F (Tmp q) = Some (WPtr (mkPtr base (Fn g))).
Hypothesis Args : map_option (arg_x ge (fr_env fr)) args = Some xs.
Hypothesis Checked : function_check_res ge (mkPtr base (Fn g)) = Some ok.
Hypothesis Find : find_fn ge g = None.
Hypothesis Free : is_free_name g = true.
Hypothesis External : external_target ge g = true.

Lemma dispatch : inst_step ge fr m call = indirect_free ge g r args xs (fr_env fr) (fr_locals fr) m.
Proof.
  unfold call,inst_step. rewrite Target,Args,Checked. cbn [ptr_cap].
  now rewrite Find,Free,External.
Qed.

Lemma short : indirect_call_conv (free_signature g) r args xs = Some (ConvTrap ArgumentSize) ->
  inst_step ge fr m call = Some (IStop (Trap ArgumentSize)).
Proof. intro Size. rewrite dispatch. unfold indirect_free. now rewrite Size. Qed.

Context (p : ptr) (words : option (list class * list class)).
Hypothesis Convert : indirect_call_conv (free_signature g) r args xs = Some (Converted [WPtr p] words).
Hypothesis Linked : ge_free ge (WPtr p) m = free_res (WPtr p) m.

Lemma refused why : free_res (WPtr p) m = Some (RTrap why,m) ->
  inst_step ge fr m call = Some (IStop (Trap why)).
Proof. intro Stop. rewrite dispatch. unfold indirect_free. now rewrite Convert,Linked,Stop. Qed.

Lemma continued m' o e : free_res (WPtr p) m = Some (ok,m') ->
  (match r with CVoid => o = RetVoid | CResult _ P => o = Ret (WPtr (mkPtr 0 CNone))
   | CResult _ W | CResult _ L | CResult _ Double => o = Ret (WInt 0) | _ => False end) ->
  returned_env r o (fr_env fr) = Some e ->
  inst_step ge fr m call = Some (IContinue e (fr_locals fr) m').
Proof.
  intros Success Result Bind. rewrite dispatch. unfold indirect_free. rewrite Convert,Linked,Success.
  unfold indirect_call_conv in Convert. destruct (Nat.ltb _ _) in Convert; [discriminate|].
  destruct (map2_option _ _ _) in Convert; [|discriminate]. injection Convert as _ <-.
  destruct r as [|d k|ds]; [|destruct k|]; try contradiction; subst o; cbn in Bind |- *;
    injection Bind as <-; reflexivity.
Qed.
End Free.

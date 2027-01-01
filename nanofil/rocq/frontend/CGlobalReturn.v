(** A function can return a structure in registers or copy it to a
    destination supplied by its caller. We check the words in the
    first case and recover the destination from the saved scope in
    the second. *)
From Stdlib Require Import List.
From Frontend Require Import CLowerState CLower CLowerScope CGlobalTerms CGlobalState CGlobalFrame.
From Frontend Require CGlobalEmit CGlobalMemory CGlobalFinish CScopeMemory CScopeCalls.

(** A store has no value to pass on. Its scope and builder proofs
    together give the next statement a usable state. *)
Lemma effect s (r : l_res unit) : keeps s r ->
  (built s -> forall x u, r = LOk x u -> built u) -> result any s r.
Proof.
  intros K H. apply lift; [exact K|]. intros [B _] x u E. split; [exact I|exact (H B x u E)].
Qed.

Lemma copy t a b s : clean a -> clean b -> result any s (copy_object t a b s).
Proof.
  intros A D. apply effect; [apply CScopeMemory.copy|]. intro B. exact (CGlobalMemory.copy t a b s B A D).
Qed.

Lemma store t v a s : clean v -> clean a -> result any s (store_typed t v a s).
Proof.
  intros V A. apply effect; [apply CScopeMemory.store|]. intro B. exact (CGlobalMemory.store t v a s B V A).
Qed.

Lemma zero a t s : clean a -> result any s (zero_object a t s).
Proof.
  intro A. apply effect; [apply CScopeMemory.zero|]. intro B. exact (CGlobalMemory.zero a t s B A).
Qed.

Lemma zero_return t s : result any s (zero_ret t s).
Proof.
  apply effect; [apply CScopeCalls.zero_return|]. intros B x u. exact (CGlobalFinish.zero t s x u B).
Qed.

(** The return destination is a hidden parameter. An expression can
    finish in a different block from the one where it started, so we
    read the guarantee about this address from the current scope. *)
Lemma aggregate_return t a l s : clean a -> result any s (return_struct t a l s).
Proof.
  intro A. apply lift; [apply CScopeCalls.returned|]. intros [B [_ P]] x u E. split; [exact I|].
  unfold return_struct in E. destruct (ret_shape _ _ _) as [[|es]|] in E; [| |discriminate].
  - change (optional (ls_sret (fs_lscope s))) in P.
    destruct (ls_sret _) as [p|] in P,E; [|discriminate].
    destruct (copy_object _ _ _ _) eqn:D in E; [|discriminate]. injection E as _ <-.
    apply CGlobalEmit.finish; [exact (CGlobalMemory.copy _ _ _ _ B A P _ _ D)|constructor].
  - pose proof (CGlobalMemory.words es a s B A) as H.
    destruct (load_words es a s) as [ws r] in H,E. destruct H as [W R]. cbn [fst] in W.
    destruct ws as [|w [|v ws]]; injection E as _ <-; apply CGlobalEmit.finish;
      try exact R; unfold ir_ret,ir_rets; unpack; assemble.
Qed.

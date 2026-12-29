(** A fast call in a thunk returns to the jump over the generic
    adapter. The other instructions never make that same call, and
    all labels inside the body are private. *)
From Stdlib Require Import List String Ascii Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout EmitOps EmitInst EmitObject EmitThunk
  Amd64Flow Amd64ProcedureLoop SelectImport.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition internal s := match s with String "p"%char _ => False | _ => True end.
Definition private l := match l with Label (LSym s) => internal s | _ => True end.
Definition ordinary l := private l /\ l <> fast_line.
Definition clean := Forall ordinary.

Local Ltac emitter xs := lazymatch xs with ?f _ => emitter f | _ => xs end.
Local Ltac scan rules := repeat (cbn beta iota zeta;
  lazymatch goal with
  | |- clean [] => apply Forall_nil
  | |- clean (_ :: _) => apply Forall_cons
  | |- Forall ordinary ?xs => change (clean xs)
  | |- clean (_ ++ _) => apply Forall_app; split
  | |- clean (flat_map _ _) => apply Forall_forall; intros ? M; apply in_flat_map in M as (? & _ & M);
      revert M; apply (proj1 (Forall_forall ordinary _))
  | |- ordinary _ => split; [exact I|discriminate]
  | |- clean (match ?x with _ => _ end) => destruct x
  | |- clean ?xs => first [rules | match goal with IH : _ |- _ => simple apply IH end |
      let f := emitter xs in unfold f at 1]
  end).
Local Ltac listing := scan ltac:(fail).

Lemma stack_words ts ls s : clean (adapter_stack ts ls (".L" ++ s)).
Proof. revert ls. induction ts; intros; cbn [adapter_stack]; listing. Qed.
Lemma reg_words ts ls s : clean (adapter_registers ts ls (".L" ++ s)).
Proof. revert ls. induction ts; intros; cbn [adapter_registers]; listing. Qed.
Lemma mixed ws ls ss : clean (save_mixed_words ws ls ss).
Proof. revert ls ss. induction ws; intros; cbn [save_mixed_words]; listing. Qed.
Lemma typed rs os : clean (thunk_typed_loads rs os).
Proof. revert os. induction rs; intros; cbn [thunk_typed_loads]; listing. Qed.
Lemma loads os rs : clean (thunk_reg_loads os rs).
Proof. revert rs. induction os; intros; cbn [thunk_reg_loads]; listing. Qed.
Lemma buffer os i : clean (thunk_buffer_copies os i).
Proof. revert i. induction os; intros; cbn [thunk_buffer_copies]; listing. Qed.
Lemma cells cs : clean (saved_generic cs).
Proof. induction cs; cbn [saved_generic flat_map] in *; listing. Qed.

Definition follows name (xs : list line) := forall k, nth_error xs k = Some fast_line ->
  nth_error xs (S k) = Some (ins0 "jmp" [sym (".L" ++ name ++ ".out")]).

Lemma skip_clean name xs ys : clean xs -> follows name ys -> follows name (xs ++ ys).
Proof.
  intros X Tail k At. destruct (lt_dec k (List.length xs)).
  - rewrite nth_error_app1 in At by lia. apply nth_error_In in At.
    apply Forall_forall with (x:=fast_line) in X; [destruct X as [_ Bad]; contradiction|assumption].
  - rewrite nth_error_app2 in At by lia. rewrite nth_error_app2,Nat.sub_succ_l by lia. now apply Tail.
Qed.

Definition path name xs := Forall private xs /\ follows name xs.
Lemma prepend name xs ys : clean xs -> path name ys -> path name (xs ++ ys).
Proof.
  intros X [P F]. split; [apply Forall_app; split; [|exact P]|now apply skip_clean].
  apply Forall_forall. intros l M. apply Forall_forall with (x:=l) in X; [exact (proj1 X)|assumption].
Qed.
Lemma one name x xs : ordinary x -> path name xs -> path name (x::xs).
Proof. intros X P. exact (prepend name [x] xs (Forall_cons _ X (Forall_nil _)) P). Qed.
Lemma fast name xs : path name xs -> path name (fast_line :: ins0 "jmp" [sym (".L" ++ name ++ ".out")] :: xs).
Proof.
  intros [P F]. split; [constructor; [exact I|constructor; [exact I|exact P]]|].
  intros [|[|k]] At; [reflexivity|discriminate|exact (F k At)].
Qed.
Lemma finish name : path name [].
Proof. split; [constructor|intros [|k]; discriminate]. Qed.

Local Ltac without_end xs := lazymatch xs with
  | [_;_] => constr:(@nil line)
  | ?x :: ?tail => let t := without_end tail in constr:(x :: t)
  | ?left ++ ?tail => let t := without_end tail in constr:(left ++ t)
  end.
Local Ltac find_getter := lazymatch goal with
  | |- In _ (_ :: _) => apply in_cons; find_getter
  | |- In _ (thunk_getter _ _ _ ++ _) => apply in_or_app; left; cbn [thunk_getter thunk_getter_call app In]; auto 10
  | |- In _ (_ ++ _) => apply in_or_app; right; find_getter
  end.
Local Ltac part := scan ltac:(first [simple apply mixed | simple apply typed | simple apply cells |
    simple apply loads | simple apply buffer | simple apply stack_words | simple apply reg_words]).

Lemma shape t name n body : name = entry_symbol (th_sig t) (name_text (th_name t)) ->
  label_pc (thunk_lines t) name = Some n ->
  skipn n (thunk_lines t) = body ++ [Dir (DSize (LSym name))] ->
  path name body /\ last body (ins0 "ret" []) = ins0 "ret" [] /\
  In (ins0 "call" [plt (getter_symbol (name_text (th_name t)))]) body.
Proof.
  intro Name. unfold thunk_lines. rewrite <- Name.
  destruct (typed_locations _ _) as [[ls ns] rest].
  destruct (channel_offsets (ar_copies (th_result t))) as [srcs|]; [|discriminate].
  destruct (channel_offsets (ar_zeros (th_result t))) as [zeros|]; [|discriminate].
  destruct (th_sig t), (th_ref t); intro At; cbn [app label_pc seek label] in At; rewrite String.eqb_refl in At; injection At as <-;
    cbn [app skipn]; intro Eq.
  all: lazymatch type of Eq with ?xs = _ => let ys := without_end xs in
    assert (Cut : body = ys ++ [ins0 "ret" []]) by
      (apply app_inv_tail with (l:=[Dir (DSize (LSym name))]); rewrite <- Eq;
       repeat first [rewrite <- app_assoc | progress cbn [app]]; reflexivity) end.
  all: subst body; clear Eq; split; [|split; [apply last_last|repeat first [rewrite <- app_assoc | progress cbn [app]]; find_getter]].
  all: repeat first [rewrite <- app_assoc | progress cbn [app]]; repeat lazymatch goal with
    | |- path _ [] => apply finish
    | |- path _ (_ :: _) => first [apply fast|apply one; [split; [exact I|discriminate]|]]
    | |- path _ (mixed_thunk_call ?form ++ _) => destruct form; cbn [mixed_thunk_call app]
    | |- path _ (_ ++ _) => apply prepend; [solve [part]|]
    end.
Qed.

(** The linker can fold instructions only inside a thunk. Its first
    line follows a label and its last line returns. A call and the
    address it pushes therefore lie on the same side of each boundary. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout Amd64ProcedureLoop Amd64LoopPredecessor
  SelectImport SelectCrossEdge FunctionImage FileCuts OrdinaryBound BodyCheck UniqueCheck.
From Backend Require LinkedIR.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma body_row {count} (files : Fin.t count -> file) i name a body : weak_body files i name a body ->
  forall k, k < List.length body -> nth_error (code (files i)) (a+k) = nth_error body k.
Proof.
  intros (t & pre & post & n & _ & _ & _ & File & _ & Eq & _ & Tail) k Bound.
  assert (Len : List.length (firstn n (EmitThunk.thunk_lines t)) = n).
  { rewrite length_firstn, Nat.min_l; [reflexivity|].
    destruct (le_dec n (List.length (EmitThunk.thunk_lines t))); [assumption|].
    rewrite skipn_all2 in Tail by lia. destruct body; discriminate. }
  rewrite File, <- (firstn_skipn n (EmitThunk.thunk_lines t)), Tail, nth_error_app2 by lia.
  rewrite <- app_assoc, nth_error_app2, Len, <- app_assoc, nth_error_app1 by lia.
  f_equal. lia.
Qed.

Lemma final_line (xs : list line) d k : S k = List.length xs -> nth_error xs k = Some (last xs d).
Proof.
  revert k. induction xs as [|x xs IH]; intros [|k] Eq; try discriminate.
  - destruct xs; [reflexivity|discriminate].
  - cbn [List.length] in Eq. specialize (IH k ltac:(lia)). destruct xs; [discriminate|exact IH].
Qed.

Theorem structure {count} (files : Fin.t count -> file) i : weak_structure files i.
Proof.
  intros Good name a body W. pose proof (body_row _ _ _ _ _ W) as Row.
  destruct W as (t & pre & post & n & Name & _ & _ & _ & At & _ & Entry & Tail).
  destruct (shape _ _ _ _ Name At Tail) as ([Private Follows] & Last & Getter).
  destruct (label_pc_source _ _ _ Entry) as (r & First & Before).
  assert (Inside : forall p, a <= p < a + List.length body -> nth_error (code (files i)) p = nth_error body (p-a)).
  { intros p Range. replace p with (a+(p-a)) at 1 by lia. apply Row. lia. }
  split.
  - intros os Built. destruct Good as (_ & _ & (os' & Built' & Listing & _) & _).
    rewrite Built in Built'. injection Built' as <-. rewrite Listing,Name in Entry. eapply before_thunks; eassumption.
  - split.
    + intros n' sig p [Target|Target] Range;
        destruct (label_pc_source _ _ _ Target) as (q & -> & Label);
        destruct (Nat.eq_dec q r) as [->|Diff].
      all: try solve [rewrite Before in Label; injection Label as Eq; apply (reserved (th_sig t) (name_text (th_name t)));
                      rewrite <- Name,Eq; intro; first [left; reflexivity|right; reflexivity]].
      all: rewrite Inside in Label by lia; apply nth_error_In in Label;
        exact ((proj1 (Forall_forall _ _) Private) _ Label).
    + split.
      * intros p op args Call. split; intro Range.
        -- destruct (Nat.eq_dec (S p) (a + List.length body)); [|lia].
           rewrite Inside in Call by lia. rewrite (final_line body (ins0 "ret" []) (p-a) ltac:(lia)),Last in Call. discriminate.
        -- destruct (Nat.eq_dec p r) as [->|]; [congruence|lia].
      * intros p Range Fast. rewrite Inside in Fast by lia. specialize (Follows _ Fast).
        assert (Bound : S (p-a) < List.length body) by (apply nth_error_Some; congruence).
        split; [replace (S p) with (a + S (p-a)) by lia; now rewrite Row|].
        exists (th_sig t),(name_text (th_name t)). now split.
Qed.

Theorem unique {count} (files : Fin.t count -> file) locate units relocate base L i D c :
  unique_continuation files locate units relocate base L i D c.
Proof. apply continuation_unique, structure. Qed.

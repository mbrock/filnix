(** We explain the push and the return in a compiled two-file example.
    The machine reaches the callee with all the caller's bits, but the
    callee binds seven. Its return satisfies the suspended caller's
    receipt. This example uses a hand-built world and calls no helper. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64ProcedureLoop Amd64File Gimso OpenIR SelectTerms SelectRuntime SelectContext SelectRep SelectFramedSafety SelectImport SelectCrossEdge FunctionImage.
From Backend Require LinkedIR ImageViews SelectFreeLink BufferedOrigin.
From Backend Require Import FastEvent ImageExtended FastPair FastEntry FastFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition receipt := fast_receives link A B w saved_bytes frame child k site [WInt wide] ArenaEntry.m.
Definition stack0 := [(Suspend i (S p) empty_frame first receipt,BufferedOrigin.ordinary)].
Definition arrive := [into i p u j 5].
Definition returned := back j i (S p) result :: arrive.

Lemma request : fast_ask link w A B first BufferedOrigin.ordinary site bind [WInt wide] [WInt 7] ArenaEntry.m p u frame input saved_bytes 5.
Proof.
  do 3 (split; [reflexivity|]). split.
  - eexists. split.
    + eexists _,(-1). split; [reflexivity|]. eapply rt_trans; [apply rt_step,open_core,step_next;reflexivity|].
      apply rt_step,open_core,step_next; reflexivity.
    + split; [reflexivity|]. split; [|reflexivity]. split; [reflexivity|]. exists (TAtom "q"),4096. repeat split.
  - split; [reflexivity|]. split; [reflexivity|]. split; [repeat split|].
    split; [exists sig; vm_compute; repeat split|]. do 3 (split; [vm_compute; reflexivity|]).
    split; [|split; [apply guard_zero; reflexivity|split; [exact registered_stack|discriminate]]].
    split; [reflexivity|]. split; [vm_compute;lia|]. split.
    + split; [exact (caller_link _ (or_introl eq_refl))|]. split; [intros x cap Bad; contradiction|].
      split; [intros x X; exact X|exact (scan _ (or_introl eq_refl))].
    + split; [|split; [reflexivity|split; [reflexivity|exact pushed]]].
      split; [|exact sources].
      split; [exact (proj1 two_files)|]. split; [exact caller_ready|].
      split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute;reflexivity|].
      split; [exact (outer_links sent)|]. split; [exact one_row|].
      exact (proj1 (slots sent (or_introl eq_refl))).
Qed.

Lemma receive : receipt result.
Proof. exists (Ret (WInt 7)),ArenaEntry.m. split; [exact delivered_seven|exact linked]. Qed.

Definition units0 (_ : Fin.t 2) := O.
Definition event0 := fast files locate no_reloc V link.
Lemma instance : event0 i p u j 5%nat empty_frame first BufferedOrigin.ordinary saved_bytes child receipt.
Proof.
  exact (fast_push files locate no_reloc V link i empty_frame first BufferedOrigin.ordinary p u j 5%nat site bind [WInt wide] [WInt 7]
    ArenaEntry.m frame input saved_bytes ltac:(vm_compute;reflexivity) request).
Qed.

Lemma more n m l z q t : replay (n+m) l z q t =
  match replay n l z q t with Some (a,b,c,d) => replay m a b c d | None => None end.
Proof.
  revert l z q t. induction n; intros; [reflexivity|]. cbn [Nat.add replay].
  destruct (nth_error _ _) as [[symb|fixed|op suf args|dir]|]; try reflexivity.
  - destruct symb; try reflexivity. apply IHn.
  - destruct (FunctionImage.step _ _ _ _ _ _ _ _) as [[[r s e|why] v]|]; try reflexivity. apply IHn.
Qed.

Lemma suffix n l z q t a b c d : replay n l z q t = Some (a,b,c,d) ->
  List.length a = List.length l -> a = l.
Proof.
  enough (replay n l z q t = Some (a,b,c,d) -> exists pre, a = List.app pre l).
  { intros E N. destruct (H E) as ([|x xs] & ->); [reflexivity|]. rewrite length_app in N. cbn in N. lia. }
  revert l z q t. induction n; intros l z q t; cbn [replay].
  - intros [= ->]. now exists [].
  - destruct (nth_error _ _) as [[symb|fixed|op suf args|dir]|]; try discriminate.
    + destruct symb; try discriminate. apply IHn.
    + destruct (FunctionImage.step _ _ _ _ _ _ _ _) as [[[r s [e|]|why] v]|]; try discriminate; [|apply IHn].
      intro E. destruct (IHn _ _ _ _ E) as (xs & ->). exists (List.app xs [e]). now rewrite <- app_assoc.
Qed.

Lemma early : run 39 = Some ([],i,p,u).
Proof.
  assert (Shape : match run 39 with Some (l,z,q,_) => l = [] /\ z = i /\ q = p | _ => False end)
    by (vm_compute; repeat split).
  assert (Pre : run 39 = Some ([],i,p,u)).
  { unfold u. destruct (run 39) as [[[[l z] q] t]|]; [|contradiction]. destruct Shape as [-> [-> ->]]. reflexivity. }
  exact Pre.
Qed.
Lemma late : replay 1 [] i p u = Some (arrive,j,5%nat,sent).
Proof.
  change (replay 1 [] i p u = Some (arrive,j,5%nat,sent)).
  assert (Line : nth_error (code (files i)) p = Some fast_line) by (vm_compute;reflexivity).
  assert (Away : foreign files locate no_reloc i fast_line u = Some (j,5%nat)) by (vm_compute;reflexivity).
  cbn [replay]. rewrite Line. cbv beta iota delta [fast_line ins] in Away |- *. unfold FunctionImage.step. cbn zeta. rewrite Away. unfold enter_local.
  match goal with |- context[if ?test then _ else _] => assert (T : test = true) by (vm_compute;reflexivity); rewrite T end.
  reflexivity.
Qed.

Lemma after n m l z q t : run n = Some (l,z,q,t) -> run (n+m) = replay m l z q t.
Proof. unfold run. intro H. rewrite more,H. reflexivity. Qed.
Lemma at40 : run 40 = Some (arrive,j,5%nat,sent).
Proof. exact (eq_trans (after 39 1 _ _ _ _ early) late). Qed.
Lemma nextRun n : run (S n) = match run n with Some (l,z,q,t) => replay 1 l z q t | None => None end.
Proof. rewrite <- (Nat.add_1_r n). exact (more n 1 [] i 5 input). Qed.
Lemma at52 : run 52 = Some (returned,i,S p,result).
Proof.
  assert (Shape : match run 51 with Some (l,z,_,_) => List.length l = 1%nat /\ z = j | _ => False end)
    by (vm_compute; repeat split).
  assert (End : match run 52 with Some (back _ _ _ _ :: _,z,q,_) => z = i /\ q = S p | _ => False end)
    by (vm_compute; repeat split).
  unfold returned,result.
  rewrite (nextRun 51) in End |- *.
  destruct (run 51) as [[[[l z] q] t]|] eqn:R; [|contradiction]. destruct Shape as [Len ->].
  assert (R2 : replay 11 arrive j 5 sent = Some (l,j,q,t)) by exact (eq_trans (eq_sym (after 40 11 _ _ _ _ at40)) R).
  pose proof (suffix _ _ _ _ _ _ _ _ _ R2 (Len : List.length l = List.length arrive)) as Eq. subst l.
  cbn [replay] in End |- *. destruct (nth_error _ _) as [[symb|fixed|op suf args|dir]|]; try contradiction.
  - destruct symb; contradiction.
  - unfold FunctionImage.step in End |- *. cbn zeta in End |- *. destruct (foreign _ _ _ _ _ _) as [[y r]|].
    + destruct (enter_local _ _ _ _) as [[[v|why] h]|]; contradiction.
    + destruct (file_step _ _ _ _ _) as [[[v|why] h]|]; try contradiction.
      destruct why as [why| | | | |x]; try contradiction; [|destruct (locate x); contradiction]. destruct why; try contradiction.
      destruct (locate _) as [[y r]|]; [|contradiction]. destruct End as [-> ->]. reflexivity.
Qed.

Lemma reached_run n l z q v : run n = Some (l,z,q,v) -> reaches files locate no_reloc i first l z q v.
Proof. apply (sound n [] i 5 input). apply begin_at; reflexivity. Qed.
Lemma no_locals z f : In (IFunc f) (program (files z)) -> local_objects f = [].
Proof. unfold files. destruct (Fin.eq_dec z i); intros [Eq|[]]; injection Eq as <-; reflexivity. Qed.

Theorem actual :
  let E := explains_extended files locate units0 no_reloc V link i first in
  reaches files locate no_reloc i first arrive j 5 sent /\ hit arrive j 5 sent /\
  E arrive stack0 j j saved_bytes child BufferedOrigin.ordinary /\
  reaches files locate no_reloc i first returned i (S p) result /\ resumed returned i (S p) result /\
  receipt result /\ E returned [] i i empty_frame first BufferedOrigin.ordinary.
Proof.
  intro E. assert (Push : E arrive stack0 j j saved_bytes child BufferedOrigin.ordinary).
  { eapply fast_call; [apply start_at|exact instance|].
    cbn [child_account]. rewrite (flat_specialization files V link first no_locals). split.
    - apply room_of_requirements with (D:=saved_bytes). apply flat_locals; [reflexivity|].
      intros g [Eq|[]]. injection Eq as <-. reflexivity.
    - intros z n g flag w0 _ _ Row. discriminate. }
  split; [exact (reached_run 40 arrive j 5 sent at40)|]. split; [vm_compute;repeat split|].
  split; [exact Push|]. split; [exact (reached_run 52 returned i (S p) result at52)|].
  split; [vm_compute;repeat split|]. split; [exact receive|].
  exact (resume_at files locate units0 no_reloc V link i first arrive [] (Suspend i (S p) empty_frame first receipt) BufferedOrigin.ordinary
    j j saved_bytes child BufferedOrigin.ordinary result Push receive).
Qed.

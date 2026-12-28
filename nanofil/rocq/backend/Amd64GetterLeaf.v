(** We run the local [[getter]] in the file that
    also contains its caller. The two nonzero cache
    words force both branches to fall through. The
    machine reaches the return after reading only
    those two words.

    We allow arbitrary calls elsewhere in the file.
    We show that this path cannot make one, even if
    the slow path contains additional calls. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64Labels Amd64LoopGuard Amd64FipCheck Amd64FipModel Amd64GetterLayout Amd64GetterCache.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The destination of the call

    We look up the getter in the complete file. A
    unique label binds the call to the actual emitted
    instructions even when several functions precede
    the declaration. *)

Definition getter_at file d start :=
  label_pc (code file) (local_getter d) = Some start /\
  placed_at (code file) start (warm_lines d).

Lemma getter_emitted file d pre post :
  plain_data d = true -> unique_labels (code file) = true ->
  code file = pre ++ local_lines d ++ post ->
  exists start, getter_at file d start.
Proof.
  intros Plain Unique File.
  destruct (emitted_local d Plain) as (xs & body & ys & rest & Data).
  set (prefix := pre ++ xs ++ header_lines d ++ body ++ cache_lines d ++ ys).
  assert (At : code file = prefix ++ label (local_getter d) :: warm_lines d ++ rest ++ post).
  { unfold prefix. rewrite File, Data, <- !app_assoc. reflexivity. }
  exists (S (List.length prefix)). split.
  - eapply label_pc_at; eauto.
  - rewrite At. intros k l Line.
    rewrite nth_error_app2 by lia. replace (S (List.length prefix) + k - List.length prefix)
      with (S k) by lia. cbn [nth_error].
    rewrite nth_error_app1; [exact Line|]. apply nth_error_Some. now rewrite Line.
Qed.

Lemma getter_instruction file d start i :
  getter_at file d start -> i <= 6 ->
  exists name suffix args,
    nth_error (warm_lines d) i = Some (Ins name suffix args) /\
    nth_error (code file) (start+i) = Some (Ins name suffix args) /\
    direct_target (Ins name suffix args) = None.
Proof.
  intros [_ At] Bound.
  destruct i as [|[|[|[|[|[|[|i]]]]]]]; try lia;
    (do 3 eexists; split; [reflexivity|split; [now apply At|reflexivity]]).
Qed.

(** ## States along the fast path

    Each test can leave some flags undefined. We
    keep both choices to account for every state at
    every instruction, including the return. *)

Definition cache_state base s (first last : havoc) (i : nat) :=
  match i with
  | 0 => s
  | 1 => set_reg S64 RAX base s
  | 2 => cache_pair base s
  | 3 | 4 => cache_test base (cache_pair base s) first
  | _ => cache_test base (cache_test base (cache_pair base s) first) last
  end.

Lemma cache_advance d rt gp base s first last h i l :
  warm_cache d rt gp base s -> i < 6 -> nth_error (warm_lines d) i = Some l ->
  procedure_step rt h l (cache_state base s first last i) =
    Some (Continue None, cache_state base s
      (if Nat.eqb i 2 then h else first) (if Nat.eqb i 4 then h else last) (S i)).
Proof.
  intros Warm Bound Line. pose proof (warm_value _ _ _ _ _ Warm) as [_ NZ].
  destruct i as [|[|[|[|[|[|i]]]]]]; try lia;
    injection Line as <-; cbn [cache_state Nat.eqb].
  - exact (cache_address_step _ _ _ _ _ h Warm).
  - apply cache_lower_step with (gp:=gp). eapply warm_stable; [exact Warm| |]; reflexivity.
  - exact (cache_test_address _ _ _ _ _ h Warm).
  - now apply cache_nonzero.
  - exact (cache_test_lower _ _ _ _ _ h first Warm).
  - now apply cache_nonzero.
Qed.

Definition cache_pop base s first last :=
  set_reg S64 RSP (get_reg S64 RSP s + 8) (cache_state base s first last 6).

Lemma cache_return rt base s first last h :
  procedure_step rt h (ins0 "ret" []) (cache_state base s first last 6) =
    if accessible S64 (get_reg S64 RSP s) s
    then Some (Stop (Returned (read_at S64 (bytes s) (get_reg S64 RSP s))),
               cache_pop base s first last)
    else None.
Proof. reflexivity. Qed.

(** ## Every visit and every return

    We show that each visit follows the path we
    computed. A call or label in the middle would
    contradict the instruction at the current line. *)

Section Visit.
Context {file : assembly} {d : local_data} {start : nat} {rt : linkage} {gp base : Z}
        {s : machine} {link : continuation} {summaries : returns}.
Hypothesis Found : getter_at file d start.
Hypothesis Warm : warm_cache d rt gp base s.

Theorem getter_visit pc v :
  visits file rt link summaries (local_getter d) s pc v ->
  exists i first last, i <= 6 /\ pc = start+i /\ v = cache_state base s first last i.
Proof.
  intro Seen. induction Seen as [pc Entry |pc v name Seen IH At
    |pc v name suffix args h dst t next Seen IH At Direct Step Next
    |pc v l name target t next Seen IH At Direct Map Returned Next].
  - rewrite (proj1 Found) in Entry. injection Entry as <-.
    exists 0, (fun _ => false), (fun _ => false). rewrite Nat.add_0_r. auto with arith.
  - destruct IH as (i & first & last & Bound & -> & ->).
    destruct (getter_instruction _ _ _ i Found Bound) as (? & ? & ? & _ & Line & _).
    congruence.
  - destruct IH as (i & first & last & Bound & -> & ->).
    destruct (Nat.eq_dec i 6) as [->|Other].
    + pose proof (proj2 Found 6 (ins0 "ret" []) eq_refl) as Ret.
      rewrite At in Ret. injection Ret as -> -> ->. rewrite cache_return in Step.
      destruct (accessible S64 _ _); discriminate.
    + destruct (getter_instruction _ _ _ i Found Bound)
        as (op & sf & os & Getter & Line & _).
      rewrite At in Line. injection Line as -> -> ->.
      rewrite (cache_advance _ _ _ _ _ first last h i _ Warm ltac:(lia) Getter) in Step.
      injection Step as <- <-. change (Some (S (start+i)) = Some next) in Next.
      injection Next as <-. exists (S i), (if Nat.eqb i 2 then h else first),
        (if Nat.eqb i 4 then h else last). split; [lia|]. split; [lia|reflexivity].
  - destruct IH as (i & first & last & Bound & -> & ->).
    destruct (getter_instruction _ _ _ i Found Bound)
      as (? & ? & ? & _ & Line & NoCall). congruence.
Qed.

Theorem getter_finishes target t :
  finishes file rt link summaries (local_getter d) s target t ->
  accessible S64 (get_reg S64 RSP s) s = true /\
  target = read_at S64 (bytes s) (get_reg S64 RSP s) /\
  exists first last, t = cache_pop base s first last.
Proof.
  intros (pc & v & op & suffix & args & h & Seen & At & Direct & Step).
  destruct (getter_visit _ _ Seen) as (i & first & last & Bound & -> & ->).
  destruct (Nat.eq_dec i 6) as [->|Other].
  - pose proof (proj2 Found 6 (ins0 "ret" []) eq_refl) as Ret.
    rewrite At in Ret. injection Ret as -> -> ->. rewrite cache_return in Step.
    destruct (accessible S64 _ _); [|discriminate]. injection Step as <- <-.
    split; [reflexivity|]. split; [reflexivity|]. now exists first,last.
  - destruct (getter_instruction _ _ _ i Found Bound)
      as (name & sf & os & Getter & Line & _).
    rewrite At in Line. injection Line as -> -> ->.
    rewrite (cache_advance _ _ _ _ _ first last h i _ Warm ltac:(lia) Getter) in Step.
    discriminate.
Qed.

(** The return is reachable as soon as the stack word
    is mapped. No hypothesis about the availability
    of calls or the contents of the slow path enters
    this construction. *)

Theorem getter_reaches i :
  i <= 6 ->
  exists first last, visits file rt link summaries (local_getter d) s
                            (start+i) (cache_state base s first last i).
Proof.
  induction i as [|i IH]; intro Bound.
  - exists (fun _ => false), (fun _ => false). rewrite Nat.add_0_r.
    apply VisitEntry. exact (proj1 Found).
  - destruct (IH ltac:(lia)) as (first & last & Seen).
    destruct (getter_instruction _ _ _ i Found ltac:(lia))
      as (op & sf & os & Getter & Line & Direct).
    set (h := fun _ : flag => false).
    exists (if Nat.eqb i 2 then h else first), (if Nat.eqb i 4 then h else last).
    rewrite Nat.add_succ_r.
    eapply VisitInstruction with (dst:=None) (h:=h); [exact Seen|exact Line|exact Direct| |reflexivity].
    exact (cache_advance _ _ _ _ _ first last h i _ Warm ltac:(lia) Getter).
Qed.

Theorem getter_returns :
  accessible S64 (get_reg S64 RSP s) s = true ->
  exists t, finishes file rt link summaries (local_getter d) s
                     (read_at S64 (bytes s) (get_reg S64 RSP s)) t.
Proof.
  intro Map. destruct (getter_reaches 6 ltac:(lia)) as (first & last & Seen).
  exists (cache_pop base s first last).
  exists (start+6), (cache_state base s first last 6), "ret", None, [], (fun _ => false).
  split; [exact Seen|]. split; [apply (proj2 Found); reflexivity|].
  split; [reflexivity|]. rewrite cache_return, Map. reflexivity.
Qed.
End Visit.

Theorem getter_reached file d start rt gp base s link n inside u pc v :
  getter_at file d start -> warm_cache d rt gp base s ->
  reached file rt link n (local_getter d) s inside u pc v ->
  inside = local_getter d /\ u = s /\
  exists i first last, i <= 6 /\ pc = start+i /\ v = cache_state base s first last i.
Proof.
  intros Found Warm Seen. inversion Seen as [m f t j x Visit
    |m f t j x l callee sub y k z Visit At Direct Map Child]; subst.
  - split; [reflexivity|]. split; [reflexivity|]. exact (getter_visit Found Warm _ _ Visit).
  - destruct (getter_visit Found Warm _ _ Visit) as (i & first & last & Bound & -> & ->).
    destruct (getter_instruction _ _ _ i Found Bound) as (? & ? & ? & _ & Line & NoCall).
    congruence.
Qed.

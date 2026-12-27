(** A loop can jump to an instruction that has already
    executed. We keep the entire function in view and resolve
    branch targets against its symbolic labels. Each execution
    of an instruction can choose fresh undefined flags.

    We use the same instruction semantics as the forward
    procedure runner. When that runner succeeds on a piece
    with unique labels, the two runners give the same exit
    and trace for the same choices of flags. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Labels Amd64Procedure.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Resolving a jump

    The program counter counts lines from zero in the full
    piece. The entry label and a taken branch both select
    the line immediately following the label. *)

Fixpoint label_pc (code : list line) (target : string) : option nat :=
  match code with
  | [] => None
  | l :: rest =>
      match seek target l with
      | None => Some 1
      | Some _ => option_map S (label_pc rest target)
      end
  end.

Definition resume_pc code pc target :=
  match target with
  | None => Some pc
  | Some name => label_pc code name
  end.

Definition next_pc code pc dst := resume_pc code (S pc) dst.

Local Lemma seek_cases target l :
  seek target l = Some target \/
  (l = Label (LSym target) /\ seek target l = None).
Proof.
  destruct l as [[|name]| | |]; try (left; reflexivity).
  cbn [seek]. destruct (String.eqb name target) eqn:Eq; [|now left].
  apply String.eqb_eq in Eq. subst. now right.
Qed.

Lemma label_pc_at code pre target rest :
  unique_labels code = true -> code = pre ++ Label (LSym target) :: rest ->
  label_pc code target = Some (S (List.length pre)).
Proof.
  intros Unique ->.
  assert (Absent : ~ In target (symbolic_labels pre)).
  { apply avoids_labels. eapply unique_target; [exact Unique|]. now left. }
  clear Unique. induction pre as [|l pre IH].
  - cbn [app label_pc seek]. now rewrite String.eqb_refl.
  - change (~ In target (symbolic_labels ([l] ++ pre))) in Absent.
    rewrite symbolic_labels_app in Absent.
    cbn [app List.length label_pc]. destruct (seek_cases target l) as [Miss|[-> _]].
    + rewrite Miss, IH; [reflexivity|]. intro H. apply Absent, in_or_app. now right.
    + exfalso. apply Absent. now left.
Qed.

(** ## Running instructions

    One unit of fuel pays for one line that the machine
    visits. A jump skips all intervening lines. The dynamic
    instruction count advances only when an instruction
    enters the trace, so labels do not consume flag choices. *)

Definition next_tick (tick : nat) l :=
  match l with Ins _ _ _ => S tick | _ => tick end.

Fixpoint run_at (fuel : nat) (rt : linkage) (hs : nat -> nat -> havoc)
    (code : list line) (tick pc : nat) (s : machine) : procedure_result :=
  match fuel with
  | O => None
  | S k =>
      match nth_error code pc with
      | None => None
      | Some l =>
          match procedure_step rt (hs tick pc) l s with
          | None => None
          | Some (Stop why,t) => Some (why,t,[(Z.of_nat pc,t)])
          | Some (Continue dst,t) =>
              match next_pc code pc dst with
              | None => None
              | Some next =>
                  Amd64Procedure.record_instruction l (Z.of_nat pc) t
                    (run_at k rt hs code (next_tick tick l) next t)
              end
          end
      end
  end.

(** The public entry point checks label uniqueness once
    before execution. An unavailable target, an unsupported
    instruction, a memory fault or exhausted fuel gives no
    result. *)
Definition run_loop fuel rt hs entry code s :=
  if unique_labels code then
    match label_pc code entry with
    | Some pc => run_at fuel rt hs code 0 pc s
    | None => None
    end
  else None.

(** ## The forward simulation

    A forward scan can only find a target in the remaining
    suffix. Uniqueness guarantees that looking it up in the
    full piece gives exactly that position. The forward
    runner indexes undefined flags by the original line, so
    we use the static index for this comparison. *)

Local Lemma forward_suffix_at rt hs code pre ls i h tick target s why t trace fuel :
  unique_labels code = true -> code = pre ++ ls -> List.length pre = i ->
  (forall k, h k = hs (i+k)) -> List.length ls <= fuel ->
  run_from rt h ls (Z.of_nat i) target s = Some (why,t,trace) ->
  exists pc, resume_pc code i target = Some pc /\
    run_at fuel rt (fun _ => hs) code tick pc s = Some (why,t,trace).
Proof.
  intro Unique. revert pre i h tick target s trace fuel.
  induction ls as [|l ls IH]; intros pre i h tick target s trace fuel Code Len H Bound Run.
  - discriminate Run.
  - assert (Split : code = (pre ++ [l]) ++ ls) by (rewrite <- app_assoc; exact Code).
    assert (Size : List.length (pre ++ [l]) = S i)
      by (rewrite length_app, Len; cbn; lia).
    assert (Shift : forall k, h (S k) = hs (S i + k)).
    { intro k. rewrite H. now rewrite Nat.add_succ_r. }
    specialize (IH (pre ++ [l]) (S i) (fun k => h (S k))).
    cbn [run_from] in Run.
    change (Z.of_nat i + 1)%Z with (Z.succ (Z.of_nat i)) in Run.
    rewrite <- Nat2Z.inj_succ in Run.
    cbn [List.length] in Bound.
    destruct target as [dest|].
    + destruct (IH tick (seek dest l) s trace fuel Split Size Shift ltac:(lia) Run)
        as [pc [Resume Loop]].
      exists pc. split; [|exact Loop].
      destruct (seek_cases dest l) as [Miss|[Hit Found]].
      * rewrite Miss in Resume. exact Resume.
      * rewrite Found in Resume. cbn [resume_pc] in Resume. subst l.
        cbn [resume_pc]. rewrite (label_pc_at _ _ _ _ Unique Code), Len. exact Resume.
    + destruct fuel as [|fuel]; [lia|].
      assert (Line : nth_error code i = Some l).
      { rewrite Code, <- Len, nth_error_app2 by lia. now rewrite Nat.sub_diag. }
      exists i. split; [reflexivity|]. cbn [run_at]. rewrite Line.
      rewrite H, Nat.add_0_r in Run.
      destruct (procedure_step rt (hs i) l s) as [[[dst|exit] u]|] eqn:Step;
        [|exact Run|discriminate Run].
      destruct (run_from _ _ _ _ _ _) as [[[reason final] tail]|] eqn:Rest.
      * assert (Final : reason = why /\ final = t).
        { destruct l; injection Run; auto. }
        destruct Final as [-> ->].
        destruct (IH (next_tick tick l) dst u tail fuel Split Size Shift ltac:(lia) Rest)
          as [pc [Resume Loop]].
        unfold next_pc. rewrite Resume, Loop. exact Run.
      * destruct l; discriminate Run.
Qed.

Lemma forward_suffix fuel rt hs code pre ls tick target s why t trace :
  unique_labels code = true -> code = pre ++ ls -> List.length ls <= fuel ->
  run_from rt (advance hs pre) ls (Z.of_nat (List.length pre)) target s = Some (why,t,trace) ->
  exists pc, resume_pc code (List.length pre) target = Some pc /\
    run_at fuel rt (fun _ => hs) code tick pc s = Some (why,t,trace).
Proof.
  intros Unique Code Bound Run.
  exact (forward_suffix_at rt hs code pre ls _ _ tick target s why t trace fuel
    Unique Code eq_refl (fun _ => eq_refl) Bound Run).
Qed.

Lemma forward_at fuel rt hs code pre ls tick s why t trace :
  unique_labels code = true -> code = pre ++ ls -> List.length ls <= fuel ->
  run_from rt (advance hs pre) ls (Z.of_nat (List.length pre)) None s = Some (why,t,trace) ->
  run_at fuel rt (fun _ => hs) code tick (List.length pre) s = Some (why,t,trace).
Proof.
  intros Unique Code Bound Run.
  destruct (forward_suffix _ _ _ _ _ _ tick _ _ _ _ _ Unique Code Bound Run)
    as [pc [Resume Loop]].
  injection Resume as <-. exact Loop.
Qed.

Theorem forward_loop fuel rt hs entry code s why t trace :
  unique_labels code = true -> List.length code <= fuel ->
  run_procedure rt hs entry code s = Some (why,t,trace) ->
  run_loop fuel rt (fun _ => hs) entry code s = Some (why,t,trace).
Proof.
  intros Unique Bound Run.
  destruct (forward_suffix fuel rt hs code [] code 0 (Some entry) s _ _ _
    Unique eq_refl Bound Run) as [pc [Resume Loop]].
  cbn [resume_pc] in Resume. unfold run_loop. now rewrite Unique, Resume.
Qed.

(** ## Fuel and traces

    Additional fuel cannot change a successful result. The
    dynamic index of an instruction is its position in the
    trace, even if an earlier event had the same line number. *)

Lemma run_at_more fuel more rt hs code tick pc s why t trace :
  fuel <= more ->
  run_at fuel rt hs code tick pc s = Some (why,t,trace) ->
  run_at more rt hs code tick pc s = Some (why,t,trace).
Proof.
  revert more tick pc s why t trace. induction fuel as [|fuel IH]; [intros; discriminate|].
  intros [|more] tick pc s why t trace Enough; [lia|].
  cbn [run_at]. destruct (nth_error code pc) as [l|]; [|discriminate].
  destruct (procedure_step _ _ _ _) as [[[dst|exit] u]|]; [|auto|discriminate].
  destruct (next_pc _ _ _) as [next|]; [|discriminate].
  destruct (run_at fuel _ _ _ _ _ _) as [[[reason final] tail]|] eqn:Run.
  - rewrite (IH more _ _ _ _ _ _ ltac:(lia) Run). exact (fun H => H).
  - destruct l; discriminate.
Qed.

Corollary run_loop_more fuel more rt hs entry code s why t trace :
  fuel <= more ->
  run_loop fuel rt hs entry code s = Some (why,t,trace) ->
  run_loop more rt hs entry code s = Some (why,t,trace).
Proof.
  unfold run_loop. destruct (unique_labels code); [|discriminate].
  destruct (label_pc code entry); [apply run_at_more|discriminate].
Qed.

Lemma run_at_event fuel rt hs code tick pc s why t trace n i u :
  run_at fuel rt hs code tick pc s = Some (why,t,trace) ->
  nth_error trace n = Some (i,u) ->
  exists op suffix args input action,
    nth_error code (Z.to_nat i) = Some (Ins op suffix args) /\
    procedure_step rt (hs (tick+n) (Z.to_nat i)) (Ins op suffix args) input = Some (action,u).
Proof.
  revert tick pc s trace n. induction fuel as [|fuel IH]; [intros; discriminate|].
  intros tick pc s trace n. cbn [run_at].
  destruct (nth_error code pc) as [l|] eqn:At; [|discriminate].
  destruct l as [[|label]|m|op suffix args|d]; try discriminate.
  - exact (IH tick (S pc) s trace n).
  - destruct (procedure_step rt _ _ _) as [[[dst|exit] v]|] eqn:Step; [| |discriminate].
    + destruct (next_pc _ _ _) as [next|]; [|discriminate].
      destruct (run_at _ _ _ _ _ _ _) as [[[reason final] tail]|] eqn:Rest; [|discriminate].
      intro Run. injection Run as -> -> <-. destruct n as [|n].
      * intro Event. injection Event as <- <-.
        exists op,suffix,args,s,(Continue dst). now rewrite Nat2Z.id, Nat.add_0_r.
      * rewrite Nat.add_succ_r. exact (IH (S tick) next v tail n Rest).
    + intro Run. injection Run as _ _ <-. destruct n as [|[|n]]; try discriminate.
      intro Event. injection Event as <- <-.
      exists op,suffix,args,s,(Stop exit). now rewrite Nat2Z.id, Nat.add_0_r.
Qed.

Theorem loop_event fuel rt hs entry code s why t trace n i u :
  run_loop fuel rt hs entry code s = Some (why,t,trace) ->
  nth_error trace n = Some (i,u) ->
  exists op suffix args input action,
    nth_error code (Z.to_nat i) = Some (Ins op suffix args) /\
    procedure_step rt (hs n (Z.to_nat i)) (Ins op suffix args) input = Some (action,u).
Proof.
  unfold run_loop. destruct (unique_labels code); [|discriminate].
  destruct (label_pc code entry) as [pc|]; [|discriminate].
  exact (run_at_event fuel rt hs code 0 pc s why t trace n i u).
Qed.

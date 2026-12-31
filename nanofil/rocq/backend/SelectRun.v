(** A caller can prove where it will continue before it knows whether
    the callee will return. We check the call immediately. We check
    later helper requests only on paths the processor actually takes. *)

From Stdlib Require Import List String ZArith Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File Located LocatedAllocation SelectTerms Gimso SelectFile SelectFragment.
From Backend Require OpenIR OpenLocated.
Import ListNotations.

(** The router decides whether this instruction leaves the file.
    For a call that does, the caller selects a contract before seeing
    the return state. The contract includes the stack and packet checks. *)
Record policy := Policy {
  prefix : function_call -> nat -> machine -> Prop;
  leaves : line -> machine -> bool;
  request : function_call -> nat -> line -> machine -> (machine -> Prop) -> Prop;
  choice : nat -> havoc -> Prop
}.

Section Plan.
Context {rt : linkage} {code : list line} (a : addresses rt code).
Definition file_policy (hs : nat -> nat -> havoc) := Policy (amd64_reaches a)
  (fun _ _ => false) (fun _ _ _ _ _ => False) (fun p h => exists tick, h = hs tick p).

(** We extend a prefix past a label or a step within the file.
    A return from another file instead brings its own prefix, which
    includes the steps the callee took. *)
Definition extends_here r :=
  (forall c p, label_pc code (call_label c) = Some p -> prefix r c p (call_machine c)) /\
  (forall c p u n, prefix r c p u -> nth_error code p = Some (Label (LSym n)) -> prefix r c (S p) u) /\
  forall c p u op suf args h j v, let l := Ins op suf args in
    prefix r c p u -> nth_error code p = Some l -> leaves r l u = false ->
    file_step a h p l u = Some (Go j,v) -> prefix r c j v.

Context (E : OpenIR.effect) (r : policy)
  (owned : function_call -> mem -> machine -> Z -> Z -> rights -> Prop)
  (result : function_call -> procedure_exit -> machine -> outcome -> mem -> Prop)
  (ge : genv) (lo : layout) (c : function_call)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop).

(** A segment ends at the next cut. An outside call needs no local
    step and need never return. If it does return, we advance the IR
    using the result that this caller accepted. *)
Inductive tree : bool -> lconfig -> nat -> machine -> Prop :=
| leaf l p u : rep c l p u -> tree true l p u
| label_step l m p u n : nth_error code p = Some (Label (LSym n)) ->
    lreachable ge lo l m -> tree (cut (S p)) m (S p) u -> tree false l p u
| local_step l p u op suf args : let x := Ins op suf args in
    nth_error code p = Some x -> line_permission owned a ge lo c l u x -> leaves r x u = false ->
    (forall h j v, choice r p h -> file_step a h p x u = Some (Go j,v) ->
       exists m, OpenLocated.open_lreachable E ge lo l m /\ tree (cut j) m j v) ->
    (forall h why v, choice r p h -> file_step a h p x u = Some (Halt why,v) ->
       finished result ge lo c l why v) ->
    (forall h, choice r p h -> exists act v, file_step a h p x u = Some (act,v)) -> tree false l p u
| transfer l p u op suf args accept : let x := Ins op suf args in
    nth_error code p = Some x -> permitted owned a lo c l u x -> leaves r x u = true ->
    request r c p x u accept ->
    (forall v, accept v -> prefix r c (S p) v -> exists m,
       OpenLocated.open_lreachable E ge lo l m /\ tree (cut (S p)) m (S p) v) -> tree false l p u.

(** A fragment may finish at a named exit or continue through the
    next line. A foreign call returns only to the next line. An empty
    tail lets the caller reestablish the invariant there. *)
Context (post : option target -> lconfig -> machine -> Prop).
Fixpoint fragment_with (lines : list line) p l u : Prop :=
  match lines with
  | [] => post None l u
  | Label (LSym _) :: tail => fragment_with tail (S p) l u
  | (Ins _ _ _ as x) :: tail => permitted owned a lo c l u x /\
    if leaves r x u then exists accept, request r c p x u accept /\
      forall v, accept v -> prefix r c (S p) v -> exists m,
        OpenLocated.open_lreachable E ge lo l m /\ fragment_with tail (S p) m v
    else forall h, match file_step a h p x u with
      | Some (Go j,v) => exists m, OpenLocated.open_lreachable E ge lo l m /\
          ((j = S p /\ fragment_with tail j m v) \/
            exists dst, destination code p (Some dst) j /\ post (Some dst) m v)
      | Some (Halt why,v) => finished result ge lo c l why v
      | None => False end
  | _ => False end.
End Plan.

(** A caller may need evidence about allocations that the ordinary
    call contract forgets. We follow the stronger IR path to each cut
    and exit before we project the steps to the ordinary contract.
    After a transfer we extend the path with the steps supplied by
    that return, so we never have to reconstruct them from registers. *)
Theorem carry_path {rt code} (a : addresses rt code) (E F : OpenIR.effect) r owned result target ge lo c cut rep after
    root stop l pc u :
  (forall site xs m o t, E ge site xs m o t -> F ge site xs m o t) ->
  (forall last j v, OpenLocated.open_lreachable E ge lo root last -> rep c last j v -> after c last j v) ->
  (forall last why v o, OpenLocated.open_lreachable E ge lo root last ->
    result c why v o (lc_mem last) -> target c why v o (lc_mem last)) ->
  tree a E r owned result ge lo c cut rep stop l pc u -> OpenLocated.open_lreachable E ge lo root l ->
  tree a F r owned target ge lo c cut after stop l pc u.
Proof.
  intros Project Leaf Exit.
  assert (Forget : forall x y, OpenLocated.open_lreachable E ge lo x y -> OpenLocated.open_lreachable F ge lo x y).
  { intros x y Steps. induction Steps.
    - apply rt_step. destruct H; [now apply OpenLocated.located_core|].
      eapply OpenLocated.located_import; [eassumption|eassumption|eassumption|apply Project; eassumption|eassumption..].
    - apply rt_refl.
    - eapply rt_trans; eassumption. }
  revert stop l pc u. fix IH 5. intros stop l pc u T Path.
  destruct T as [l pc u State|l next pc u n At Steps Tail|l pc u op suf args x At Permit Stay Next Halt Progress|
    l pc u op suf args accept x At Permit Away Ask Resume].
  - apply leaf. exact (Leaf _ _ _ Path State).
  - eapply label_step; [exact At|exact Steps|]. apply (IH _ _ _ _ Tail).
    eapply rt_trans; [exact Path|now apply OpenLocated.lift_run].
  - eapply local_step; [exact At|exact Permit|exact Stay| | |exact Progress].
    + intros h j v Choice Step. destruct (Next h j v Choice Step) as (m & Steps & More).
      exists m. split; [now apply Forget|]. apply (IH _ _ _ _ More). eapply rt_trans; eassumption.
    + intros h why v Choice Step. specialize (Halt h why v Choice Step).
      destruct why as [[j| |]| | | | |]; try exact Halt.
      all: destruct Halt as (last & o & Steps & Final & Reason & Result); exists last,o;
        split; [exact Steps|]; split; [exact Final|]; split; [exact Reason|];
        eapply Exit; [eapply rt_trans; [exact Path|now apply OpenLocated.lift_run]|exact Result].
  - eapply transfer; [exact At|exact Permit|exact Away|exact Ask|]. intros v Accept Prefix.
    destruct (Resume v Accept Prefix) as (m & Steps & More). exists m. split; [now apply Forget|].
    apply (IH _ _ _ _ More). eapply rt_trans; eassumption.
Qed.

(** The invariant promises a segment whenever the processor reaches
    its first line. Accepting a possible result alone cannot establish
    that the processor returned with that result. *)
Definition pending r c (body : nat -> machine -> Prop) p u := prefix r c p u -> body p u.

Section Bridge.
Context {rt : linkage} {code : list line} (a : addresses rt code)
  (E : OpenIR.effect) (owned : function_call -> mem -> machine -> Z -> Z -> rights -> Prop)
  (result : function_call -> procedure_exit -> machine -> outcome -> mem -> Prop)
  (ge : genv) (lo : layout) (c : function_call).

(** A file never transfers control to another listing. At each step,
    the processor can choose exactly the flags that the schedule offers
    at some tick for this line. *)
Theorem file_tree_equivalence hs cut rep stop l p u :
  tree a E (file_policy a hs) owned result ge lo c cut rep stop l p u <->
  @SelectFile.segment E owned result rt code a hs ge lo cut rep c stop l p u.
Proof.
  split; revert stop l p u; fix IH 5; intros stop l p u Run.
  - destruct Run as [l p u R|l m p u n At Path Tail|l p u op suf args x At Permit Local Next Halt Progress|
      l p u op suf args accept x At Permit Away Request Resume].
    + now apply SelectFile.leaf.
    + eapply cross_label; [exact At|exact Path|exact (IH _ _ _ _ Tail)].
    + eapply execute; [exact At|exact Permit| | |].
      * intros tick j v Step. destruct (Next _ j v (ex_intro _ tick eq_refl) Step) as (m & Path & More).
        exists m. split; [exact Path|exact (IH _ _ _ _ More)].
      * intros tick why v. exact (Halt _ why v (ex_intro _ tick eq_refl)).
      * intro tick. exact (Progress _ (ex_intro _ tick eq_refl)).
    + discriminate Away.
  - destruct Run as [l p u R|l m p u n At Path Tail|l p u op suf args At Permit Next Halt Progress].
    + now apply leaf.
    + eapply label_step; [exact At|exact Path|exact (IH _ _ _ _ Tail)].
    + eapply local_step; [exact At|exact Permit|reflexivity| | |].
      * intros h j v [tick ->] Step. destruct (Next tick j v Step) as (m & Path & More).
        exists m. split; [exact Path|exact (IH _ _ _ _ More)].
      * intros h why v [tick ->]. exact (Halt tick why v).
      * intros h [tick ->]. exact (Progress tick).
Qed.

(** We can reuse a proof about a list of instructions if none of
    them can call another file. Each step the old proof takes in the
    IR is still available when we allow outside calls. The processor
    skips labels without consulting the router. *)
Theorem instruction_fragment_lift r post lines p l u :
  Forall (fun x => match x with Ins _ _ _ => forall v, leaves r x v = false | _ => True end) lines ->
  SelectFragment.fragment_with owned result a c ge lo post lines p l u ->
  fragment_with a E r owned result ge lo c post lines p l u.
Proof.
  intros Local. revert p l u. induction Local as [|x lines Here Rest IH]; intros p l u Run.
  - exact Run.
  - destruct x as [[z|n]|fixed|op suf args|d]; try exact Run.
    + exact (IH (S p) l u Run).
    + cbn [fragment_with]. rewrite Here. destruct Run as [Permit Next]. split; [exact Permit|].
      intro h. specialize (Next h). destruct (file_step a h p (Ins op suf args) u) as [[[j|why] v]|]; try exact Next.
      destruct Next as (m & Path & [ [Same Tail] | Exit ]).
      * exists m. split; [now apply OpenLocated.lift_run|]. left. split; [exact Same|now apply IH].
      * exists m. split; [now apply OpenLocated.lift_run|now right].
Qed.

Theorem local_fragment_lift r post lines p l u :
  Forall (fun x => forall v, leaves r x v = false) lines ->
  SelectFragment.fragment_with owned result a c ge lo post lines p l u ->
  fragment_with a E r owned result ge lo c post lines p l u.
Proof.
  intro Local. apply instruction_fragment_lift. eapply Forall_impl; [|exact Local].
  intros x Here. destruct x; auto.
Qed.
End Bridge.

(** We prove that the allocator receives every input
    it needs. A caller can use a source invariant at
    each block. This lets the compiler appeal to the
    IR validator's [[dominance]] check without
    computing a register map first. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof RegsLiveTotal RegsGenKill RegsLivePaths RegsColorSafe RegsCandidates
  RegsValidatorComplete.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## A local rule for proving that inputs exist

    The caller describes which blocks are reachable
    and which temporaries can enter each block.
    The conditions below follow a read backwards
    through any number of blocks and stop at its
    definition or a parameter. *)

Record justifies (bs : list rblock) (params : list nat)
    (reachable : nat -> Prop) (available : nat -> nat -> Prop) : Prop := {
  begins : reachable 0;
  initial_inputs : forall t, available 0 t -> In t params;
  immediate : forall b t, In b bs -> reachable (rb_idx b) ->
    generated b t -> available (rb_idx b) t;
  phi_input : forall b next p t,
    In b bs -> In next bs -> In (rb_idx next,p) (rb_succs b) ->
    reachable (rb_idx b) -> ~ killed b t ->
    In t (phi_edge_uses_raw (rb_idx b) (rb_phis next)) -> available (rb_idx b) t;
  successor : forall b j p, In b bs -> In (j,p) (rb_succs b) ->
    reachable (rb_idx b) ->
    reachable j /\ forall t, available j t -> ~ killed b t -> available (rb_idx b) t
}.

Theorem justified_inputs bs params reachable available :
  justifies bs params reachable available -> supplied bs params.
Proof.
  intros [First Start Reads Phi Edge] t Need. apply Start.
  enough (Reach : forall i, required bs t i -> reachable i -> available i t)
    by (exact (Reach 0 Need First)).
  intros i Used. induction Used as
    [b Member Use|b next p Member Target Jump Through Use|b j p Member Jump Through Later IH];
    intro Here.
  - exact (Reads _ _ Member Here Use).
  - exact (Phi _ _ _ _ Member Target Jump Here Through Use).
  - destruct (Edge _ _ _ Member Jump Here) as [There Inputs]. exact (Inputs t (IH There) Through).
Qed.

(** ## The keys of the class map

    The allocator converts the keys in the class map
    to natural numbers. The numbering pass starts with
    an empty map and can only add natural indices. *)

Definition natural_numbering (st : nmap nat * ZMap.t class * list name * nat) :=
  natural_keys (snd (fst (fst st))).

Lemma record_natural st n k :
  natural_numbering st -> natural_numbering (record_temp_def st n k).
Proof.
  destruct st as [[[tm cm] ns] i]. cbn [record_temp_def].
  intro Keys. destruct (nm_mem n tm); [exact Keys|].
  intros z c Hit. cbn [fst snd] in Hit. unfold zmap_add_nat in Hit.
  destruct (Z.eq_dec (Z.of_nat i) z) as [<-|Other]; [lia|].
  rewrite ZF.add_neq_o in Hit by exact Other. exact (Keys _ _ Hit).
Qed.

Lemma parameter_keys ps st :
  natural_numbering st -> natural_numbering (number_params ps st).
Proof.
  revert st. induction ps as [|[k n] ps IH]; intros st Keys; [exact Keys|].
  apply IH. now apply record_natural.
Qed.

Lemma phi_keys phis st :
  natural_numbering st -> natural_numbering (number_phis phis st).
Proof.
  revert st. induction phis as [|[n k pairs] phis IH]; intros st Keys; [exact Keys|].
  apply IH. now apply record_natural.
Qed.

Lemma instruction_keys ins st :
  natural_numbering st -> natural_numbering (number_block_insts ins st).
Proof.
  revert st. induction ins as [|i ins IH]; intros st Keys; [exact Keys|].
  apply IH. revert st Keys. induction (Validate.inst_temp_defs i) as [|[n k] ds More];
    intros st Keys; [exact Keys|]. apply More. now apply record_natural.
Qed.

Theorem numbering_keys bs ps :
  natural_numbering
    (number_func_blocks bs (number_params ps (nm_empty, ZMap.empty class, [], 0))).
Proof.
  assert (Empty : natural_numbering (nm_empty, ZMap.empty class, [], 0)).
  { intros z k Hit. cbn [fst snd] in Hit. rewrite ZF.empty_o in Hit. discriminate. }
  pose proof (parameter_keys ps _ Empty) as Keys.
  set (st := number_params _ _) in *. clearbody st.
  revert st Keys. induction bs as [|b bs IH]; intros st Keys; [exact Keys|].
  apply IH. now apply instruction_keys, phi_keys.
Qed.

(** The two files need a function object and a helper that copies the
    argument packet. We check the helper against its contract for every
    input the runtime accepts. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Checks Amd64Published Amd64NativeHeap SelectFootprint
  Amd64Aux SelectTerms SelectHeap SelectRuntime SelectRep SelectImport SelectCrossEdge PacketImage PacketHeap.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma pin D n b : function_lower (rebind shared D) n = Some b -> n = TAtom "leaf" /\ b = 41040.
Proof.
  cbn [shared rebind function_lower]. destruct (name_eqb n (TAtom "leaf")) eqn:E; [|discriminate].
  apply term_eqb_eq in E. intros [= <-]. auto.
Qed.
Lemma read_fixed v a : fixed v -> 2048 <= a -> a+8 <= 45000 -> accessible S64 a v = true /\ word_at v a = read_at S64 image a.
Proof.
  intros Fix L H. split; [apply all_mapped_spec|apply read_at_agree]; intros i I; apply Fix; change (0 <= i < 8) in I; lia.
Qed.
Lemma generic D : generic_header (rebind shared D) 41040 36224.
Proof.
  split; [vm_compute; easy|]. intros v t (_ & Fix & _).
  destruct (read_fixed v 41056 Fix ltac:(lia) ltac:(lia)) as [M H].
  destruct (read_fixed v 41048 Fix ltac:(lia) ltac:(lia)) as [N G]. exact (conj M (conj H (conj N G))).
Qed.
Lemma borrowed D c v : above (call_machine c) -> 128 <= stack v ->
  borrowed_storage (rebind shared D) c promote_name v (reply v).
Proof.
  intros [L [T S]] Bound. split; [reflexivity|]. split.
  - intros x I _ _. apply away. unfold lent,cc,cc_at in I. lia.
  - split; [intros _ Apart; split; [|exact Apart]|].
    + split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
    + split; [reflexivity|]. split.
      { intros x Meta. split; [apply away; pose proof (metadata_range _ _ Meta); lia|reflexivity]. }
      split.
      { split.
        - intros origin p o Link P. split; [apply same; lia|]. split; [intro; apply same; lia|].
          intros _ i [Lo _]. apply same. lia.
        - intros p o Link P _ q Aux _. apply same. exact (storage_floor v (stack v) p o q 96 ltac:(lia) ltac:(lia) Aux). }
      split; [apply same; exact T|]. unfold cache_effect. change (may_publish (rebind shared D) promote_name) with false.
      intros; discriminate.
Qed.
Lemma called D n v t : checked_input (rebind shared D) n v -> helper n v = Some t ->
  n = promote_name /\ t = reply v /\ 128 <= stack v.
Proof.
  intro Input. destruct (checked_valid _ _ _ Input) as [->|Report].
  - change (helper promote_name v) with (if available v then Some (reply v) else None).
    destruct (available v) eqn:T; [|discriminate]. intros [= <-]. unfold available in T.
    rewrite !andb_true_iff,Z.leb_le in T. tauto.
  - repeat destruct Report as [E|Report]; try contradiction; subst n; discriminate.
Qed.
Lemma runtime_ok D i : high D -> honest (rebind shared D) (rt (pair i)).
Proof.
  intro High. destruct (either_file i) as [->| ->];
    [change (honest (rebind shared D) (runtime left_rows left_code))|change (honest (rebind shared D) (runtime right_rows right_code))];
    constructor; try (unfold contract; intros; discriminate); try (intros ? ? _; reflexivity); try reflexivity.
  all: try solve [intros n which o info [E|[E|[E|[E|[]]]]]; inversion E; subst; split; reflexivity].
  all: try solve [intros n b Row; destruct (pin _ _ _ Row) as [-> ->]; split; [reflexivity|]; intros v t (_ & Fix & _);
    destruct (read_fixed v 41024 Fix ltac:(lia) ltac:(lia)) as [A B]; destruct (read_fixed v 41032 Fix ltac:(lia) ltac:(lia)) as [C E];
    split; [vm_compute; easy|exact (conj eq_refl (conj A (conj B (conj C E))))]].
  all: try solve [intros n b v t _ Row _ _ _ _; destruct (pin _ _ _ Row) as [-> ->];
    exists (set_reg S64 RDX 41040 (set_reg S64 RAX 41040 v)); repeat split; try reflexivity;
    intros r Other; destruct r; try reflexivity; exfalso; apply Other; cbn; auto].
  all: try solve [intros v t [M _]; exists 32; split; [reflexivity|]; split; [vm_compute; easy|];
    apply all_mapped_spec; intros j I; change (0 <= j < 4) in I; apply M; lia].
  all: try solve [intros v t _ Call; change ((if available v then Some (reply v) else None) = Some t) in Call;
    destruct (available v) eqn:T; [injection Call as <-; now apply promotion|discriminate]].
  all: try solve [intros n Report v t _ Call; repeat destruct Report as [E|Report]; try contradiction; subst n; discriminate].
  all: try solve [intros c n v t I Above Call; destruct (called _ _ _ _ I Call) as [-> [-> S]]; now apply borrowed].
  all: try solve [intros c n v t I _ Call _ x P; destruct (called _ _ _ _ I Call) as [-> [-> S]]; split; [apply away; now apply High|reflexivity]].
  all: try solve [intros n v I Ordinary Failed; destruct (checked_valid _ _ _ I) as [->|Report]; [exists Exhausted; reflexivity|contradiction]].
  all: try solve [intros n v why I _ Stop; destruct (checked_valid _ _ _ I) as [->|Report];
    [injection Stop as <-; now left|repeat destruct Report as [E|Report]; try contradiction; subst n; discriminate]].
  all: try solve [unfold atomic_update; intros c v K t ro arrays b p Input; destruct (checked_valid _ _ _ Input) as [Bad|Report];
    [discriminate|repeat destruct Report as [Bad|Report]; try discriminate; contradiction]].
  all: try solve [intros n c v K t ro arrays [Bad|Report]; [discriminate|repeat destruct Report as [Bad|Report]; try discriminate; contradiction]].
Qed.

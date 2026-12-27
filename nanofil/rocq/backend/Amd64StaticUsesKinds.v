(** Which operations can reuse a previous [[check]]? The
    validator and the fusion pass answer this question with
    separate functions. We prove that they agree at every
    [[raw-access|raw access]].

    Scalar loads, scalar stores and ordinary heap pointer
    loads can reuse a check. Pointer stores and atomic
    operations must have a test immediately before them.
    This holds even in a block that no execution reaches. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Validate Evidence Walk Single Invariant.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Amd64Lowering
  Amd64RawLoad Amd64RawStore Amd64LoopOperand Amd64NativeReusePlan
  Amd64ReusePosition Amd64CompiledAccess Amd64StaticUses.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.

(** ## The decision to reuse a check

    A load from a local pointer slot and a load from the heap
    use different effects. Fusion recognizes exactly the
    protocol that the validator accepts for reuse. *)

Lemma reuse_decisions raw q x off need :
  Validate.raw_access raw = Some (q,x,off,need) ->
  Fuse.reusable raw = if reusing_access raw x then Some (q,off) else None.
Proof.
  destruct raw as [d cls op args| |w delta v a|delta v a es| | | | | | | ]; try discriminate.
  - destruct op; try discriminate. all: destruct args as [|[p| |] tail]; try discriminate.
    all: try (destruct tail; try discriminate).
    all: intro Raw; injection Raw as <- <- <- <-; destruct cls; reflexivity.
  - destruct a; try discriminate. intro Raw. injection Raw as <- <- <- <-. reflexivity.
  - destruct a; try discriminate. intro Raw. injection Raw as <- <- <- <-. reflexivity.
Qed.

Lemma standalone_decision md f b k raw rest q x off need :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  pending_check (b_insts b) k = None ->
  reusing_access raw x = true.
Proof.
  intros Valid Fn Block Here Raw Pending.
  pose proof (raw_position_checked _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Raw) as Md.
  destruct (validated_position _ _ _ _ _ _ Md Fn Block Here)
    as (entry & live & out & _ & _ & _ & _ & _ & Walk).
  rewrite Pending in Walk. cbn [step_tail] in Walk.
  destruct (walks_cons _ _ _ _ _ Walk) as (tail & after & Step & _).
  rewrite checked_inst_rest_generic in Step by exact (raw_access_not_special _ _ Raw).
  unfold generic_rest in Step. rewrite Raw in Step.
  destruct (reusing_access raw x); [reflexivity|discriminate].
Qed.

(** ## The scalar and pointer families

    The integer transfer theorem takes the width of the
    memory operand. A pointer read follows the shadow lookup
    protocol. We list floating point operations separately
    since their register classes use different proofs. *)

Inductive reuse_family : access -> Prop :=
| IntegerReuse ac z : integer_payload ac = Some z -> reuse_family ac
| PointerReuse d off place : reuse_family (ALoadPointer d off load_effects place)
| SingleReuse d off place : reuse_family (ALoad d Single LdS off place)
| DoubleReuse d off place : reuse_family (ALoad d Double LdD off place)
| ExtendedReuse d off place : reuse_family (ALoad d Extended LdX off place)
| FloatingStoreReuse w off v place :
    w = Ws \/ w = Wd \/ w = Wx -> reuse_family (AStore w off v place).

Local Lemma scalar_load_family md classes d k t off q dst :
  valid_inst md classes (Let d k (RawLoad t off) [Tmp q]) = true ->
  reuse_family (ALoad d k t off dst).
Proof.
  intro Valid. cbn [valid_inst] in Valid.
  destruct k; rewrite !andb_true_iff in Valid; destruct Valid as [[[_ Result] _] _].
  all: destruct t as [| | | |narrow]; try discriminate Result;
    try apply SingleReuse; try apply DoubleReuse; try apply ExtendedReuse.
  all: try destruct narrow; eapply IntegerReuse; reflexivity.
Qed.

Local Lemma scalar_store_family md classes w off v q dst :
  valid_inst md classes (RawStore w off v (Tmp q)) = true ->
  reuse_family (AStore w off v dst).
Proof.
  destruct w; try discriminate; intros _;
    first [eapply IntegerReuse; reflexivity|apply FloatingStoreReuse; auto].
Qed.

Lemma selected_reuse_family md classes raw q off p ac :
  valid_inst md classes raw = true ->
  Fuse.reusable raw = Some (q,off) ->
  Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac ->
  reuse_family ac.
Proof.
  intros Valid Reuse Selected. unfold Fuse.reusable in Reuse.
  repeat match type of Reuse with
  | (if effects_eqb ?es load_effects then _ else _) = _ =>
      destruct (effects_eqb es load_effects) eqn:Protocol;
        [apply Amd64NativeReusePlan.ordinary_load in Protocol; subst es|discriminate]
  | (match ?t with _ => _ end) = _ => destruct t; try discriminate
  end.
  all: injection Reuse as <- <-.
  all: cbn [Fuse.proven_access] in Selected;
    unfold name_eqb in Selected; rewrite term_eqb_refl in Selected; injection Selected as <-.
  all: first [apply PointerReuse
             |eapply scalar_load_family; exact Valid
             |eapply scalar_store_family; exact Valid].
Qed.

Definition standalone_kind raw q x off need :=
  Validate.raw_access raw = Some (q,x,off,need) /\
  reusing_access raw x = true /\ Fuse.reusable raw = Some (q,off) /\
  forall p ac, Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac ->
    reusable_kind ac /\ reuse_family ac.

Theorem standalone_supported md f b k raw rest q x off need :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  pending_check (b_insts b) k = None ->
  standalone_kind raw q x off need.
Proof.
  intros Valid Fn Block Here Raw Pending.
  pose proof (standalone_decision _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Raw Pending) as Yes.
  pose proof (reuse_decisions _ _ _ _ _ Raw) as Reuse. rewrite Yes in Reuse.
  split; [exact Raw|]. split; [exact Yes|]. split; [exact Reuse|].
  intros p ac Selected.
  destruct (reusable_selection _ _ _ _ _ Reuse Selected) as (_ & _ & Kind & _).
  split; [exact Kind|]. destruct (skipn_cons _ _ _ _ _ Here) as [Index _].
  pose proof (validated_inst _ _ _ _ Valid Fn Block (nth_error_In _ _ Index)) as Inst.
  exact (selected_reuse_family _ _ _ _ _ _ _ Inst Reuse Selected).
Qed.

(** ## Operations that must have their own test

    A [[cas]] and a pointer store both need an adjacent
    test. So does a pointer load that uses the atomic or
    local protocol. These requirements follow from the
    validator before we inspect the emitted code. *)

Definition needs_pair raw :=
  match raw with
  | Let _ _ (RawCas _ _) _ | RawStorePointer _ _ _ _ => True
  | Let _ _ (RawLoadPointer _ es) _ => es <> load_effects
  | _ => False
  end.

Lemma no_reuse_protocol raw q x off need :
  Validate.raw_access raw = Some (q,x,off,need) ->
  needs_pair raw -> reusing_access raw x = false.
Proof.
  destruct raw as [d cls op args| | |delta v a es| | | | | | | ]; try contradiction.
  - destruct op; try contradiction.
    all: destruct args as [|[p| |] tail]; try discriminate.
    all: try (destruct tail; try discriminate).
    all: intro Raw; injection Raw as <- <- <- <-; try reflexivity.
    all: destruct cls; try reflexivity.
    intros Different. cbn [reusing_access].
    destruct (effects_eqb _ _) eqn:Protocol; [|reflexivity].
    now apply Amd64NativeReusePlan.ordinary_load in Protocol.
  - destruct a; try discriminate. intro Raw. injection Raw as <- <- <- <-. reflexivity.
Qed.

Definition required_pair f pl code b k raw rest q off :=
  exists test j,
    pending_check (b_insts b) k = Some test /\
    k = S j /\ skipn j (b_insts b) = test :: raw :: rest /\
    off = 0%Z /\ paired_test q test /\ paired_in_code f pl code b test raw q.

Theorem classified_position sy md f pl code b k raw rest q x off need :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  required_pair f pl code b k raw rest q off \/
  (pending_check (b_insts b) k = None /\ standalone_kind raw q x off need /\
   static_reuse md f pl code b k raw q).
Proof.
  intros Valid Fn Block Here Raw Lower Emit.
  pose proof (static_access_in_function _ _ _ _ _ _ _ _ _ _ _ _ _
    Valid Fn Block Here Raw Lower Emit) as Site.
  unfold static_access in Site.
  destruct (pending_check (b_insts b) k) as [test|] eqn:Pending.
  - left. destruct Site as (Zero & (j & Index & Prep) & Shape).
    exists test,j. exact (conj Pending (conj Index (conj Prep (conj Zero Shape)))).
  - right. split; [reflexivity|]. split; [|exact Site].
    exact (standalone_supported _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Raw Pending).
Qed.

Corollary required_pair_in_function sy md f pl code b k raw rest q x off need :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  reusing_access raw x = false ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  required_pair f pl code b k raw rest q off.
Proof.
  intros Valid Fn Block Here Raw No Lower Emit.
  destruct (classified_position _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Raw Lower Emit)
    as [Pair|(_ & (_ & Yes & _) & _)]; [exact Pair|congruence].
Qed.

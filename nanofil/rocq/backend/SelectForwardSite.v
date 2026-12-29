(** When a program reuses a [[check]], the processor first computes
    the address and then transfers the bytes. We identify the original
    instruction and the register that supplies its pointer. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate Dominance.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine
  Amd64RawLoad Amd64RawStore Amd64AllocatedHome Located LocatedAllocation SelectDriver
  SelectAccessSource SelectLayout SelectWindows SelectLoadForm SelectStoreForm SelectForwardUse SelectForwardForm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive transfer (x : plan_item) (q : name) (off : Z) : inst -> access_type -> rights -> list line -> Prop :=
| reading d k t z r : integer_load t k = Some z -> nm_find d (rc_reg (context x)) = Some r ->
    temp x d k = true -> kept x d = true ->
    transfer x q off (Let d k (RawLoad t off) [Tmp q]) (XLoad t) Read (rraw_load (context x) t k d)
| writing w v z k : integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
    rc_framed (context x) = true -> store_value x v k = true ->
    transfer x q off (RawStore w off v (Tmp q)) (XWidth w) Write (rraw_store (context x) w v).

Lemma forward_shape x e xs : forward_item x e = true -> selected_chunk (prepared_insts xs) e ->
  exists p off lead raw trail q kind need tail,
    xs = lead ++ raw::trail /\ prepared_insts lead = [] /\ prepared_insts trail = [] /\
    filter unlocated xs = [raw] /\ Validate.raw_access raw = Some (q,kind,off,need) /\
    forward_base x p off = true /\ transfer x q off raw kind need tail /\
    forall b src, nm_find p (rc_reg (context x)) = Some src ->
      reinst_lines (context x) b e = ins "lea" "q" [Layout.mem off (hreg64 src);reg "rax"] :: tail.
Proof.
  unfold forward_item. repeat match goal with
  | |- (match ?v with _ => _ end) = _ -> _ => destruct v eqn:?; try discriminate end.
  all: rewrite !andb_true_iff; intros [[Data Home] Good] Pick.
  all: destruct (original_reuse _ _ _ _ Pick eq_refl) as (lead & raw & trail & q & Code & Lead & Trail & Only & Access).
  - apply load_source in Access. subst raw.
    do 9 eexists. split; [exact Code|]. split; [exact Lead|]. split; [exact Trail|]. split; [exact Only|].
    split; [reflexivity|]. split; [exact Good|]. split; [eapply reading; eassumption|].
    intros b src Reg. cbn [reinst_lines rpinst_lines access_place access_offset rraw_access]. now rewrite Reg.
  - apply store_source in Access. subst raw.
    do 9 eexists. split; [exact Code|]. split; [exact Lead|]. split; [exact Trail|]. split; [exact Only|].
    split; [reflexivity|]. split; [exact Good|]. split; [eapply writing; eassumption|].
    intros b src Reg. cbn [reinst_lines rpinst_lines access_place access_offset rraw_access]. now rewrite Reg.
Qed.

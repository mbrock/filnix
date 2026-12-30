(** The target word of a fast call names the public entry. A function
    with a private entry still needs its public argument moves when
    the caller uses a pointer. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow
  Amd64File Amd64StaticUsesLines Amd64AuditCompiler Amd64ProcedureLoop Amd64Survives SelectLayout
  SelectDriver SelectRuntime SelectEntryLabels Amd64LoopPredecessor.
Import ListNotations.
Local Open Scope Z_scope.

Lemma listed_entry os i g pl rc name :
  listing os i g pl rc ->
  label_pc (output_lines os) name = Some (start os (Item i g pl rc Entry)) ->
  entry_label (output_lines os) name = true.
Proof.
  intros File Label. pose proof (implementation_entry _ _ _ _ _ File) as Impl.
  destruct File as [tail Code]. destruct (label_pc_source _ _ _ Label) as (k & K & At).
  cbn [start index fn lowered context action] in K. unfold head,allocated_head in Code.
  unfold symbol_lines in Code,K. rewrite !length_app in K. cbn [length] in K.
  rewrite Code, <- !app_assoc in At.
  do 3 rewrite nth_error_app2 in At by (cbn [length]; lia).
  cbn [length] in At. match type of At with nth_error _ ?j = _ => replace j with 1%nat in At by lia end.
  injection At as Eq. now rewrite <- Eq.
Qed.

Lemma fast_target os {rt} (a : addresses rt (output_lines os)) w ge n b sig entry i g pl rc v m :
  honest w rt -> represents_memory w v m -> function_lower w n = Some b ->
  lookup n (ge_globals ge) = Some (mkPtr b (Fn n)) ->
  find_fn ge n = Some (Semantics.Defined g) -> fn_name g = n ->
  fast_object w n = Some (sig,entry) -> listing os i g pl rc ->
  label_pc (output_lines os) (impl_symbol sig (name_text n)) = Some (start os (Item i g pl rc Entry)) ->
  function_check_res ge (mkPtr b (Fn n)) = Some ok /\ word_at v (b+16) = sig /\
  line_at a (word_at v b) = Some (start os (Item i g pl rc Entry)).
Proof.
  intros H Hist Pin Lookup _ _ Row Listed Label.
  destruct (linked_fast _ _ H _ _ _ Row) as (base & generic & Lower & Link & _ & Read).
  rewrite Pin in Lower. injection Lower as <-. destruct (Read _ _ Hist) as (_ & Addr & _ & Tag & _).
  split; [unfold function_check_res; cbn [ptr_cap]; rewrite Lookup; cbn [ptr_addr]; now rewrite Z.eqb_refl|].
  split; [exact Tag|]. rewrite Addr. rewrite (linked _ _ a _ _ Label) in Link. injection Link as Eq.
  rewrite <- Eq. apply (enters_at _ _ _ _ _ Label); [|exact (listed_entry _ _ _ _ _ _ Listed Label)].
  destruct Listed as [tail Code]. cbn [start index fn lowered context action]. unfold head,allocated_head in Code.
  rewrite Code, !length_app.
  assert (Positive : (0 < length (rentry_lines rc (entry_plan g pl)))%nat) by apply Nat.lt_0_succ. lia.
Qed.

(** A pointer call must enter through the public argument moves.
    A private address in the fast slot violates the linker's contract
    even when both labels belong to the same function. *)
Example private_entry_denied w rt n b sig entry v m :
  function_lower w n = Some b -> fast_object w n = Some (sig,entry) ->
  represents_memory w v m -> symbol_address rt (private_label (name_text n)) = Some (word_at v b) ->
  symbol_address rt (private_label (name_text n)) <> symbol_address rt (impl_symbol sig (name_text n)) ->
  ~ honest w rt.
Proof.
  intros Lower Row Hist Private Distinct Honest.
  destruct (linked_fast _ _ Honest _ _ _ Row) as (base & generic & Pin & Public & _ & Read).
  rewrite Lower in Pin. injection Pin as <-. destruct (Read _ _ Hist) as (_ & Word & _).
  apply Distinct. now rewrite Private,Word,Public.
Qed.

(** The target word of a fast call names the public entry. A function
    with a private entry still needs its public argument moves when
    the caller uses a pointer. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow
  Amd64File Amd64StaticUsesLines Amd64AuditCompiler Amd64ProcedureLoop Amd64Survives SelectLayout
  SelectDriver SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fast_target os {rt} (a : addresses rt (output_lines os)) w ge n b sig entry i g pl rc v m :
  honest w rt -> represents_memory w v m -> function_lower w n = Some b ->
  lookup n (ge_globals ge) = Some (mkPtr b (Fn n)) ->
  find_fn ge n = Some (Semantics.Defined g) -> fn_name g = n ->
  fast_object w n = Some (sig,entry) -> listing os i g pl rc ->
  label_pc (output_lines os) (impl_symbol sig (name_text n)) = Some (start os (Item i g pl rc Entry)) ->
  function_check_res ge (mkPtr b (Fn n)) = Some ok /\ word_at v (b+16) = sig /\
  line_at a (word_at v b) = Some (start os (Item i g pl rc Entry)).
Proof.
  intros H Hist Pin Lookup _ _ Row [tail Code] Label.
  destruct (linked_fast _ _ H _ _ _ Row) as (base & generic & Lower & Link & _ & Read).
  rewrite Pin in Lower. injection Lower as <-. destruct (Read _ _ Hist) as (_ & Addr & _ & Tag & _).
  split; [unfold function_check_res; cbn [ptr_cap]; rewrite Lookup; cbn [ptr_addr]; now rewrite Z.eqb_refl|].
  split; [exact Tag|]. rewrite Addr. apply resolve. split.
  - cbn [start index fn lowered context action]. unfold head,allocated_head in Code.
    rewrite Code, !length_app.
    assert (Positive : (0 < length (rentry_lines rc (entry_plan g pl)))%nat) by apply Nat.lt_0_succ. lia.
  - rewrite (linked _ _ a _ _ Label) in Link. now injection Link.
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

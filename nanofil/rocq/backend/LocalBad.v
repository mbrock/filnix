(** A loader can resolve every symbol and still write the wrong address.
    We erase the adapter address and let the memory relation describe
    those bytes. The static checks pass, but the sender cannot return. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Flow Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64ProcedureLoop
  Gimso SelectRuntime SelectRep SelectImport SelectCrossEdge FunctionImage PacketFixture
  PacketImage PacketHeap PacketRuntime LocalImage SelectDriver SelectFamilies ImageViews LocalTable.
From Backend Require LocalRule SameFileVariadic Joint SelectInvoke.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition corrupt := mkMachine (regs input) (flags input) (write_at S64 (bytes input) 41048 0) (mapped input).
Definition bad := mkFunctionCall (call_label first) sender [null] m corrupt.
Definition bad_world := SelectRuntime.World valid (borrows shared)
  (fun v t => low v /\ (forall x, 2048 <= x < 45000 -> bytes v x = bytes corrupt x /\ mapped v x = true) /\
    ((m_regions t = [] /\ bytes v 0 = 0) \/ (m_regions t = [obj] /\ header v)))
  (lock_state shared) (getter_pair shared) (data_cache shared) origins 2064
  (function_lower shared) (fast_object shared) (imported shared) [] empty_frame (0,0).
Definition bad_view := @ImageViews.constant 1 bad_world.
Definition test v := (word_at v 41056 =? 0) && (word_at v 41048 =? 36224) && (word_at v 41472 =? 33088).
Example memory : represents_memory shared input m /\ represents_memory bad_world corrupt m.
Proof.
  split; split; [intros x _; reflexivity| |intros x _; reflexivity|].
  all: split; [intros x _; now split|left; now split].
Qed.
Example negative : test input = true /\ test corrupt = false /\ checks bad_view bad = repeat true 5 /\
  LocalTable.visit bad_view 500 177 corrupt = None.
Proof. vm_compute. repeat split. Qed.
Definition pieces := Eval vm_compute in match force_pieces (module_code_allocated together) with Some os => os | None => [] end.
Lemma found : exists x, In x (items together) /\ LocalRule.arm raw units bind bad_view [] root pieces x = true /\ In x chosen.
Proof.
  assert (List.filter (fam_variadic together) (items together) = chosen) as Eq by (vm_compute; reflexivity).
  assert (Back : forall x, In x chosen -> In x (items together)).
  { intros x H. rewrite <- Eq in H.
    exact (proj1 (proj1 (filter_In (fam_variadic together) x (items together)) H)). }
  let xs := eval unfold chosen in chosen in lazymatch xs with ?x :: _ => exists x end.
  split; [apply Back; now left|].
  split; [vm_compute; reflexivity|now left].
Qed.
Lemma actual : variadic_site together (TAtom "leaf") leaf.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. exists sender. eexists; eexists; eexists.
  split; [right; now left|]. split; [left; reflexivity|left; reflexivity].
Qed.
Theorem rejected : ~ LocalRule.targets_by raw units bind bad_view [] (local bad_view).
Proof.
  intro Words. destruct found as (x & Member & Hit & Choice).
  assert (Build : force_pieces (module_code_allocated together) = Some pieces) by (vm_compute; reflexivity).
  pose proof (LocalRule.loader raw units bind bad_view [] root pieces x Words Build Member Hit) as Load.
  destruct Choice as [<-|[]].
  unfold SameFileVariadic.loader in Load.
  specialize (Load _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl actual).
  destruct Load as (b & body & adapter & Base & [_ Header] & Address & _).
  vm_compute in Base. injection Base as <-.
  destruct (Header corrupt m (proj2 memory)) as (_ & _ & _ & Wrong).
  assert (At : label_pc listing (impl_symbol 0 "leaf") = Some 54%nat) by (vm_compute; reflexivity).
  rewrite (Address _ At) in Wrong. vm_compute in Wrong. discriminate.
Qed.

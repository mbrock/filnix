(** A loader can resolve every symbol and still write the wrong words.
    We erase the adapter address in one image and change the signature
    in another. Both satisfy the runtime contracts and pass the static
    checks, but neither replay returns zero. *)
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

Definition erased := write_at S64 contents 41048 0.
(** The [[thunk]] compares the signature with the caller's tag at line
    389. Writing that tag makes the comparison succeed, so the branch
    skips the generic path that a variadic callee needs. *)
Definition tagged := write_at S64 contents 41056 250885634217.
Definition valid_input data := honest (at_file (view_at data) root) (rt (raw root)) /\
  represents_memory (at_file (view_at data) root) (machine_at data) m.
Example memory : valid_input erased /\ valid_input tagged.
Proof.
  split; split; try (apply (runtime_honest _ empty_frame); [intros x X; contradiction|reflexivity|reflexivity]).
  all: split; [intros x _; reflexivity|]. all: split; [intros x _; now split|left; now split].
Qed.
Definition words data := let v := machine_at data in (word_at v 41048, word_at v 41056, word_at v 41472).
Definition missed data := checks (view_at data) (call_at data) = repeat true 5 /\
  LocalTable.visit (view_at data) 500 177 (machine_at data) = None.
Example negative : words contents = (36224,0,33088) /\ words erased = (0,0,33088) /\
  words tagged = (36224,250885634217,33088) /\ missed erased /\ missed tagged.
Proof. vm_compute. repeat split. Qed.
Definition pieces := Eval vm_compute in match force_pieces (module_code_allocated together) with Some os => os | None => [] end.
Lemma found data : exists x, In x (items together) /\ LocalRule.arm raw units bind (view_at data) [] root pieces x = true /\ In x chosen.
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
Lemma required data : valid_input data -> LocalRule.targets_by raw units bind (view_at data) [] (local (view_at data)) ->
  word_at (machine_at data) 41056 = 0 /\ word_at (machine_at data) 41048 = 36224.
Proof.
  intros [_ Memory] Words. destruct (found data) as (x & Member & Hit & Choice).
  assert (Build : force_pieces (module_code_allocated together) = Some pieces) by (vm_compute; reflexivity).
  pose proof (LocalRule.loader raw units bind (view_at data) [] root pieces x Words Build Member Hit) as Load.
  destruct Choice as [<-|[]].
  unfold SameFileVariadic.loader in Load.
  specialize (Load _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl actual).
  destruct Load as (b & body & adapter & Base & [_ Header] & Address & _).
  vm_compute in Base. injection Base as <-.
  destruct (Header (machine_at data) m Memory) as (_ & Tag & _ & Target).
  assert (At : label_pc listing (impl_symbol 0 "leaf") = Some 54%nat) by (vm_compute; reflexivity).
  rewrite (Address _ At) in Target. exact (conj Tag Target).
Qed.
Theorem rejected : ~ LocalRule.targets_by raw units bind (view_at erased) [] (local (view_at erased)).
Proof. intro H. pose proof (proj2 (required erased (proj1 memory) H)) as E. vm_compute in E. discriminate. Qed.
Theorem rejected_tag : ~ LocalRule.targets_by raw units bind (view_at tagged) [] (local (view_at tagged)).
Proof. intro H. pose proof (proj1 (required tagged (proj2 memory) H)) as E. vm_compute in E. discriminate. Qed.

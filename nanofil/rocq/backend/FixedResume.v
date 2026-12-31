(** The call at the end of the [[fast-generic-convention|adapter]] prologue pushes the address
    of the first epilogue instruction. No cut can interrupt the
    epilogue before it restores the public return address. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64File Amd64AuditCompiler Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64Compiled Gimso SelectRep SelectTerms SelectRuntime SelectDriver SelectInv SelectMap
  SelectRoutes SelectGenericLines SelectRetained.
From Backend Require SelectHomes BufferEntry FixedPosition ProviderScan.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma return_pc md os {rt} (a : addresses rt (output_lines os)) family f name tag need ws res q :
  let pop := stack_bytes (SelectHomes.stack_words f) in let lines := prologue name need ws pop in
  let resume := q + List.length lines in let tail := epilogue name res pop in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  all_in_family family md = true -> In (IFunc f) md -> BufferEntry.result_ok (fn_ret f) = true ->
  Abi.public_object f = Some (FastAndGeneric tag need ws res) -> BufferEntry.label f = Some name ->
  label_pc (output_lines os) name = Some q -> line_at a (address_of a resume) = Some resume /\
  placed_at (output_lines os) resume tail /\ forall j, resume <= j < resume + List.length tail -> cuts os md j = false.
Proof.
  intros pop lines resume tail Built Unique All Member Kind Object Label At.
  unfold BufferEntry.label in Label. rewrite Object in Label. injection Label as Name.
  change ((".L" ++ name_text (fn_name f) ++ "..generic")%string = name) in Name.
  assert (Result : In (fn_ret f) [RVoid;RClass W;RClass L;RClass P;RClass Double]).
  { destruct (fn_ret f) as [k| | |]; try destruct k; cbn in *; intuition discriminate. }
  destruct (FixedPosition.position os md family f tag need ws res Built Unique All Member Object)
    as (_ & pc & Found & Body & Inside). rewrite Name in Found,Body,Inside. rewrite At in Found. injection Found as <-.
  destruct (split_entry name _ _ _ _ _ Object Result) as (_ & _ & _ & _ & _ & Split).
  rewrite Split in Body,Inside. fold pop lines tail in Body,Inside.
  destruct (placed_split _ _ _ _ Body) as [Prefix Both]. fold resume in Both.
  destruct (placed_split _ _ _ _ Both) as [Exit Report]. destruct (placed_cons _ _ _ _ Report) as [Mark _].
  assert (Bound : resume + List.length tail < List.length (output_lines os)) by (apply nth_error_Some; congruence).
  split.
  - apply (placed_return a q lines Prefix ltac:(fold resume; lia)). unfold lines,prologue. rewrite !app_assoc. do 3 eexists. reflexivity.
  - split; [exact Exit|]. rewrite !length_app in Inside. unfold resume. intros. apply Inside. lia.
Qed.

Local Open Scope Z_scope.
Lemma linked w c u K m : let s := call_machine c in caller_roots w K s m ->
  top_link s u = top s -> tls u = tls s -> stack u < stack s ->
  mapped u = mapped s -> metadata_kept w s u -> (forall x, stack s <= x -> bytes u x = bytes s x) ->
  callers_linked w s u u.
Proof.
  intros s Roots Top TLS Below Map Meta Above.
  destruct (ProviderScan.copy w c s u K m (proj1 (initial_map _ _ _ _ Roots))
    (ProviderScan.original _ _ _ _ Roots) (initial_slots _ _ _ _ Roots) eq_refl Top Map Meta Above) as [Links _].
  assert (Eq : top_link u u = top_link s s) by (unfold top_link; rewrite TLS; exact Top).
  unfold callers_linked in *. rewrite Eq,TLS. intros p o L. destruct (Links p o L) as [High Rest].
  fold s in High. split; [lia|exact Rest].
Qed.

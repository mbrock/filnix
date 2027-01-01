(** The public entry check must reject a short argument buffer, a missing
    target and a pointer with the wrong lower bound. We change one word
    at a time and rule out every call site that might explain the new state. *)

From Stdlib Require Import List ZArith Lia String.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Checks SelectTerms SelectRep SelectRuntime SelectImport
  SelectGenericRead BufferedOrigin SelectCrossEdge FunctionImage MainFiles MainReplay MainSpace MainCells.
From Backend Require BufferEntry BufferBody FixedActivation SelectFlow SelectGenericStep SelectGenericLocal EntryTarget.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition two := mkCallSite (TAtom "entry") (CResult (TAtom "r") W) (fn_name main)
  [Arg L (Const argc);Arg P (Const 12288)] [] JRetVoid.
Example enough : BufferEntry.cells W0 (with_arguments (shorter 16) [WInt argc;ptr]) keep writable two (call_arguments first) None.
Proof.
  unfold BufferEntry.cells. do 4 (split; [vm_compute; repeat constructor|]). split.
  - split; [exists argc,0; vm_compute; repeat split|]. split; [|exact I].
    exists 12288,12288; split; [split; reflexivity|split; [reflexivity|apply lower]].
  - split; [repeat constructor; vm_compute; easy|repeat constructor; vm_compute; easy].
Qed.
Example insufficient : ~ FixedActivation.admission W0 (files root) (shorter 8).
Proof.
  unfold FixedActivation.admission. rewrite (eq_refl : fixed_buffer (shorter 8) = true).
  intros (_ & _ & _ & site & xs & Entry & _).
  destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & _ & words & K & ro & fr & (_ & N & _ & Size & _) & _).
  change (8 = 8 * Z.of_nat (List.length (site_args site))) in Size. change (2 <= List.length (site_args site))%nat in N. lia.
Qed.
Definition edit a x := mkFunctionCall (call_label first) main (call_arguments first) mem0 (set_bytes (write_at S64 image a x) initial).

(** The fast address belongs to the right function but cannot receive the packet. *)
Example swapped_entry : EntryTarget.check raw V providers root (edit (b+8) (pos entry)) = false.
Proof. vm_compute. reflexivity. Qed.

Example unresolved : exists log p u, reaches files locate relocate root (edit b 0) log root p u /\
  p = 73%nat /\ get_reg S64 RSI u = b /\ word_at u b = 0 /\
  match nth_error (code (files root)) p with
  | Some l => FunctionImage.step files locate relocate root p (fun _ => false) l u = None
  | None => False end.
Proof. apply (at_step 7); [reflexivity|vm_compute;repeat split]. Qed.
Example wrong_target : ~ FixedActivation.admission W0 (files root) (edit b 0).
Proof.
  unfold FixedActivation.admission. rewrite (eq_refl : fixed_buffer (edit b 0) = true).
  intros (_ & _ & _ & site & xs & (_ & _ & _ & Body & _) & _).
  pose proof (BufferBody.memory_at_entry _ _ _ Body) as Hist.
  pose proof (proj2 (word _ _ 17760 Hist ltac:(unfold fixed;intros;lia))) as E. vm_compute in E. discriminate.
Qed.

(** The adapter copies the bad lower bound into R8 even though RCX still
    holds the right address for the argument vector. *)
Example wrong_lower_run : exists log p u, reaches files locate relocate root (edit 520 4096) log root p u /\
  p = 5%nat /\ get_reg S64 RCX u = 12288 /\ get_reg S64 R8 u = 4096.
Proof. apply (at_step 8); [reflexivity|vm_compute; repeat split]. Qed.
Example wrong_lower : ~ FixedActivation.admission W0 (files root) (edit 520 4096).
Proof.
  unfold FixedActivation.admission. rewrite (eq_refl : fixed_buffer (edit 520 4096) = true).
  intros (_ & _ & _ & site & xs & Entry & _).
  destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & _ & words & K & ro & fr & (_ & Enough & Rule & _ & Packet & _) & _).
  set (v := call_machine (edit 520 4096)).
  assert (Types : Forall (fun p => In (fst p) [W;L;P;Double]) (fn_params main)).
  { constructor; [now left|]. constructor; [right; right; now left|constructor]. }
  destruct (SelectGenericRead.conversion (with_arguments (edit 520 4096) xs) _ v _
    (proj2 (SelectFlow.null_home W0 K mem0 ro v 0) eq_refl) Types 0 (buffer_args (site_args site)) xs
    ltac:(lia) ltac:(change (0+2 <= 32); lia) ltac:(unfold buffer_args; now rewrite length_map) Packet)
    as (ys & zs & Conv & Given & Reads).
  rewrite SelectGenericLocal.saved_conversion in Conv.
  pose proof (SelectGenericStep.conversion main (site_result site) (site_args site) xs ys Enough
    (or_intror (or_introl eq_refl)) Conv) as Eq.
  change (indirect_call_conv main (site_result site) (site_args site) xs = Some (Converted [WInt 1;ptr] words)) in Rule.
  rewrite Rule in Eq. injection Eq as Y _. subst ys.
  inversion Given; subst. match goal with H : adapted _ _ [ptr] _ |- _ => inversion H; subst end.
  repeat match goal with H : Forall2 _ _ (_::_) |- _ => inversion H; subst; clear H end.
  match goal with H : home_lower _ _ _ _ _ ?lw _ |- _ =>
    match goal with R : channel _ _ _ lw |- _ => destruct R as (i & flag & _ & _ & Off & Read) end;
    injection Off as E; rewrite <- E in Read; change (4096 = lw) in Read; subst lw;
    destruct H as [[[Native _]|(i' & r & At & Dead & _)]|[(n & Bad & _)|[(b0 & Bad & _)|(k & j & Bad & _)]]] end; try discriminate.
  - inversion Native as [|id r At Addr Cap]. destruct (only mem0 _ _ eq_refl At) as [-> _]. discriminate.
  - destruct (only mem0 _ _ eq_refl At) as [_ ->]. discriminate.
Qed.

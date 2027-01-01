(** Without a caller frame or a published global, this start cannot
    root its pointer argument. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectFootprint Amd64Word Amd64Memory Amd64Machine Amd64Checks SelectTerms SelectRep SelectRuntime SelectImport
  SelectGenericRead BufferedOrigin SelectCrossEdge FunctionImage.
From Backend Require BufferEntry FixedActivation SelectFlow SelectGenericStep SelectGenericLocal.
From Backend Require Import MainFiles MainReplay MainSpace.
Import ListNotations.
Local Open Scope Z_scope.

Definition detached := set_bytes (write_at S64 (bytes initial) 144 0) initial.
Definition first := mkFunctionCall (call_label MainFiles.first) main (call_arguments MainFiles.first) mem0 detached.

(** Every path through a shadow starts at a stack slot or a published cache. *)
Lemma no_seed w K s o m i : top s = 0 ->
  (forall n g flag, data_cache w n = Some (g,flag) -> False) -> ~ traced w K s o m i.
Proof.
  intros Empty NoCache Path.
  assert (Absent : forall p a, linked_frame s o p a -> False).
  { intros p a Link. induction Link; contradiction. }
  induction Path as [b (p & a & Link & _)|b (p & a & Link & _)|n g flag Row Pub|b obj a d t Prev IH];
    [exact (Absent p a Link)|exact (Absent p a Link)|exact (NoCache _ _ _ Row)|exact IH].
Qed.

(** Any packet that converts to this argument vector must retain its live object. *)
Lemma kept_argv w K ro site xs words :
  BufferEntry.cells w (with_arguments first xs) K ro site (call_arguments first) words -> K argv.
Proof.
  intros (_ & Enough & Rule & _ & Packet & _).
  assert (Types : Forall (fun p => In (fst p) [W;L;P;Double]) (fn_params main)).
  { constructor; [now left|]. constructor; [right; right; now left|constructor]. }
  destruct (SelectGenericRead.conversion (with_arguments first xs) _ detached _
    (proj2 (SelectFlow.null_home w K mem0 ro detached 0) eq_refl) Types 0 (buffer_args (site_args site)) xs
    ltac:(lia) ltac:(change (0+2 <= 32); lia) ltac:(unfold buffer_args; now rewrite length_map) Packet)
    as (ys & zs & Conv & Given & _).
  rewrite SelectGenericLocal.saved_conversion in Conv.
  pose proof (SelectGenericStep.conversion main (site_result site) (site_args site) xs ys Enough
    (or_intror (or_introl eq_refl)) Conv) as Eq.
  change (indirect_call_conv main (site_result site) (site_args site) xs = Some (Converted [WInt 1;ptr] words)) in Rule.
  rewrite Rule in Eq. injection Eq as Y _. subst ys.
  inversion Given; subst. match goal with H : adapted _ _ [ptr] _ |- _ => inversion H; subst end.
  match goal with H : home_lower _ _ _ _ _ _ _ |- _ =>
    destruct H as [[[_ [Bad|(i & Cap & Ki)]]|(i & r & At & Dead & _)]|[(n & Bad & _)|[(b0 & Bad & _)|(k & i & Bad & _)]]] end; try discriminate.
  - unfold object_cap in Cap. destruct (ro i); [discriminate|]. injection Cap as E. now subst.
  - destruct (only mem0 _ _ eq_refl At) as [_ ->]. discriminate.
Qed.

(** Changing the call site or the raw words cannot repair the missing root. *)
Theorem refused : ~ FixedActivation.admission W0 (files root) first.
Proof.
  unfold FixedActivation.admission. rewrite (eq_refl : fixed_buffer first = true).
  intros (_ & _ & _ & site & xs & Entry & _).
  destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & _ & words & K & ro & fr &
    Cells & _ & _ & _ & _ & (_ & _ & (_ & _ & Roots) & _) & _).
  exact (no_seed W0 K detached (saved_origin detached) mem0 argv eq_refl ltac:(intros; discriminate)
    (Roots argv MainCells.region0 (kept_argv _ _ _ _ _ _ Cells) eq_refl)).
Qed.

(** Even a leaf that omits the [[frame]] link subtracts its stack
    space from the stack pointer. AMD64 sign-extends the immediate
    in that instruction. We recover the bound on every function's
    stack space from the successful encoding of the whole object. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Validate.
From Backend Require Import Asm Encode Plan Abi Layout Regs Amd64Word Amd64Frame
  Amd64StaticUsesLines Amd64Compiled Amd64AuditCompiler SelectRep.
From Backend Require SelectPollLayout Amd64EmitFrame Gimso.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition adjustment n := ins "sub" "q" [imm n; reg "rsp"].

(** The encoder chooses a short immediate when it can. Both encodings
    start with the same signed range check on the full operand. *)
Theorem adjustment_fits st n :
  (exists next, Encode.step reg_table form_table st (adjustment n) = inl next) <->
  fits_signed S32 n = true.
Proof.
  assert (Form : sm_find (mnemonic "sub" (Some "q")) form_table = Some (FAlu 5 W64)) by (vm_compute; reflexivity).
  assert (Args : dec_all reg_table [imm n; reg "rsp"] = Some [PImm n; PReg (mkreg 4 C64)]) by reflexivity.
  unfold adjustment, ins, Encode.step. rewrite Form, Args.
  cbn [encode_form alu imm_norm]. rewrite fits_signed_iff.
  change (size_modulus S32 / 2) with 2147483648.
  destruct (fits32 n) eqn:Fit.
  - unfold fits32 in Fit. rewrite andb_true_iff, !Z.leb_le in Fit.
    split; [lia|]. intros _. destruct (fits8 n); eexists; reflexivity.
  - unfold fits32 in Fit. rewrite andb_false_iff, !Z.leb_gt in Fit.
    split; [intros [next H]; discriminate|lia].
Qed.

(** A batch stops at the first error. If it succeeds, each line it
    consumed has an encoder state in which that line succeeds. *)
Local Definition accepted l := exists st next, Encode.step reg_table form_table st l = inl next.

Local Lemma batch n st ls next rest : steps_n reg_table form_table n st ls = inl (next,rest) ->
  List.length rest = (List.length ls - n)%nat /\ (Forall accepted rest -> Forall accepted ls).
Proof.
  revert st ls. induction n as [|n IH]; intros st [|l ls] Run;
    try (injection Run as <- <-; split; [cbn; lia|auto]).
  cbn [steps_n] in Run. destruct (Encode.step _ _ st l) as [mid|] eqn:E; [|discriminate].
  destruct (IH _ _ Run) as [Len More]. split; [exact Len|].
  intro Tail. constructor; [exists st,mid; exact E|now apply More].
Qed.

Local Lemma batches fuel st ls next : (List.length ls <= fuel)%nat ->
  steps_runs reg_table form_table fuel st ls = inl next -> Forall accepted ls.
Proof.
  revert st ls. induction fuel as [|fuel IH]; intros st [|l ls] Bound Run;
    try solve [constructor|cbn in Bound; lia].
  cbn [steps_runs] in Run. destruct (steps_n _ _ 256 st (l :: ls)) as [[mid rest]|] eqn:E; [|discriminate].
  destruct (batch _ _ _ _ _ E) as [Len More]. apply More. eapply IH; [|exact Run].
  cbn [List.length] in Bound,Len. lia.
Qed.

(** Successful object encoding gives each emitted line a successful
    step, independently of how the encoder divides the file into batches. *)
Theorem runs rest_first ls obj l : encode_lines rest_first ls = inl obj ->
  In l ls -> exists st next, Encode.step reg_table form_table st l = inl next.
Proof.
  unfold encode_lines. destruct (steps _ _) as [st|] eqn:Run; [|discriminate]. intros _ At.
  pose proof (batches _ _ _ _ (Nat.le_refl _) Run) as All.
  exact (proj1 (Forall_forall _ _) All l At).
Qed.

Theorem encoded rest_first ls obj n : encode_lines rest_first ls = inl obj ->
  In (adjustment n) ls -> fits_signed S32 n = true.
Proof.
  intros Enc At. destruct (runs _ _ _ _ Enc At) as [before Step].
  now apply (adjustment_fits before n).
Qed.

(** The public and private entries meet before the subtraction. The
    choice to link the frame affects only the instructions after it. *)
Lemma emitted sy f pl code : function_code_allocated sy f pl = Some code ->
  exists rc, allocated_context sy f pl = Some rc /\ In (adjustment (depth rc)) code.
Proof.
  intro Emit. destruct (allocated_body_at _ _ _ _ Emit) as (rc & tail & C & _ & ->).
  exists rc. split; [exact C|]. apply in_or_app. left. unfold allocated_head.
  apply in_or_app. right. apply in_or_app. right. unfold rentry_lines.
  apply in_or_app. left. right. right. now left.
Qed.

Theorem module_bound md outputs rest_first obj f pl rc :
  force_pieces (module_code_allocated md) = Some outputs ->
  encode_lines rest_first (output_lines outputs) = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  fits_signed S32 (depth rc) = true.
Proof.
  intros Built Encoded Member Low C. apply In_nth_error in Member as [i At].
  destruct (emitted_function_piece _ _ _ _ Built At) as (p & code & L & Emit & Piece).
  rewrite Low in L. injection L as <-. destruct (emitted _ _ _ _ Emit) as (ctx & Eq & Here).
  rewrite C in Eq. injection Eq as <-. apply (encoded _ _ _ _ Encoded).
  unfold output_lines. apply in_concat. exists code. split; [|exact Here]. apply in_concat.
  exists [code]. split; [now apply nth_error_In in Piece|now left].
Qed.

(** A frame size is a multiple of sixteen. The largest such positive
    immediate is sixteen bytes below the first value that overflows.
    The displacement check alone would allow that first overflow. *)
Theorem frame_range md sy f pl rc : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  (fits_signed S32 (depth rc) = true <-> 0 <= depth rc <= 2147483632).
Proof.
  intros V M L C. rewrite fits_signed_iff.
  change (size_modulus S32 / 2) with 2147483648.
  pose proof (Amd64EmitFrame.base_bounds _ _ (SelectPollLayout.ready _ _ _ _ _ V M L C)).
  pose proof (Z.div_mod (depth rc) 16 ltac:(lia)) as D.
  rewrite (SelectPollLayout.aligned _ _ _ _ C) in D. unfold depth in *. lia.
Qed.

Theorem compiled md code rest_first obj f : valid md = Some true ->
  Gimso.compiles_to_amd64 md code -> encode_lines rest_first code = inl obj -> In (IFunc f) md ->
  exists pl rc, lower_function (module_symbols md) f = Some pl /\
    allocated_context (module_symbols md) f pl = Some rc /\
    0 <= depth rc <= 2147483632 /\ fits_signed S32 (depth rc) = true /\ frame_encodable (rc_cx rc).
Proof.
  intros V (outputs & Built & -> & _) Encoded Member.
  destruct (In_nth_error _ _ Member) as [i At].
  destruct (emitted_function_piece _ _ _ _ Built At) as (pl & lines & L & Emit & _).
  destruct (emitted _ _ _ _ Emit) as (rc & C & _).
  pose proof (module_bound _ _ _ _ _ _ _ Built Encoded Member L C) as Fit.
  exists pl,rc. split; [exact L|]. split; [exact C|].
  pose proof (proj1 (frame_range _ _ _ _ _ V Member L C) Fit) as Bounds.
  split; [exact Bounds|]. split; [exact Fit|]. unfold depth in Bounds. unfold frame_encodable. lia.
Qed.

(** We construct a successful execution for every source
    literal. Each run starts with the same writable object
    and stack. The setter has to produce the result even
    when the initial bytes were different. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Procedure Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ByteFamily Amd64ByteCertificate
  Amd64CursorExamples Amd64FipStack Amd64FipCheck Amd64FipModel
  Amd64FipProfiles Amd64FipPairs Amd64FipRun Amd64FipEndpoint Amd64FipChecked
  Amd64FipLiteral Amd64FipLiteralTable Amd64FipLiteralResult.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Evaluating the variable instruction

    We discharge the encoding check once. The evaluator
    can then compute the rest of the run with the contents
    of the target word still symbolic. *)

Definition evaluate_literal form pc l v :=
  if Nat.eqb pc 27 then
    match form with
    | ShortStore i =>
        let x := effective_address (mkAddress RAX 0) v in
        if accessible S64 x v then
          Some (Continue None,set_bytes (write_at S64 (bytes v) x (signed_at S32 i)) v)
        else None
    | WideStore i => Some (Continue None,set_reg S64 RDX (wrap S64 i) v)
    end
  else procedure_step pair_rt pair_flags l v.

Lemma literal_agree form :
  fits_store form = true ->
  agree_at (image (literal_file form)) (evaluate_literal form)
    (fun _ => procedure_step pair_rt pair_flags).
Proof.
  intros Fits pc l v At. unfold evaluate_literal. destruct (Nat.eqb pc 27) eqn:Here; [|reflexivity].
  apply Nat.eqb_eq in Here as ->.
  destruct (local_opcode_line _ _ _ (literal_opcode _ Fits)) as (name & suffix & args & Line & _ & Decode).
  change (nth_error (body_lines (literal_file form)) 27 = Some l) in At.
  rewrite Line in At. injection At as <-. rewrite (audit_decode_sound _ _ _ _ _ Decode).
  destruct form as [i|i]; [|reflexivity]. change (immediate_fits S64 i = true) in Fits.
  cbn [store_opcode audit_step]. rewrite Fits. reflexivity.
Qed.

Definition run_literal form :=
  run_file 80 (image (literal_file form)) pair_rt pair_link pair_flags 2
    read_after_name cursor_machine.

Lemma literal_returns form :
  fits_store form = true -> option_map fst (run_literal form) = Some 16384.
Proof.
  intro Fits. unfold run_literal, run_file.
  rewrite <- (run_file_agree _ _ _ _ _ (literal_agree _ Fits)).
  destruct form; vm_compute; reflexivity.
Qed.

(** ## A complete execution

    The runner supplies the control path and the ordinary
    proof of a return determines the value in RDX. The
    initial object holds 37 in its first word. *)

Lemma literal_completion form :
  fits_store form = true ->
  exists t, execution (image (literal_file form)) pair_rt pair_link 2
    read_after_name cursor_machine 16384 t.
Proof.
  intro Fits. pose proof (literal_returns _ Fits) as Observed. unfold run_literal in Observed.
  destruct (run_file _ _ _ _ _ _ _ _) as [[target t]|] eqn:Run; [|discriminate].
  injection Observed as ->. exists t. exact (run_file_sound _ _ _ _ _ _ _ _ _ _ Run).
Qed.

Theorem compiled_literal_runs n :
  exists md outputs file t,
    rooted_compile false 4 72 CMCombined (literal_source n) = Some (md,outputs,file) /\
    rooted_stack pair_area (CallBounds 72 [RCX]) 2 cursor_world /\
    stack_poll pair_area cursor_world pair_rt /\
    execution (image file) pair_rt pair_link 2 read_after_name cursor_machine 16384 t /\
    get_reg S64 RDX t = wrap S64 n.
Proof.
  destruct (literal_completion _ (store_fits n)) as [t Done].
  pose proof (literal_compile n) as Build.
  exists (literal_ir n),(literal_output (choose_store n)),(literal_file (choose_store n)),t.
  split; [exact Build|]. split; [exact pair_layout|]. split; [exact pair_poll|].
  split; [exact Done|].
  exact (proj1 (literal_round_trip _ _ _ _ pair_area 1 pair_rt pair_link cursor_world 16384 t
    Build eq_refl pair_layout pair_poll Done)).
Qed.

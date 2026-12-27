(** Nanofil collects functions and data into one assembly
    file. The compiler checks each procedure separately.
    We show that its guarantees still hold when execution
    starts at that procedure in the combined output.

    The proof uses the global label check and one local
    control table. The table for the x87 stack supplies
    the edges even in functions with no floating-point
    instructions. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Abi Compile Amd64Poll Amd64Compiled
  Amd64AuditABIRun Amd64AuditX87 Amd64AuditPiece Amd64AuditInterface Amd64AuditCompiler.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The lines for one function

    The function index selects one piece of the compiler
    output. Concatenating the pieces before that position
    gives the exact prefix used to translate its program
    counters. *)

Definition lines_before outputs index := output_lines (firstn index outputs).
Definition lines_after outputs index := output_lines (skipn (S index) outputs).

Lemma output_slice outputs index code :
  nth_error outputs index = Some [code] ->
  output_lines outputs = lines_before outputs index ++ code ++ lines_after outputs index.
Proof.
  intro At. apply nth_error_split in At as (pre & more & -> & <-).
  unfold lines_before, lines_after.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
  rewrite skipn_app, skipn_all2 by lia.
  replace (S (List.length pre) - List.length pre) with 1 by lia. cbn [skipn app].
  unfold output_lines. rewrite !concat_app. reflexivity.
Qed.

(** ## The public entry points

    The loop runner executes the same steps in isolation
    and in the full module. The entry symbol selects the
    function for both the calling convention and the x87
    contract. *)

Definition module_entries md outputs :=
  forall item f, nth_error md item = Some (IFunc f) ->
  exists spec code,
    function_interface (module_symbols md) f = Some spec /\
    nth_error outputs item = Some [code] /\
    piece_confined (lines_before outputs item) code (lines_after outputs item) (symbol spec) /\
    piece_runs (lines_before outputs item) code (lines_after outputs item) (symbol spec) /\
    procedure_abi (bounds spec) (output_lines outputs) (symbol spec) /\
    procedure_x87 1 [poll_helper] (output_lines outputs) (symbol spec).

Theorem checked_module_entries rounds md outputs :
  audit_output rounds md outputs = true -> module_entries md outputs.
Proof.
  unfold audit_output. rewrite !andb_true_iff. intros [[Unique _] Functions] item f At.
  destruct (checked_piece _ _ _ _ _ _ Functions At)
    as (spec & code & InterfaceOf & Piece & Checked).
  exists spec,code. split; [exact InterfaceOf|]. split; [exact Piece|].
  rewrite (output_slice _ _ _ Piece) in Unique |- *.
  unfold check_procedure in Checked. rewrite !andb_true_iff in Checked.
  destruct Checked as ((_ & ABI) & Floating).
  pose proof (audit_x87_sound _ _ _ _ _ Floating) as Stack.
  unfold audit_x87 in Floating. apply andb_true_iff in Floating as [_ Valid].
  pose proof (checked_piece_confined _ _ _ _ _ _ _ _ Unique Valid) as Local.
  split; [exact Local|]. split; [exact (checked_piece_runs _ _ _ _ _ _ _ _ Unique Valid)|].
  split.
  - exact (piece_abi _ _ _ _ _ Local (audit_abi_sound _ _ _ _ _ ABI)).
  - exact (piece_x87 _ _ _ _ _ _ Local Stack).
Qed.

Lemma audited_module_entries rounds mode source result md outputs :
  audited_result rounds mode source result = Some (md,outputs) ->
  module_entries md outputs.
Proof.
  unfold audited_result. destruct result as [| |ps]; try discriminate.
  destruct (force_pieces ps) as [parts|]; [|discriminate].
  destruct (final_module mode source) as [ir|]; [|discriminate].
  destruct (audit_output rounds ir parts) eqn:Checked; [|discriminate].
  intro Compile. injection Compile as <- <-. exact (checked_module_entries _ _ _ Checked).
Qed.

Theorem compile_module_entries rounds mode source md outputs :
  compile_audited rounds mode source = Some (md,outputs) ->
  module_entries md outputs.
Proof. exact (audited_module_entries _ _ _ _ _ _). Qed.

Theorem cc_module_entries rounds mode source md outputs :
  cc_audited rounds mode source = Some (md,outputs) ->
  module_entries md outputs.
Proof. exact (audited_module_entries _ _ _ _ _ _). Qed.

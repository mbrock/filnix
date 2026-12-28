(** We connect the certificate to the full output of register
    allocation. The module driver emits the function, an
    empty list of weak thunks and the end of the assembly
    file. The function in this output is exactly the one
    whose instructions the checker accepted. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout EmitModule Regs Amd64Compiled
  Amd64AuditInterface Amd64AuditSafety Amd64EmitSafety Amd64EmitValidate
  Amd64ByteFamily Amd64Patch Amd64PatchCode Amd64PatchCertificate
  Amd64WordMoves Amd64MovesCode Amd64MovesCertificate.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition single_output (code : list line) := [[code]; []; [end_lines]].

Lemma single_emission f code :
  let md := [IFunc f] in
  let sy := module_symbols md in
  item_code_allocated sy (IFunc f) = Some code ->
  module_thunk_calls sy md = [] ->
  force_pieces (module_code_allocated md) = Some (single_output code).
Proof.
  intros md sy Item Empty.
  cbn [force_pieces module_code_allocated md all_some map app].
  unfold item_piece_allocated, thunks_piece_allocated, lower_thunks.
  fold md sy. rewrite Item, Empty. reflexivity.
Qed.

Lemma no_thunks_moves sy n s d ms :
  module_thunk_calls sy (move_module n s d ms) = [].
Proof.
  unfold module_thunk_calls, move_module, move_function, move_insts, moves.
  cbn [flat_map fn_blocks b_insts map app word_move direction].
  induction ms as [|[[] off] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Lemma no_thunks_patch sy n x fs :
  module_thunk_calls sy (patch_module n x fs) = [].
Proof.
  unfold module_thunk_calls, patch_module, patch_function, patch_insts.
  cbn [flat_map fn_blocks b_insts map app].
  induction fs as [|f fs IH]; [reflexivity|exact IH].
Qed.


Definition certified_output produce md f it code :=
  let sy := module_symbols md in
  force_pieces (module_code_allocated md) = Some (single_output code) /\
  function_interface sy f = Some it /\
  safe_entry sy f it code /\
  exists table,
    emit_explained produce md f = Some (Explained code table) /\
    check_explanation sy f (Explained code table) = true.

Lemma certified_single family produce f it code :
  let md := [IFunc f] in
  let sy := module_symbols md in
  certifies family produce -> valid md = Some true -> family md ->
  item_code_allocated sy (IFunc f) = Some code ->
  function_interface sy f = Some it ->
  module_thunk_calls sy md = [] ->
  certified_output produce md f it code.
Proof.
  intros md sy All Valid Member Item Contract Empty.
  destruct (explained_total _ _ All md Valid Member f (or_introl eq_refl))
    as ([lines table] & Emit & Found & Accepted).
  unfold certified_output. fold sy. fold sy in Found, Accepted.
  rewrite Item in Found. cbn [listing] in Found. injection Found as <-.
  split; [exact (single_emission _ _ Item Empty)|].
  split; [exact Contract|]. split.
  - destruct (explanation_sound _ _ _ Accepted) as (spec & Spec & Safe).
    rewrite Contract in Spec. now injection Spec as <-.
  - now exists table.
Qed.

Theorem moves_output n s d ms :
  valid (move_module n s d ms) = Some true -> n <= 2147483647 ->
  certified_output certify_moves (move_module n s d ms) (move_function n s d ms)
    patch_interface (move_listing n (moves s d ms)).
Proof.
  intros Valid Size.
  refine (certified_single _ _ _ _ _ moves_certified Valid _
    (moves_compiled _ _ _ _ _ Valid Size) (move_contract _ _ _ _ _ Valid Size)
    (no_thunks_moves _ _ _ _ _)).
  now exists n,s,d,ms.
Qed.

Theorem patches_output n x fs :
  valid (patch_module n x fs) = Some true -> n <= 2147483647 ->
  certified_output certify_patch (patch_module n x fs) (patch_function n x fs)
    patch_interface (patch_listing n (choose_store x) fs).
Proof.
  intros Valid Size.
  refine (certified_single _ _ _ _ _ patches_certified Valid _
    (patch_compiled _ _ _ _ Valid Size) (patch_contract _ _ _ _ Valid Size)
    (no_thunks_patch _ _ _ _)).
  now exists n,x,fs.
Qed.

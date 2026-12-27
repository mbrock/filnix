(** We ask which [[check]] the machine performs for a
    particular [[raw-access|raw access]] in the final IR.
    A report row starts at the address setup, but the
    guard finder works backwards from the first line
    after the guard. We compute this second position by
    subtracting the length of the payload sequence from
    the length of the entire row.

    We then read the test from the emitted assembly.
    The lookup returns no heap guard for a local object
    or for an access that uses an earlier proof. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Compile
  Amd64Checks Amd64Access Amd64Guarded Amd64Compiled Amd64SelectedAccess
  Amd64LoopGuard Amd64NativeReuseSetup Amd64NativeReuse
  Amd64StaticUsesIndex Amd64StaticUsesSelect Amd64StaticUsesLines
  Amd64StaticUsesMap Amd64StaticUsesLookup Amd64StaticUsesMappedHeap
  Amd64AuditGuard Amd64AuditFindGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The start of the payload sequence

    We recover the same register or stack context as the
    emitter. It determines both the length of the payload
    sequence and the function name in the failure label. *)

Definition selected_emitter sy f pl :=
  if setjmp_func f then Some (ReuseStack (plan_ctx pl))
  else option_map ReuseAllocated (allocated_context sy f pl).

Definition recognize_body code pc (lines : list line) em b j ac :=
  let body := reuse_body em b (Z.of_nat j) ac in
  let first := pc + (List.length lines - List.length body) in
  option_map (fun g => (first,g)) (find_guard code first (reuse_context em)).

Definition recognize_plan sy f pl code ordinal b k pc lines :=
  let j := plan_index (b_insts b) k in
  match nth_error (pl_blocks pl) ordinal with
  | Some pb =>
      match nth_error (pb_insts pb) j with
      | Some (PInst (FFused c ac)) =>
          match c with
          | Check _ _ _ _ | HalfCheck _ _ _ _ _ =>
              match selected_emitter sy f pl with
              | Some em => recognize_body code pc lines em (b_label b) j ac
              | None => None
              end
          | _ => None
          end
      | _ => None
      end
  | None => None
  end.

Definition guard_for_operand_in md outputs item ordinal k :=
  let sy := module_symbols md in
  match nth_error md item, nth_error outputs item, lookup_operand md item ordinal k with
  | Some (IFunc f),Some [code],Some (pc,lines) =>
      match nth_error (fn_blocks f) ordinal, lower_function sy f with
      | Some b,Some pl => recognize_plan sy f pl code ordinal b k pc lines
      | _,_ => None
      end
  | _,_,_ => None
  end.

Definition guard_for_operand md item ordinal k :=
  match force_pieces (module_code_allocated md) with
  | Some outputs => guard_for_operand_in md outputs item ordinal k
  | None => None
  end.

(** ## Agreement with instruction selection

    We retain the exact emitter while splitting the
    selected lines. This gives the guard finder the context
    used for this allocation, including in the case where
    selection combined a [[flight]] with the check. *)

Lemma emitter_layout sy f pl pb j lines v side n r al ac :
  access_place ac = AtValue v ->
  selected_lines sy f pl pb j (FFused (aligned_check side n r al) ac) lines ->
  exists em setup,
    selected_emitter sy f pl = Some em /\
    lines = setup ++ guard_lines (reuse_context em) side n r al ++
      reuse_body em (pb_label pb) (Z.of_nat j) ac.
Proof.
  intro Place. unfold selected_lines, selected_emitter.
  destruct (setjmp_func f).
  - intros ->. exists (ReuseStack (plan_ctx pl)),(flight_load (plan_ctx pl) v).
    split; [reflexivity|]. destruct side; cbn [aligned_check inst_lines]; now rewrite Place.
  - intros (rc & ei & Context & _ & Id & Pick & ->).
    exists (ReuseAllocated rc),(before_guard rc ei v). split; [now rewrite Context|].
    rewrite (allocated_guard_layout rc (pb_label pb) _ _ _ _ _ _ _ _ _ Place Pick), Id.
    reflexivity.
Qed.

Lemma recognize_selected sy f pl code ordinal b k pc lines pb side n r al em setup ac :
  let j := plan_index (b_insts b) k in
  let guard := guard_lines (reuse_context em) side n r al in
  let first := pc + List.length setup + List.length guard in
  nth_error (pl_blocks pl) ordinal = Some pb ->
  nth_error (pb_insts pb) j = Some (PInst (FFused (aligned_check side n r al) ac)) ->
  selected_emitter sy f pl = Some em ->
  lines = setup ++ guard ++ reuse_body em (b_label b) (Z.of_nat j) ac ->
  recognize_plan sy f pl code ordinal b k pc lines =
    option_map (fun g => (first,g)) (find_guard code first (reuse_context em)).
Proof.
  intros j guard first Block Inst Context ->.
  unfold recognize_plan. fold j. rewrite Block, Inst.
  replace first with
    (pc + (List.length (setup ++ guard ++ reuse_body em (b_label b) (Z.of_nat j) ac) -
           List.length (reuse_body em (b_label b) (Z.of_nat j) ac)))
    by (unfold first; rewrite !length_app; lia).
  destruct side; cbn [aligned_check]; now rewrite Context.
Qed.

(** The report and the lookup address the same lines.
    Only the code at the corresponding module item is
    passed to the guard finder. *)
Lemma recognize_lookup md outputs item ordinal k f b raw rest q x off need pl code pc lines :
  let sy := module_symbols md in
  raw_at md item ordinal k f b raw rest q x off need ->
  nth_error outputs item = Some [code] ->
  lower_function sy f = Some pl ->
  located_lines sy f pl ordinal k = Some (pc,lines) ->
  guard_for_operand_in md outputs item ordinal k =
    recognize_plan sy f pl code ordinal b k pc lines.
Proof.
  intros sy (Fn & Block & Here & Raw) Piece Lower Position.
  unfold guard_for_operand_in, lookup_operand. fold sy.
  now rewrite Fn, Block, Here, Raw, Lower, Piece, Position.
Qed.

(** ## The recognized test

    A full guard includes the instructions of its upper
    half. If the finder sees both possibilities, it reports
    the full guard. Each other kind of test matches exactly. *)

Definition guard_match code first cx side n r al found :=
  guard_before code first cx (GuardTest side n r al) = true /\
  find_guard code first cx = Some found /\
  (found = GuardTest side n r al \/ (side = Some Upper /\ found = GuardTest None n r al)).

Lemma placed_guard_found code start cx side n r al :
  let guard := guard_lines cx side n r al in
  let first := start + List.length guard in
  supported_check n al -> placed_at code start guard ->
  exists found, guard_match code first cx side n r al found.
Proof.
  intros guard first Supported Placed.
  assert (Checked : guard_before code first cx (GuardTest side n r al) = true).
  { apply guard_before_spec. split; [exact Supported|].
    exists start. exact (conj eq_refl Placed). }
  destruct (find_guard_side _ _ _ _ Checked) as [Same|[Upper More]].
  - exists (GuardTest side n r al). exact (conj Checked (conj Same (or_introl eq_refl))).
  - exists (GuardTest None n r al).
    exact (conj Checked (conj More (or_intror (conj Upper eq_refl)))).
Qed.

Lemma full_guard_nonzero code start cx n r al :
  placed_at code start (guard_lines cx None n r al) ->
  nonzero_before code (start+2) = true.
Proof.
  intro Placed. apply nonzero_before_spec.
  exists start,(check_fail_label cx (mkKind n (rights_write r) al)).
  split; [reflexivity|]. intros [|[|[|k]]] l Here; try discriminate;
    apply Placed; exact Here.
Qed.

(** We explain the scalar accesses that the cursor checker
    can identify in a procedure. Each row gives the source
    position and the actual line number in the output file.
    We compute one control table for the procedure and use
    it for all the rows in that procedure. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine
  Amd64NativeReuseSetup Amd64AuditClaims Amd64AuditControl Amd64AuditInterface
  Amd64AuditModule Amd64Location Amd64LocationChoice Amd64ReusePosition
  Amd64CursorTransfer Amd64CursorRules Amd64CursorAudit Amd64CursorEvidence
  Amd64CursorVisit Amd64CursorFileVisit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Describing an operand

    The operand register names the address on the current
    visit. The input register and displacement describe
    that address in terms of the caller's entry words.
    The lower register names the entry [[capability]]. *)

Record site_witness := SiteWitness {
  witness_item : nat;
  witness_block : nat;
  witness_instruction : nat;
  witness_pc : nat;
  witness_entry : string;
  witness_operand : gpr;
  witness_input : gpr;
  witness_displacement : Z;
  witness_lower : gpr;
  witness_width : Z;
  witness_need : rights;
  witness_alignment : Z
}.

Definition witness_of item ordinal k entry e :=
  let c := hint_words (evidence_hint e) in
  let sz := access_size_align (evidence_type e) in
  SiteWitness item ordinal k (evidence_pc e) entry (evidence_register e)
    (hint_input c) (hint_delta c + evidence_offset e) (hint_root c)
    (fst sz) (evidence_need e) (snd sz).

Definition witness_row item before entry sy md f pl rc table ordinal b k raw :=
  match Validate.raw_access raw with
  | None => []
  | Some _ =>
      match pending_check (b_insts b) k with
      | Some _ => []
      | None =>
          match resolve_cursor sy md f pl rc table ordinal k with
          | Some e => [witness_of item ordinal k entry (in_file before e)]
          | None => []
          end
      end
  end.

(** ## Sharing the procedure table

    The report visits only items that needed the second
    checker. Within each one we include every standalone
    scalar site where the location and range tests pass.
    Several such sites can use the same earlier check. *)

Definition procedure_witnesses rounds md outputs item :=
  let sy := module_symbols md in
  match nth_error md item, nth_error outputs item with
  | Some (IFunc f),Some [code] =>
      match lower_function sy f with
      | Some pl =>
          match pl_return pl, cursor_emitter sy f pl with
          | Plan.Registers,Some (ReuseAllocated rc) =>
              let spec := from_plan pl (rc_cx rc) in
              let a := bounds spec in
              let entry := symbol spec in
              let cx := context spec in
              let rules := cursor_rules sy md f pl rc in
              let change := cursor_transfer f pl rc rules a code cx in
              let table := infer_table rounds code entry starts weaker change common in
              if check_control code entry starts weaker change table
              then
                let before := lines_before outputs item in
                let row := witness_row item before entry sy md f pl rc table in
                flat_map (fun '(ordinal,b) =>
                  flat_map (fun '(k,raw) => row ordinal b k raw) (numbered (b_insts b)))
                  (numbered (fn_blocks f))
              else []
          | _,_ => []
          end
      | None => []
      end
  | _,_ => []
  end.

Definition report_witnesses rounds md outputs sites :=
  flat_map (procedure_witnesses rounds md outputs) sites.

(** ## Relating each row to a single lookup

    A row identifies the item, block and instruction
    needed to repeat its lookup. Sharing the table does
    not change any field that the reader sees. *)

Lemma row_from_cursor item before entry sy md f pl rc table ordinal b k raw w :
  In w (witness_row item before entry sy md f pl rc table ordinal b k raw) ->
  exists e, resolve_cursor sy md f pl rc table ordinal k = Some e /\
    w = witness_of item ordinal k entry (in_file before e).
Proof.
  unfold witness_row.
  destruct (Validate.raw_access raw); [|contradiction].
  destruct (pending_check _ _); [contradiction|].
  destruct (resolve_cursor _ _ _ _ _ _ _ _) as [e|]; [|contradiction].
  intros [<-|[]]. exists e. now split.
Qed.

Lemma procedure_witness_at rounds md outputs item w :
  In w (procedure_witnesses rounds md outputs item) ->
  witness_item w = item /\
  exists a e,
    file_visit rounds md outputs item (witness_block w) (witness_instruction w) =
      Some (a,witness_entry w,e) /\
    w = witness_of item (witness_block w) (witness_instruction w) (witness_entry w) e.
Proof.
  unfold procedure_witnesses. cbv zeta.
  set (sy := module_symbols md).
  destruct (nth_error md item) as [it|] eqn:Here; [|contradiction].
  destruct it as [f| | |]; try solve [destruct (nth_error outputs item); contradiction].
  destruct (nth_error outputs item) as [[|code [|extra rest]]|] eqn:Piece; try contradiction.
  destruct (lower_function sy f) as [pl|] eqn:Lower; [|contradiction].
  destruct (pl_return pl) eqn:Return; [|contradiction].
  destruct (cursor_emitter sy f pl) as [[rc|cx]|] eqn:Context; try contradiction.
  destruct (check_control _ _ _ _ _ _) eqn:Checked; [|contradiction].
  intro Member.
  apply in_flat_map in Member as ([ordinal b] & _ & Found).
  apply in_flat_map in Found as ([k raw] & _ & Row).
  destruct (row_from_cursor _ _ _ _ _ _ _ _ _ _ _ _ _ _ Row) as (e & At & ->).
  split; [reflexivity|].
  exists (bounds (from_plan pl (rc_cx rc))), (in_file (lines_before outputs item) e).
  split; [|reflexivity].
  unfold file_visit. rewrite Here, Piece. unfold visit_at. cbv zeta.
  fold sy. rewrite Lower, Return, Context. unfold cursor_check, cursor_rows.
  cbn [witness_of witness_entry witness_block witness_instruction]. now rewrite Checked, At.
Qed.

Theorem report_witness_at rounds md outputs sites w :
  In w (report_witnesses rounds md outputs sites) ->
  In (witness_item w) sites /\
  exists a e,
    file_visit rounds md outputs (witness_item w) (witness_block w) (witness_instruction w) =
      Some (a,witness_entry w,e) /\
    w = witness_of (witness_item w) (witness_block w) (witness_instruction w) (witness_entry w) e.
Proof.
  unfold report_witnesses. rewrite in_flat_map. intros (item & Member & Row).
  destruct (procedure_witness_at _ _ _ _ _ Row) as [Index Lookup].
  now rewrite Index.
Qed.

(** We look inside each range of lines that the
    compiler attributes to a reused IR access. A line
    earns a place in the report only if its actual
    memory operand has the expected width and direction
    and the table places it in the new object. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate Runtime.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine Amd64Step
  Amd64LoopGuard Amd64StaticUsesMapped Amd64StaticUsesLookup Amd64StaticUsesReport
  Amd64AuditState Amd64AuditClaims Amd64AuditDecode Amd64AuditEffect
  Amd64AuditAllocStep Amd64AllocCursorSite.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Inspecting a line

    We take the address register from the decoder and
    its origin from the row at this instruction. We
    then check the candidate against the IR access type
    and the ranges that hold at this visit. *)

Definition at_payload item ordinal k entry before code table x need pc :=
  match nth_error code pc,nth_error table pc with
  | Some l,Some (Some row) =>
      match audit_decode l with
      | Some op =>
          match touches op with
          | Operand addr _ _ =>
              let reg := address_base addr in
              match known_reg (words (allocation_facts row)) reg with
              | Some (Origin RAX d) =>
                  let '(width,al) := access_size_align x in
                  let s := AllocationSite item ordinal k entry (before+pc) reg d width need al in
                  if site_opcode s op && site_row s row then [s] else []
              | _ => []
              end
          | _ => []
          end
      | None => []
      end
  | _,_ => []
  end.

Lemma at_payload_test item ordinal k entry before code table x need pc s :
  In s (at_payload item ordinal k entry before code table x need pc) ->
  site_item s = item /\ site_block s = ordinal /\ site_instruction s = k /\
  site_entry s = entry /\ site_pc s = before + pc /\
  site_need s = need /\ (site_width s,site_alignment s) = access_size_align x /\
  site_test code table pc s = true.
Proof.
  unfold at_payload, site_test.
  destruct (nth_error code pc) as [l|]; [|contradiction].
  destruct (nth_error table pc) as [[row|]|]; try contradiction.
  destruct (audit_decode l) as [op|]; [|contradiction].
  destruct (touches op) as [|addr n right| | |]; try contradiction.
  cbv zeta.
  destruct (known_reg _ _) as [[reg d]|]; [|contradiction].
  destruct reg; try contradiction.
  destruct (access_size_align x) as [width al].
  destruct (_ && _) eqn:Checked; [|contradiction].
  intros [<-|[]]. now repeat split.
Qed.

(** ## The lines for a source instruction

    We reuse the compiler's source map for the selected
    item. Its index counts physical lines, including any
    code that reloads the address from a spill. *)

Definition access_at f ordinal k :=
  match nth_error (fn_blocks f) ordinal with
  | Some b =>
      match skipn k (b_insts b) with
      | raw :: _ => Validate.raw_access raw
      | _ => None
      end
  | None => None
  end.

Definition result_line item entry before f code table
    (row : nat * nat * nat * string * nat * list string) :=
  let '(i,ordinal,k,tag,first,lines) := row in
  if Nat.eqb item i && String.eqb tag "reused" then
    match access_at f ordinal k with
    | Some (_,x,_,need) =>
        flat_map (at_payload item ordinal k entry before code table x need)
          (seq first (List.length lines))
    | None => []
    end
  else [].

Definition result_sites md item entry before f code table :=
  flat_map (result_line item entry before f code table) (proof_map_at md item).

Lemma row_in_file md item row :
  In row (proof_map_at md item) -> In row (proof_map md).
Proof.
  intro Found. change (In row (flat_map (proof_map_at md) (seq 0 (List.length md)))).
  apply in_flat_map. exists item. split; [|exact Found].
  apply in_seq. split; [lia|]. apply nth_error_Some.
  intro Missing. unfold proof_map_at in Found. rewrite Missing in Found. contradiction.
Qed.

(** ## Relating the two reports

    Each site belongs to a row of the existing source
    map. The width and alignment are those of the raw
    instruction in the final IR. Its machine instruction
    lies inside the same row of assembly. *)

Definition reported_reuse md outputs f s pc :=
  let item := site_item s in
  let ordinal := site_block s in
  let k := site_instruction s in
  exists b raw rest q x off first body,
    raw_at md item ordinal k f b raw rest q x off (site_need s) /\
    (site_width s,site_alignment s) = access_size_align x /\
    located_operand md outputs item ordinal k f b raw rest q x off (site_need s) first body /\
    In (item,ordinal,k,"reused",first,map rendered_line body) (proof_map md) /\
    first <= pc < first + List.length body.

Lemma result_sites_test md outputs item entry before f code table s :
  mapped_positions md outputs -> nth_error md item = Some (IFunc f) ->
  In s (result_sites md item entry before f code table) ->
  site_item s = item /\ site_entry s = entry /\
  exists pc, site_pc s = before + pc /\
    reported_reuse md outputs f s pc /\ site_test code table pc s = true.
Proof.
  intros Positions Fn. unfold result_sites. rewrite in_flat_map.
  intros ([[[[[i ordinal] k] tag] first] lines] & Row & Member).
  unfold result_line in Member. cbv zeta in Member.
  destruct (_ && _) eqn:Match in Member; [|contradiction].
  rewrite andb_true_iff, Nat.eqb_eq, String.eqb_eq in Match. destruct Match as [<- ->].
  apply row_in_file in Row.
  destruct (proof_map_sound _ _ _ _ _ _ _ _ Positions Row)
    as (g & b & raw & rest & q & x & off & need & body & Raw & Located & _ & _ & ->).
  destruct Raw as (Item & Block & Here & Access).
  rewrite Fn in Item. injection Item as <-.
  unfold access_at in Member. rewrite Block, Here, Access in Member.
  apply in_flat_map in Member as (pc & Index & Found).
  apply in_seq in Index. rewrite length_map in Index.
  destruct (at_payload_test _ _ _ _ _ _ _ _ _ _ _ Found)
    as (Item & Ordinal & Slot & Name & PC & Need & Width & Test).
  split; [exact Item|]. split; [exact Name|]. exists pc.
  split; [exact PC|]. split; [|exact Test].
  unfold reported_reuse. cbv zeta. rewrite Item, Ordinal, Slot, Need.
  exists b,raw,rest,q,x,off,first,body. split.
  - exact (conj Fn (conj Block (conj Here Access))).
  - exact (conj Width (conj Located (conj Row Index))).
Qed.

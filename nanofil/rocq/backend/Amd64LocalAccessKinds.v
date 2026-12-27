(** The [[validator]] accepts scalar transfers, pointer
    transfers and extended precision transfers at a named
    local. We distinguish them at the actual operand in the
    emitted code. The machine model can execute the ordinary
    moves. For the x87 instructions we identify the operand
    and its ten-byte span. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitOps EmitInst Regs Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64ReusedCheck
  Amd64RawLoad Amd64RawStore Amd64LoopGuard Amd64LoopOperand Amd64LoopAccess
  Amd64NativeReuseSetup Amd64NativeReuse Amd64ScalarMove Amd64LocalAccess
  Amd64LocalAccessLayout Amd64LocalAccessGuard Amd64LocalAccessOperand
  Amd64LocalAccessPointer.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The cases allowed by validation

    A scalar store cannot use pointer width. The pointer
    instructions specify a sequence of memory effects, and
    fusion requires the sequence for a local object. *)

Inductive local_kind : access -> Validate.access_type -> rights -> Prop :=
| LocalScalar ac x need z :
    scalar_payload ac = Some z -> integer_kind ac = Some (x,need) ->
    local_kind ac x need
| LocalReadPointer d p :
    local_kind (ALoadPointer d 0 local_load_effects p) Validate.XPtr Read
| LocalWritePointer v p :
    local_kind (AStorePointer 0 v p Validate.local_store_effects) Validate.XPtr Write
| LocalReadExtended d p :
    local_kind (ALoad d Extended LdX 0 p) (Validate.XLoad LdX) Read
| LocalWriteExtended v p :
    local_kind (AStore Wx 0 v p) (Validate.XWidth Wx) Write.

Local Lemma local_protocol es need :
  let expected := match need with Read => local_load_effects | Write => Validate.local_store_effects end in
  effects_eqb es expected = true -> es = expected.
Proof.
  destruct need; destruct es as [|a [|b [|c rest]]]; try discriminate;
    destruct a; try discriminate; destruct b; try discriminate; reflexivity.
Qed.

Local Lemma valid_local_load md defs d k t q p :
  Validate.valid_inst md defs (Let d k (RawLoad t 0) [Tmp q]) = true ->
  local_kind (ALoad d k t 0 p) (Validate.XLoad t) Read.
Proof.
  intro Valid.
  assert (Typed : Validate.op_result_ok (RawLoad t 0) k = true).
  { destruct k; cbn [Validate.valid_inst] in Valid; repeat rewrite andb_true_iff in Valid; tauto. }
  destruct t as [| | | |[]], k; try discriminate Typed;
    first [eapply LocalScalar; reflexivity|constructor].
Qed.

Local Lemma valid_local_store md defs w v q p :
  Validate.valid_inst md defs (RawStore w 0 v (Tmp q)) = true ->
  local_kind (AStore w 0 v p) (Validate.XWidth w) Write.
Proof.
  destruct w; try discriminate; intro Valid;
    first [eapply LocalScalar; reflexivity|constructor].
Qed.

Lemma selected_local_kind md defs raw q id off ac x need :
  Fuse.proven_access Fuse.Local raw q (AtLocal id off) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  Validate.valid_inst md defs raw = true ->
  local_kind ac x need.
Proof.
  unfold Fuse.proven_access.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t eqn:?; try discriminate
  end; intros Found Raw Valid; injection Found as <-; injection Raw as _ <- -> <-.
  all: first [exact (valid_local_load _ _ _ _ _ _ _ Valid)
             |exact (valid_local_store _ _ _ _ _ _ Valid)
             |match goal with
              | H : name_eqb _ _ && effects_eqb _ _ = true |- _ =>
                apply andb_true_iff in H as [_ Effects];
                first [apply (local_protocol _ Read) in Effects|apply (local_protocol _ Write) in Effects];
                subst; constructor
              end].
Qed.

(** ## The instructions in the final function

    The position of an operand depends on the moves that
    precede it. We locate each instruction before considering
    a particular execution. The dynamic conclusions use the
    evidence recovered from the local check on that visit. *)

Definition local_extended_setup em ac :=
  match ac with
  | AStore Wx _ v _ => x87_push (reuse_context em) v
  | _ => []
  end.

Definition local_extended_line need :=
  ins (match need with Read => "fld" | Write => "fstp" end) "t" [mem 0 "rax"].

Definition local_pointer_source ac src :=
  match ac with
  | ALoadPointer _ _ _ _ => src = None
  | AStorePointer _ v _ _ => src = Some v
  | _ => False
  end.

Inductive local_operands code pc first em ac obj off n al x need : Prop :=
| ScalarOperand z l :
    scalar_payload ac = Some z ->
    integer_kind ac = Some (x,need) ->
    nth_error code (first + reuse_moves em ac) = Some l ->
    decoded_payload l = Some (z,mkAddress (payload_register ac) 0) ->
    (forall rt hs entry s,
      local_entry code entry pc obj off n al = true ->
      local_scalar_attempts rt hs entry code s first em ac obj off n al x need) ->
    local_operands code pc first em ac obj off n al x need
| PointerOperands src :
    local_pointer_source ac src -> x = Validate.XPtr -> need = local_mode src ->
    placed_at code first (local_pointer_code em src) ->
    (forall rt hs entry s,
      local_entry code entry pc obj off n al = true ->
      local_pointer_attempts rt hs entry code s first em src obj off n al) ->
    local_operands code pc first em ac obj off n al x need
| ExtendedOperand :
    (x = Validate.XLoad LdX /\ need = Read \/ x = Validate.XWidth Wx /\ need = Write) ->
    Validate.access_size_align x = (10,8)%Z ->
    placed_at code first (local_extended_setup em ac ++ [local_extended_line need]) ->
    local_operands code pc first em ac obj off n al x need.

Theorem emitted_local_operands md defs code pc first em b i ac obj off n r al x need raw q id :
  local_bounds obj (cx_size (reuse_context em)) -> local_parameters off n al ->
  covers_operand x need n r al ->
  Fuse.proven_access Fuse.Local raw q (AtLocal id off) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  Validate.valid_inst md defs raw = true ->
  placed_at code first (local_body em b i ac) ->
  (forall rt hs entry s, local_entry code entry pc obj off n al = true ->
    local_entries rt hs entry code s first obj off n al) ->
  local_operands code pc first em ac obj off n al x need.
Proof.
  intros Bounds Params Covers Selected Raw Valid Body Entry.
  destruct (selected_local_kind _ _ _ _ _ _ _ _ _ Selected Raw Valid) as
    [ac x need z Width Kind|d p|v p|d p|v p].
  - destruct (scalar_layout em b i _ _ Width)
      as (moves & op & suffix & args & rest & Layout & Length & _ & _ & Decoded).
    refine (ScalarOperand _ _ _ _ _ _ _ _ _ _ _ _ _ Width Kind _ Decoded _).
    + apply Body. assert (Same : local_body em b i ac = reuse_body em b i ac).
      { destruct ac; try discriminate Width; destruct em; reflexivity. }
      rewrite Same, Layout, <- Length. rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
    + intros rt hs entry s Single.
      eapply local_scalar_operands;
        [exact Bounds|exact Params|exact Covers|exact Selected|exact Raw|exact Body|].
      now apply Entry.
  - destruct (local_load_code em b i d 0 p) as [rest Lines]. rewrite Lines in Body.
    pose proof (proj1 (placed_split _ _ _ _ Body)) as Here.
    eapply (PointerOperands _ _ _ _ _ _ _ _ _ _ _ None);
      [reflexivity|reflexivity|reflexivity|exact Here|].
    intros rt hs entry s Single.
    eapply local_pointer_operands; [exact Bounds|exact Params|exact Covers|exact Here|].
    now apply Entry.
  - rewrite local_store_code in Body.
    eapply (PointerOperands _ _ _ _ _ _ _ _ _ _ _ (Some v));
      [reflexivity|reflexivity|reflexivity|exact Body|].
    intros rt hs entry s Single.
    eapply local_pointer_operands; [exact Bounds|exact Params|exact Covers|exact Body|].
    now apply Entry.
  - apply ExtendedOperand; [now left|reflexivity|].
    intros [|[|j]] l At; try discriminate. injection At as <-.
    apply Body. destruct em; reflexivity.
  - apply ExtendedOperand; [now right|reflexivity|].
    destruct em; exact Body.
Qed.

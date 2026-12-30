(** A variadic adapter calls the public entry with one extra pointer.
    We check the resulting homes against the arguments of that call.
    The original function still determines the frame and the labels. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AuditWorld Amd64AuditInterface Amd64AuditCompiler Amd64Compiled Amd64File
  Amd64Survives Located LocatedAllocation Gimso SelectRep SelectStack SelectEntry SelectCall
  SelectReturn SelectInv SelectFragment SelectFile SelectInstall SelectHomes SelectDriver SelectBodyShim.
From Backend Require SelectInvoke SelectRuntime SelectLocalInit.
From Backend Require SelectRetained SelectMapEntry.
Import ListNotations.
Local Open Scope Z_scope.

(** The continuation can be a direct call or either kind of adapter.
    In each case the saved address must resolve inside this file. *)
Lemma nested_pc w md os rt (a : addresses rt (output_lines os)) c s f cs :
  returns_to w md os a c s f cs -> cs <> [] -> exists pc, line_at a (caller_pc s) = Some pc.
Proof.
  intros Cont Nonempty.
  destruct (nested_address w md os a c s f cs Cont Nonempty) as (inner & pc & _ & _ & Range & Address).
  exists pc. apply resolve. now split.
Qed.

Definition body_ok f pl rc :=
  match fn_blocks f, pl_return pl, body_image f pl rc,
        shim_regs (private_body f) Original (shim f pl rc) with
  | mkBlock _ [] _ _ :: _, Registers, Some im, Some rs =>
      variadic_func f && (SelectInvoke.no_local_objects f || SelectLocalInit.locals_ok f pl rc) && SelectRuntime.local_target f rc &&
      (0 <=? depth rc) && fits_signed S32 (depth rc) && (0 <=? stack_words (private_body f)) &&
      free_homes rc (allocated_placement f pl rc) && saved_image rc im && origin_image f rc im &&
      SelectMapEntry.check_entry_slots rc pl im (SelectRetained.body_sources f) &&
      parameters im (allocated_placement f pl rc) (SelectRetained.body_sources f) (incoming_registers pl) &&
      forallb (fun entry => unchanged_lower rs (snd entry)) (SelectRetained.body_sources f)
  | _,_,_,_ => false end.

Lemma body_spec f pl rc : body_ok f pl rc = true ->
  exists b bs im rs, fn_blocks f = b::bs /\ b_phis b = [] /\ ((SelectInvoke.no_local_objects f || SelectLocalInit.locals_ok f pl rc) = true /\ SelectRuntime.local_target f rc = true) /\
    pl_return pl = Registers /\ body_image f pl rc = Some im /\
    shim_regs (private_body f) Original (shim f pl rc) = Some rs /\ variadic_func f = true /\
    0 <= depth rc /\ fits_signed S32 (depth rc) = true /\ 0 <= stack_words (private_body f) /\
    free_homes rc (allocated_placement f pl rc) = true /\ saved_image rc im = true /\ origin_image f rc im = true /\
    SelectMapEntry.check_entry_slots rc pl im (SelectRetained.body_sources f) = true /\
    parameters im (allocated_placement f pl rc) (SelectRetained.body_sources f) (incoming_registers pl) = true /\
    forallb (fun entry => unchanged_lower rs (snd entry)) (SelectRetained.body_sources f) = true.
Proof.
  unfold body_ok. destruct (fn_blocks f) as [|[n [|ph ps] ins j] bs]; try discriminate.
  destruct (pl_return pl), (body_image f pl rc) as [im|],
    (shim_regs _ _ _) as [rs|]; try discriminate.
  rewrite !andb_true_iff,!Z.leb_le. intros [[[[[[[[[[[Var Layout] Target] Pos] Fits] Words] Free] Saved] Origin] Slots] Params] Test].
  do 4 eexists. repeat split; assumption.
Qed.

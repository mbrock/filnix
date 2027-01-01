(** Even when the helper refuses a call, the processor has read the
    selected slot and attempted the return-address push. The caller
    must justify both accesses and the actual reason for stopping. *)
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Located LocatedAllocation SelectTerms SelectRep SelectFile SelectImport ServiceRequest.
From Backend Require OpaqueSite OpaqueRoute SelectAdapterCall ServiceReply.
Local Open Scope Z_scope.

(** Every legal early loss preserves the checked operand. The ordinary
    IR gets stuck at this unnamed call, so it cannot supply a trap
    to justify a machine stop. *)
Lemma blocked ge lo l ir q state :
  LocatedAllocation.matches lo state l -> OpaqueSite.early lo l ir -> at_lower ge ir q ->
  forall last o, lreachable ge lo l last -> ~ lfinal ge lo last o.
Proof.
  intros (_ & _ & _ & _ & Agree) (st & Loss & ->) (Live & At & Value & Check).
  cbn [config_of frame_of with_store lc_frame c_frame fr_doomed fr_at fr_env lf_doomed lf_at lf_fn lf_store] in Live,At,Value.
  assert (Use : In (operand q) (next_uses (lf_at (lc_frame l)))).
  { rewrite At. now left. }
  assert (Stuck : forall s, loses (lost_before lo (lf_fn (lc_frame l)) (lf_at (lc_frame l))) (lf_store (lc_frame l)) s ->
    match Semantics.step ge (config_of lo (mkLConfig (with_store (lc_frame l) s) (lc_callers l) (lc_mem l) (lc_fuel l))) with
    | Stuck _ => True | _ => False end).
  { intros s Before. unfold Semantics.step.
    cbn [config_of frame_of with_store lc_frame c_frame fr_doomed fr_at fr_env lf_doomed lf_at lf_fn lf_store].
    rewrite Live,At. unfold source,code,inst_step.
    assert (Read : value_x ge (view (lo_place lo (lf_fn (lc_frame l))) s) F (Tmp (operand q)) =
        Some (WPtr (OpaqueService.pointer (base q)))).
    { cbn [value_x] in Value |- *. rewrite (Agree _ _ Before Use), <- (Agree _ _ Loss Use). exact Value. }
    cbn [fr_env frame_of with_store lf_fn lf_store]. rewrite Read.
    destruct (map_option _ _); [rewrite Check|]; exact I. }
  assert (Only : forall last, lreachable ge lo l last -> last = l).
  { intros last Path. remember l as first in Path. induction Path as [a b Step|a|a b d Left IH Right More].
    - subst a. destruct (lstep_underneath _ _ _ _ Step) as (s & next & Before & Move & _).
      specialize (Stuck s Before). destruct Move as [c d Eq|c p k d Eq Fresh]; rewrite Eq in Stuck; contradiction.
    - assumption.
    - apply More. now apply IH. }
  intros last o Path. rewrite (Only _ Path). intros (s & Before & Done).
  specialize (Stuck s Before). unfold final in Done. rewrite Done in Stuck. contradiction.
Qed.

Section Call.
Context {rt lines} (a : addresses rt lines) (q : request) (b : binding) (u : machine) (tag sig : Z).

(** The read is specific to this operand and this instruction. The
    machine also attempts the push when the helper has no successor. *)
Lemma attempts : ServiceReply.selected a q b u tag sig ->
  exists op, file_decode lines SelectAdapterCall.generic_line = Some op /\
    (forall p n r, file_attempted a op u p n r <->
      (p = base q + 8 /\ n = 8 /\ r = Read) \/ push_access u = Some (p,n,r)) /\
    forall h pc, file_step a h pc SelectAdapterCall.generic_line u = helper_result rt pc (symbol_name b) u.
Proof.
  intros (Range & Base & _ & _ & Miss & Slot).
  destruct (OpaqueRoute.transfer a u _ _ _ _ Range Base Slot) as (op & Decode & Access & Step).
  unfold OpaqueRoute.call_line in Decode,Step. unfold OpaqueRoute.slot_read,OpaqueRoute.offset in Access.
  apply Z.eqb_neq in Miss. rewrite Miss in Decode,Step,Access. exists op. split; [exact Decode|now split].
Qed.

Theorem terminal (result : FileCall.exit_contract) ge lo c l ir state pc h :
  LocatedAllocation.matches lo state l -> OpaqueSite.early lo l ir -> at_lower ge ir q ->
  ServiceReply.selected a q b u tag sig -> call_helper rt (symbol_name b) u = None ->
  (match file_step a h pc SelectAdapterCall.generic_line u with
   | Some (Halt why,v) => finished result ge lo c l why v
   | _ => False end <->
   exists reason, helper_stop rt (symbol_name b) u = Some reason /\
     runtime_exception (RuntimeStop (symbol_name b) reason) u).
Proof.
  intros Match Early Lower Chosen Refused. destruct (attempts Chosen) as (_ & _ & _ & Step).
  rewrite Step. unfold helper_result. rewrite Refused. unfold without_return,runtime_stop.
  destruct (helper_stop rt (symbol_name b) u) as [why|].
  - cbn [option_map finished]. split.
    + intros [Ok|(last & reason & Path & Done & _)].
      * exists why. now split.
      * exfalso. exact (blocked _ _ _ _ _ _ Match Early Lower _ _ Path Done).
    + intros (reason & Eq & Ok). injection Eq as Equal. subst reason. now left.
  - destruct (helper_resume rt (symbol_name b) u); split; [contradiction|intros (? & Bad & _); discriminate|contradiction|intros (? & Bad & _); discriminate].
Qed.
End Call.

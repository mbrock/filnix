(** A variadic adapter chooses its private [[frame]] after the helper
    copies the arguments. The driver uses the prologue proof from that
    call to reach the first block and the same frame to return. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Runtime Single Evidence Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64File
  Amd64Compiled Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectLayout SelectFragment
  SelectReturn SelectEntry SelectDriver SelectInstall SelectHomes SelectRetained Amd64Labels SelectInv SelectRuntime
  SelectRouting SelectVariadicStep SelectCopy PacketBodyCut OpenLocated SelectStack SelectSnapshotPacket Amd64LoopGuard SelectWindows.
From Backend Require PacketRoot ProviderRoot SelectFamilies SelectCall SelectMapActive SelectMapEntry
  SelectLocalStart Amd64EmitListing.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(** The prologue has no call that can leave the file. Its last line
    precedes the block label, and the first cut follows that label. *)
Lemma placement md os rt (a : addresses rt (output_lines os)) (mode : routing a) x b bs im :
  let f := fn x in let pl := lowered x in let rc := context x in
  let pc := start os x in let lines := rentry_lines rc (entry_plan f pl) in
  let last := (pc + List.length lines)%nat in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) -> action x = Entry ->
  listing os (index x) f pl rc -> fn_blocks f = b::bs -> pl_return pl = Registers ->
  has_private_entry (entry_plan f pl) = false -> body_image f pl rc = Some im ->
  lines <> [] /\ placed_at (output_lines os) pc lines /\ stays_on mode lines /\
  (forall j, (pc < j <= last)%nat -> cuts os md j = false) /\
  nth_error (output_lines os) last = Some (label (target_name rc b)) /\
  List.length (head os (index x) f pl rc) = last.
Proof.
  destruct x as [i f pl rc act]. cbn [fn index lowered context action].
  intros Built X -> Listed Blocks Ret Direct Image.
  set (x := Item i f pl rc Entry) in *.
  set (lines := rentry_lines rc (entry_plan f pl)) in *.
  set (pc := start os x) in *.
  set (last := (pc + List.length lines)%nat) in *.
  assert (Code : emitted x = lines) by (unfold x; cbn [emitted action context fn lowered]; now rewrite Direct).
  pose proof (SelectFamilies.entry_nonempty x (or_introl eq_refl)) as Nonempty. rewrite Code in Nonempty.
  assert (Head : head os i f pl rc = (output_lines (firstn i os) ++ symbol_lines (entry_plan f pl) (rc_cx rc)) ++ lines).
  { unfold head,allocated_head. rewrite Direct. cbn [app]. now rewrite app_assoc. }
  assert (Len : List.length (head os i f pl rc) = last) by (rewrite Head,length_app; reflexivity).
  unfold body_image in Image. destruct (shim_regs _ _ _) as [rs|]; [|discriminate].
  destruct (SelectFamilies.transfer_lines _ _ _ _ _ _ Image) as (Forms & _ & No).
  assert (Empty : resumes os md x = []).
  { unfold resumes. rewrite Code. unfold lines. rewrite (SelectFamilies.entry_lines _ _ _ Ret). apply No. }
  split; [intro Bad; rewrite Bad in Nonempty; inversion Nonempty|]. split.
  - destruct Listed as [tail File]. rewrite File,Head,<- app_assoc. apply placed_in_piece.
  - split.
    + unfold lines. rewrite (SelectFamilies.entry_lines _ _ _ Ret). intros op Here v.
      apply in_app_iff in Here as [Setup|Move].
      * cbn in Setup. repeat (destruct Setup as [<-|Setup]; [apply ordinary_here;discriminate|]). contradiction.
      * pose proof (SelectFamilies.local_transfers _ _ _ _ _ _ Image) as Local.
        apply Forall_forall with (x:=op) in Forms,Local; try assumption.
        destruct op; try contradiction. now apply ordinary_here.
    + split.
      * intros j Range. destruct (Nat.eq_dec j last) as [->|Different].
        -- rewrite <- Len. eapply prologue_label; [exact Built|exact X|exact Blocks|now rewrite Direct].
        -- apply (SelectFamilies.straight md os Built x lines X Code Empty). unfold last,pc in *. lia.
      * split; [|exact Len]. destruct (item_facts _ _ X) as (_ & _ & Plan & _).
        rewrite <- Len. exact (proj1 (prologue_end os i f pl rc Listed (lower_aligned _ _ _ Plan) b bs Blocks)).
Qed.

(** A conditional branch can fall through to the next label. That
    label is inside the transition, even when the following block
    contains no instruction before its terminator. *)

From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Amd64EmitListing Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma next_label os md x n eb t : force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Terminator n eb -> nth_error (allocated_blocks (lowered x)) n = Some eb ->
  to_next t (following (lowered x) n) = true -> emitted x <> [] -> resumes os md x = [] ->
  cuts os md (finish os x) = false.
Proof.
  intros Built X Act E Fall Nonempty No. destruct x as [i f p r kind]. cbn [action lowered] in Act,E,Fall. subst kind.
  set (x := Item i f p r (Terminator n eb)) in *.
  destruct (item_facts _ _ X) as (At & Plain & P & R & Member).
  cbn [x index fn context lowered] in At,Plain,P,R,Member.
  set (base := fun k => List.length (before_block os i f p r k)).
  assert (Mono : forall a b, a <= b -> base a <= base b).
  { intros a b Le. induction Le; [lia|]. eapply Nat.le_trans; [exact IHLe|].
    unfold base,before_block. rewrite !length_app. pose proof (block_step r (allocated_blocks p) m). lia. }
  assert (End : finish os x = base (S n)).
  { unfold finish,x,base,before_block. cbn [start emitted index fn lowered context action].
    unfold before_block,following. rewrite !length_app,(block_at _ _ _ _ E),block_contents.
    cbn [List.length]. rewrite length_app. lia. }
  assert (Lower : start os x < finish os x) by (unfold finish; destruct (emitted x); [contradiction|cbn [List.length]; lia]).
  destruct (cuts os md (finish os x)) eqn:Cut; [|reflexivity]. apply existsb_exists in Cut as (y & Y & Here).
  apply existsb_exists in Here as (k & Point & Eq). apply Nat.eqb_eq in Eq. subst k.
  assert (Same : start os y = finish os x).
  { destruct Point as [<-|Resume]; [reflexivity|]. pose proof (resume_bound _ md _ _ Resume).
    destruct (file_apart _ _ _ _ Built X Y) as [<-|[A|A]]; [rewrite No in Resume; contradiction|lia|lia]. }
  destruct (file_bound _ _ _ _ _ _ _ Built At Plain P R Member) as [Low _].
  assert (High : finish os x < file_offset os (S i)).
  { unfold following in Fall. destruct (skipn (S n) (allocated_blocks p)) as [|next rest] eqn:Blocks; [discriminate|].
    assert (Next : nth_error (allocated_blocks p) (S n) = Some next).
    { clear -Blocks. revert Blocks. generalize (S n) as k. generalize (allocated_blocks p) as bs.
      intros bs k. revert bs. induction k; intros [|a bs] H; try discriminate; [now injection H as <- _|now apply IHk]. }
    assert (T : In (Item i f p r (Terminator (S n) next)) (function_items i f p r)).
    { right. apply in_app_iff. right. apply numbered_in. exists (S n),next. split; [exact Next|].
      apply in_app_iff. right. apply in_app_iff. right. now left. }
    destruct (file_bound _ _ _ _ _ _ _ Built At Plain P R T) as [_ Upper].
    rewrite End. unfold base,finish in *. cbn [start index fn lowered context action] in Upper. lia. }
  apply item_origin in Y as (j & g & q & s & Bt & Plain' & Q & S' & Y).
  destruct (file_bound _ _ _ _ _ _ _ Built Bt Plain' Q S' Y) as [A B].
  destruct (Nat.lt_trichotomy i j) as [Lt|[<-|Gt]].
  - pose proof (file_mono os (S i) j Lt). lia.
  - rewrite At in Bt. injection Bt as <-. rewrite P in Q. injection Q as <-. rewrite R in S'. injection S' as <-.
    rewrite End in Same. unfold function_items in Y. cbn zeta in Y. destruct Y as [<-|Y].
    + unfold base,before_block,head,allocated_head in Same. cbn [start index fn lowered context action] in Same.
      unfold rentry_lines in Same. cbn zeta in Same. rewrite !length_app in Same. cbn [List.length] in Same. lia.
    + apply in_app_iff in Y as [Priv|Blocks].
      * destruct (has_private_entry _); [destruct Priv as [<-|[]]|contradiction].
        unfold base,before_block,head,allocated_head in Same. cbn [start index fn lowered context action] in Same.
        unfold shim,rentry_lines in Same. cbn zeta in Same. rewrite !length_app in Same. cbn [List.length] in Same. lia.
      * apply numbered_in in Blocks as (m & block & F & Y).
        assert (Range : S (base m) <= start os y <= S (base m) + List.length (flat_map (reinst_lines r (eb_label block)) (eb_insts block))).
        { apply in_app_iff in Y as [Lab|More].
          - destruct (targeted _ _); [destruct Lab as [<-|[]]|contradiction]. cbn [start index fn lowered context action firstn flat_map List.length Nat.add]. unfold base. lia.
          - apply in_app_iff in More as [Ops|[<-|[]]].
            + apply numbered_in in Ops as (k & op & _ & [<-|[]]). cbn [start index fn lowered context action Nat.add]. unfold base.
              pose proof (f_equal (fun xs => List.length (flat_map (reinst_lines r (eb_label block)) xs)) (firstn_skipn k (eb_insts block))) as Len.
              cbn beta in Len. rewrite flat_map_app,length_app in Len. lia.
            + cbn [start index fn lowered context action Nat.add]. unfold base. lia. }
        destruct (Nat.lt_trichotomy m n) as [Lt|[<-|Gt]].
        -- pose proof (Mono _ _ Lt). assert (start os y <= base (S m)).
           { unfold base,before_block in Range |- *. rewrite !length_app in Range |- *.
             rewrite (block_at _ _ _ _ F),block_contents. cbn [List.length]. rewrite length_app. lia. }
           unfold x in Lower,End. cbn [start index fn lowered context action] in Lower. unfold base in *. lia.
        -- rewrite E in F. injection F as <-. unfold x in Lower,End. cbn [start index fn lowered context action] in Lower. unfold base in *. lia.
        -- pose proof (Mono _ _ Gt). lia.
  - pose proof (file_mono os (S j) i Gt). unfold finish in B. lia.
Qed.

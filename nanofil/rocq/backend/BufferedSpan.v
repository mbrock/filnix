(** A [[span_test]] reads a saved lower and may read the object header.
    The private slot belongs to the adapter loan, while the public
    collector map still describes the object. *)
From Backend Require BufferedLet.
From Backend Require BufferedFrame BufferedCut BufferedAdvance FixedPublic FixedSender.
From Backend Require BufferedOrigin.
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Nanofil Require Validate IRNotation.
From Backend Require Import Text Asm Plan Layout EmitInst Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Amd64Labels Amd64AllocatedHome Amd64StaticUsesLines Amd64Compiled
  Amd64AuditCompiler Amd64NativeHeap Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectFragment SelectALU SelectSpanBounds SelectSpanRun SelectFootprint SelectRetained SelectScalar
  SelectLayout SelectDriver SelectInv SelectLet SelectRouting SelectCompare SelectMoves SelectSpill SelectLoadForm SelectLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectSpan SelectWindows.
From Backend Require RootLet RootAdvance ProviderLoan RootPaths RootReturn PacketTransfer.
Theorem run_span_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  SelectRuntime.honest w rt ->
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md os a ge result route fam_span.
Proof.
  intros Honest Valid Plain Keep Built Labels Origins saved how x c inner sites l pc u rep Test Ok Site Cut Inv Public Account Leaf.
  pose proof Inv as [Ready _ _ Program Path _ _ Anchor _ Phase Roots _ _].
  pose proof (BufferedLet.typed _ _ _ _ _ _ Program Ready Path) as Typed.
  assert (PhaseAt : phase w md os a inner l pc u \/ resume_suffix md os pc) by (destruct Phase as [[_ P]|[R _]]; auto).
  assert (Sites : RootLet.let_sites_by w md os a ge route (span_ok x) (fun _ _ _ _ _ => False)).
  { apply (RootLet.home_sites_by _ _ _ _ _ route _ _ Valid Plain Keep Built).
    intros y ord eb off idx d k o args Act Accepted.
    destruct (span_shape _ _ _ _ _ _ Accepted) as (low & high & p & -> & -> & -> & _).
    split; [exact (or_introl (or_introl eq_refl))|]. split; [intros; contradiction|].
    eapply span_plain; exact Act. }
  unfold fam_span,let_family in Ok. destruct (action x) as [| |ord eb offset ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  destruct (span_shape _ _ _ _ _ _ Ok) as (low & high & p & -> & -> & -> & Dest & Input).
  destruct (Sites x inner l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut PhaseAt Typed) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & State & Plan & Ctx & Member & Unique & Home & _ & Pos & Interior & Exit).
  destruct Site as (X & _ & Listing & _). pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  set (f := fn x) in *. set (rc := context x) in *. set (b := eb_label eb) in *.
  set (i := Let d W (SpanTest low high) [p]) in *.
  set (cur := cursor f st locals cs b (i::locs ++ rest) j m fuel) in *.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as (Bounds & _).
  assert (Lines : emitted x = span_code rc b (decimal idx) low high p d).
  { unfold emitted. rewrite Act. apply span_lines. }
  rewrite Lines in Here,Interior,Exit.
  refine (ProviderLoan.transfer a route OutsideStep result ge (layout_of md) c (cuts os md) rep (cuts os md) (fun _ h => h) false cur pc u _).
  refine (span_execute w md os a ge (ProviderLoan.restricted a route) (cuts os md) _ c inner (PacketTransfer.physical c)
    entry x b (decimal idx) st locals cs locs rest j m fuel d low high p pc u Honest Labels Skip Plan Ctx Member Unique
    Input (Home Dest) Typed State Bounds Roots (ProviderLoan.retained w md c cur u) Here Interior _).
  intros next v Reach Next Active Effect.
  destruct (Exit None next _ Reach Next eq_refl) as [[Cut' Begin] [Site' Frame]].
  fold rc. rewrite Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
  destruct (BufferedAdvance.advance OutsideStep w md os a ge saved how c inner Test sites entry cur u next _ pc _ Origins Inv Public State
    (nth_error_In _ _ (proj1 (item_facts _ _ X))) ltac:(discriminate) Active Effect Frame Begin) as [Now Opened].
  apply Leaf; try assumption. now rewrite (proj1 (proj1 Effect)).
Qed.

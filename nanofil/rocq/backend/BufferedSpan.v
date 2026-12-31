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
    destruct (span_shape _ _ _ _ _ _ Accepted) as (low & high & p & src & dst & delta & -> & -> & -> & R & D & S & _).
    split; [exact (or_introl (or_introl eq_refl))|]. split; [intros; contradiction|]. apply no_resumes. unfold emitted. rewrite Act.
    change (Forall (fun line => uninterrupted (outside_code (output_lines os)) line = true)
      (rspan_test_lines (context y) (eb_label eb) (decimal idx) low high (Tmp p) d)).
    unfold rspan_test_lines,rflight_load,rload,rlower_load,lower_load,slot_load,with_slot,rstore_key,span_end.
    rewrite R,D,S. repeat match goal with |- context [if ?t then _ else _] => destruct t end; repeat constructor. }
  unfold fam_span,let_family in Ok. destruct (action x) as [| |ord eb offset ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  destruct (span_shape _ _ _ _ _ _ Ok) as (low & high & p & src & dst & off & -> & -> & -> & Reg & Dst & Slot & PI & PH).
  destruct (Sites x inner l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut PhaseAt Typed) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & State & Plan & Ctx & Member & Unique & Home & _ & Pos & Interior & Exit).
  destruct Site as (X & _ & Listing & _). pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  set (f := fn x) in *. set (rc := context x) in *. set (b := eb_label eb) in *.
  set (i := Let d W (SpanTest low high) [Tmp p]) in *.
  set (cur := cursor f st locals cs b (i::locs ++ rest) j m fuel) in *.
  set (pm := lo_place (layout_of md) f) in *.
  pose proof (here _ _ _ _ _ _ _ _ State) as Rep. destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as (Bounds & _).
  assert (Pm : pm = allocated_placement f (lowered x) rc).
  { unfold pm,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Ptr : In (p,P) (pm_temps pm)) by (rewrite Pm; exact (temp_member _ _ _ PI)).
  assert (Homes : pm_home pm p = HReg src /\ pm_lower pm p = HSlot off).
  { rewrite Pm. cbn [allocated_placement pm_home pm_lower]. unfold temp_home,lower_home,key_pm_loc.
    unfold kept in PH. unfold f. now rewrite PH,Reg,Slot. }
  destruct Homes as [HP LP].
  assert (Body : body pm rc entry st u).
  { destruct Rep as (pl & rc' & P' & C' & Body). cbn [cur cursor lc_frame lf_fn lf_store] in P',C',Body.
    rewrite Plan in P'. injection P' as <-. rewrite Ctx in C'. now injection C' as <-. }
  destruct (span_operand w md c cur u pm rc entry st p src off rt Honest eq_refl ltac:(discriminate) (or_introl eq_refl) Roots eq_refl Ptr HP LP Body
    (Typed p P (or_introl eq_refl) Ptr)) as (cap & K & ro & arrays & Heap & Root & Link & Input).
  assert (Access : slot_access rc (PacketTransfer.physical c) entry m u off S64 Read).
  { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
    eapply (slots _ _ _ _ _ _ _ _ State _ _ p P off Plan Ctx); cbn [cur cursor lc_frame lf_fn]; rewrite <- Pm; [exact Ptr|now right]. }
  assert (Lines : emitted x = span_code rc b (decimal idx) low high p d).
  { unfold emitted. rewrite Act. apply span_lines. }
  rewrite Lines in Here,Interior,Exit. unfold has_location,integer_destination in Home. rewrite Dst in Home.
  destruct (Home eq_refl) as [Place Saved].
  refine (ProviderLoan.transfer a route OutsideStep result ge (layout_of md) c (cuts os md) rep (cuts os md) (fun _ h => h) false cur pc u _).
  refine (span_run a (PacketTransfer.physical c) ge (layout_of md) cur (ProviderLoan.restricted a route) (cuts os md) _ w md K ro arrays
    entry rc b (decimal idx) low high p d src dst off cap pc u Reg Dst Slot Access Labels Here Interior (ProviderLoan.retained _ _ _ _ _ _ _ _ Heap) Root Link _ _).
  { intros _. exists p, (get_reg S64 (home_register src) u). split; [reflexivity|exact Input]. }
  set (addr := get_reg S64 (home_register src) u) in *.
  set (lw := read_at S64 (bytes u) (get_reg S64 RBP u-off)) in *.
  set (bit := probe u lw addr low high).
  intros v [Same Value] Small.
  assert (Eval : inst_step ge (frame_of (layout_of md) (lc_frame cur)) m i =
    Some (IContinue (put d (WInt bit) (view pm st)) locals m)).
  { pose proof (proj2 (probe_agrees _ _ _ _ _ _ _ addr low high (retained_heap _ _ _ _ _ _ _ _ Heap) Root)) as Result.
    change (op_res (SpanTest low high) W [WPtr (mkPtr addr cap)] m = Some (OpRes (RVal (WInt bit)) m)) in Result.
    unfold pm in *. cbn -[lookup view lo_place op_res] in Input |- *. rewrite Input. cbn -[op_res]. now rewrite Result. }
  destruct (write_result md entry ge f (lowered x) rc st locals cs b locs rest j m fuel d W (SpanTest low high) [Tmp p] u v dst bit
    Skip Plan Ctx (or_introl eq_refl) Member Unique Place Saved Rep (proj1 Same) (proj1 (proj2 Same))
    (fun s => preserve_body _ _ s _ _ _ Same) Small Eval) as (next & Reach & [Next Active] & Effect).
  exists next. split; [exact Reach|]. destruct (Exit None next _ Reach Next eq_refl) as [[Cut' Begin] [Site' Frame]].
  rewrite Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
  destruct (BufferedAdvance.advance OutsideStep w md os a ge saved how c inner Test sites entry cur u next _ pc _ Origins Inv Public State
    (nth_error_In _ _ (proj1 (item_facts _ _ X))) ltac:(discriminate) Active Effect Frame Begin) as [Now Opened].
  apply Leaf; try assumption. now rewrite (proj1 (proj1 Effect)).
Qed.

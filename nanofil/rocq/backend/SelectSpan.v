(** A [[span_test]] returns a word without trapping. We take the
    address from a register and the [[lower]] from the pointer's
    private slot, then follow both paths to the next instruction. *)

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

Section CallerMode.
Context {allow_locals : bool}.

Definition span_ok item rc d k o args := match k,o,args with
  | W,SpanTest _ _,[Tmp p] => match nm_find p (rc_reg rc),nm_find d (rc_reg rc),slot (rc_cx rc) (KLower (KTmp p)) with
    | Some _,Some _,Some _ => temp item p P && kept item p
    | _,_,_ => false end
  | _,_,_ => false end.
Definition fam_span x := let_family (span_ok x) x.

Lemma span_shape item rc d k o args : span_ok item rc d k o args = true ->
  exists low high p src dst off, k = W /\ o = SpanTest low high /\ args = [Tmp p] /\
    nm_find p (rc_reg rc) = Some src /\ nm_find d (rc_reg rc) = Some dst /\
    slot (rc_cx rc) (KLower (KTmp p)) = Some off /\ temp item p P = true /\ kept item p = true.
Proof.
  unfold span_ok. destruct k,o; try discriminate. destruct args as [|[p| |] [|]]; try discriminate.
  destruct (nm_find p _) eqn:R; try discriminate. destruct (nm_find d _) eqn:D; try discriminate.
  destruct (slot _ _) eqn:S; try discriminate.
  rewrite andb_true_iff. intros [T K]. do 6 eexists. repeat split; eassumption.
Qed.

Lemma span_operand w md c l u pm rc entry st p src off rt :
  SelectRuntime.honest w rt -> pm = lo_place (layout_of md) (lf_fn (lc_frame l)) ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> In p (next_uses (lf_at (lc_frame l))) ->
  resident w md c l u -> lf_store (lc_frame l) = st ->
  In (p,P) (pm_temps pm) -> pm_home pm p = HReg src -> pm_lower pm p = HSlot off ->
  body pm rc entry st u -> (exists v, lookup p (view pm st) = Some v /\ read_temp pm st p P = Some v /\ word_at_class P v = Some v) ->
  let lw := read_at S64 (bytes u) (get_reg S64 RBP u-off) in
  exists cap K ro arrays, retained_on w md c l u K ro arrays /\ lower_on K (lc_mem l) ro u lw cap /\
    linked_lower rt ro lw cap /\ lookup p (view pm st) = Some (WPtr (mkPtr (get_reg S64 (home_register src) u) cap)).
Proof.
  intros Honest -> Point Use (K & ro & arrays & H & _ & [Roots _] & _) <- Member Home Lower Body Read lw.
  destruct (read_pointer _ _ _ _ _ _ _ _ Member Home Lower Body Read) as (cap & Input & Cell & Bits).
  unfold layout_of in Member. rewrite LocatedNeed.allocated_inventory in Member.
  apply (proj1 (in_body w md c l u K ro Point)) in Roots.
  destruct (named_operand _ _ _ _ _ _ _ _ _ _ _ Honest Roots Member Use Bits Lower) as [Root Link].
  exists cap,K,ro,arrays. auto.
Qed.

Theorem run_span_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  SelectRuntime.honest w rt ->
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  preserving_by w md os a ge allow_locals route (result:=result) fam_span.
Proof.
  intros Honest Valid Plain Keep Built Labels Typed x c l pc u Ok Site Cut _ Inv.
  assert (Sites : let_sites_by (allow_locals:=allow_locals) w md os a ge route (span_ok x) (fun _ _ _ _ _ => False)).
  { apply (home_sites_by _ _ _ _ _ route _ _ Valid Plain Keep Built Typed).
    intros y ord eb off idx d k o args Act Test.
    destruct (span_shape _ _ _ _ _ _ Test) as (low & high & p & src & dst & delta & -> & -> & -> & R & D & S & _).
    split; [exact (or_introl (or_introl eq_refl))|]. split; [intros; contradiction|]. apply no_resumes. unfold emitted. rewrite Act.
    change (Forall (fun line => uninterrupted (outside_code (output_lines os)) line = true)
      (rspan_test_lines (context y) (eb_label eb) (decimal idx) low high (Tmp p) d)).
    unfold rspan_test_lines,rflight_load,rload,rlower_load,lower_load,slot_load,with_slot,rstore_key,span_end.
    rewrite R,D,S. repeat match goal with |- context [if ?t then _ else _] => destruct t end; repeat constructor. }
  unfold fam_span,let_family in Ok. destruct (action x) as [| |ord eb offset ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  destruct (span_shape _ _ _ _ _ _ Ok) as (low & high & p & src & dst & off & -> & -> & -> & Reg & Dst & Slot & PI & PH).
  destruct (Sites x c l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut Inv) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & State & Plan & Ctx & Member & Unique & Home & _ & Pos & Interior & Exit).
  destruct Site as (X & _ & Listing & _). pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  destruct Inv as [Ready Outside Origin Path Replay Map _ Roots Program Local Bank].
  set (f := fn x) in *. set (rc := context x) in *. set (b := eb_label eb) in *.
  set (i := Let d W (SpanTest low high) [Tmp p]) in *.
  set (cur := cursor f st locals cs b (i::locs ++ rest) j m fuel) in *.
  set (pm := lo_place (layout_of md) f) in *.
  pose proof (here _ _ _ _ _ _ _ _ State) as Rep. pose proof (bounds_at _ _ _ _ _ _ _ _ State) as Bounds.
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
    (Typed _ _ Ready Path p P (or_introl eq_refl) Ptr)) as (cap & K & ro & arrays & Heap & Root & Link & Input).
  assert (Access : slot_access rc c entry m u off S64 Read).
  { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
    eapply (slots _ _ _ _ _ _ _ _ State _ _ p P off Plan Ctx); cbn [cur cursor lc_frame lf_fn]; rewrite <- Pm; [exact Ptr|now right]. }
  assert (Lines : emitted x = span_code rc b (decimal idx) low high p d).
  { unfold emitted. rewrite Act. apply span_lines. }
  rewrite Lines in Here,Interior,Exit. unfold has_location,integer_destination in Home. rewrite Dst in Home.
  destruct (Home eq_refl) as [Place Saved].
  refine (span_run a c ge (layout_of md) cur route (cuts os md) (region_post m (rep os md (inv_by w md os a ge allow_locals route))) w md K ro arrays
    entry rc b (decimal idx) low high p d src dst off cap pc u Reg Dst Slot Access Labels Here Interior Heap Root Link _ _).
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
    (fun s => preserve_body _ _ s _ _ _ Same) Small Eval) as (next & Reach & [Next Active] & Effect & results & Steps & Preserved & Flow).
  exists next. split; [exact Reach|]. destruct (Exit None next _ Reach Next eq_refl) as [[Cut' Begin] [Site' Frame]].
  rewrite Cut'. apply local_leaf. split; [now rewrite (proj1 Effect)|]. split; [exact Site'|]. constructor; try assumption.
  - destruct Path as (ticks & init & first & Neg & Start & Path). exists ticks,init,first.
    split; [exact Neg|]. split; [exact Start|eapply SelectLiveness.append_core; eassumption].
  - exact (replay_local _ _ _ _ _ _ _ Program Ready Replay Steps).
  - unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Map.
  - apply running; [exact Frame|exists entry; eapply keep_frame; eassumption|exact Begin].
  - eapply private_roots; [exact Ready|exact State|exact Active|exact Roots|exact Effect|exact (proj1 Preserved)|discriminate|exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|exact (SelectRuntime.linked_origins _ _ Honest)|exact Program|exact Path|exact Local|exact (proj2 (proj2 Preserved))| |].
    { intros K0 ro0 pl0 rc0 f0 Lower0 Ctx0 Meta BP0 [Live0 _]. rewrite BP0 in Live0.
      eapply SelectMapFlow.flow_row; eassumption. }
    intros K' ro' Meta Old. destruct Program as (_ & _ & _ & Env).
    eapply local_demands; [exact Valid|exact Plain|exact Keep|exact Env|exact Ready|exact Path|exact Steps|exact Flow|
      exact Rep|exact Active|exact Meta|exact (proj1 Effect)|exact Old].
  - eapply keep_locals; [exact State|exact Active|exact Local|discriminate|exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|exact Effect|exact Preserved].
  - unfold balance in *. now rewrite (proj1 Preserved),(proj1 Effect),(proj1 (proj2 Effect)).
Qed.

Theorem run_span {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :
  SelectRuntime.honest w rt ->
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  preserving w md os a ge allow_locals hs (result:=result) fam_span.
Proof. exact (run_span_by w md os a ge (FileRun a hs)). Qed.

Import IRNotation.
Example wide_span : let file := [IFunc ir_fn{ "export" "span"(P %"p") -> (RClass W) {
  @"entry": %"ok" : W = (SpanTest 4294967288 4294967296) %"p" => ret %"ok"
} }] in Validate.valid file = Some true /\
  match force_pieces (module_code_allocated file) with Some _ => True | None => False end /\
  existsb fam_span (items file) = true.
Proof. vm_compute. repeat split. Qed.
End CallerMode.

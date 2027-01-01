(** The two adapters still answer the old site. The width collision
    has the argument shape that both callers need, even though the
    current checker refuses to admit that instruction. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Syntax ExternalMachine.
From Backend Require Import Amd64Machine Amd64Flow Amd64File SelectDriver SelectCrossEdge Amd64Compiled OutsideReplay TwoBase.
From Backend Require TwoRows OutsideEvidence OutsideFastControl SelectFamilies SelectDynamicForm
  IndirectStartup OutsideSelected Ownership Regs
  SelectImportLane CallerInputs OutsideDispatch Indirect OutsideService OutsideChoice OutsideRow
  ImageBuild ImageRows FastPair SelectImport MachineReplay FunctionImage OutsideEntry.
Import ListNotations.

Example adapters os item ord eb off op idx out p tag args size cells need results pc shared :
  test i os item = true -> action item = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,out,p,tag,args,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true (program (files i)) item = true /\
  exists inventory, OutsideEvidence.outside (extra:=[]) raw loc V [] TwoRows.abort shared i pc inventory tag
    (SelectImportLane.binding_of (context item) out) args /\ Indirect.clear raw V [] i item.
Proof.
  intros On Act Dec. split.
  - exact (CallerInputs.family raw loc V [] (fun _ => false) TwoRows.abort test i os item TwoRows.required On).
  - destruct (TwoRows.required (ex_intro _ i (ex_intro _ os (ex_intro _ item On)))) as (t & _ & _ & _ & _ & Full).
    exists t. exact (OutsideDispatch.legacy raw loc V [] TwoRows.abort shared i pc t item ord eb off op idx out p tag args size cells need results
      (proj2 (Full i os item On)) Act Dec).
Qed.

Example disabled :
  let md := program (OutsideFastControl.files i) in
  existsb (SelectFamilies.fam_dynamic_for true md) (items md) = true /\
  OutsideReplay.checked OutsideFastControl.files OutsideFastControl.linked = false.
Proof. vm_compute. split; reflexivity. Qed.

(** The same caller can reach a real fast instruction. We use the two
    adapters' stopping helper so the service must justify a terminal
    response at that instruction, without assuming a successful return. *)
Module F := OutsideFastControl.
Definition stopping := ImageBuild.files F.linked 0 (src collision) (ls collision) F.points 1 F.built
  (fun _ => F.shared) helpers (fun _ _ => None).

Example wrong_key : OutsideEntry.restrict stopping F.locate (fun _ => Some (key true)) i 9487424 = None.
Proof. vm_compute. reflexivity. Qed.

Example reached : match MachineReplay.replay stopping F.locate (fun _ _ => None) 39 [] i 5 (initial true) with
  | Some (_,j,p,u) => p = 44%nat /\ nth_error (ls collision O) p = Some SelectImport.fast_line /\
    match FunctionImage.step stopping F.locate (fun _ _ => None) j p (fun _ => false) SelectImport.fast_line u with
    | Some (FunctionImage.done (RuntimeStop name Exhausted),_) => name = F.service
    | _ => False end
  | _ => False end.
Proof. vm_compute. repeat split. Qed.

Definition where_at := Ownership.locate 1 F.points 0.
Example offer : match fn_blocks (caller collision) with
  | [b] => match b_insts b with
    | [_; RawCall d _ args] => OutsideEvidence.outside (extra:=[]) stopping where_at (view F.linked) []
        TwoRows.abort F.shared i 44 F.linked 135 d args
    | _ => False end
  | _ => False end.
Proof.
  cbn [caller FastPair.send fn_blocks b_insts]. intros n addr (r & Find & Name & Value & _) Own.
  apply ImageRows.named_spec in Find as (_ & Member & _).
  change (In r [F.E.Row (fn_name close) None [O] (F.E.Function 4096)]) in Member.
  destruct Member as [<-|[]]. subst n. injection Value as <-.
  unfold OutsideEvidence.row,OutsideChoice.choose. rewrite Own.
  exists (match OutsideRow.lookup (ImageViews.at_file (view F.linked) i) (fn_name close) with Some g => g | None => close end),
    9487424%Z,F.service.
  intros D [label result target actual rest jump] Name Res Args.
  cbn [site_name site_result site_args] in Name,Res,Args. subst target result actual. split.
  - unfold OutsideChoice.selected. do 3 (split; [vm_compute; reflexivity|]).
    constructor; vm_compute; try reflexivity; try discriminate; try easy; auto 8.
  - intros how c l xs v. unfold OutsideService.service. cbv zeta. intros. exists Exhausted. split; [reflexivity|exact Logic.I].
Qed.

(** The loader requests exactly one pointer call. It can check the
    final PC and its successor even while the old gate rejects the call. *)
Definition requests := IndirectStartup.selected stopping (view F.linked) [] IndirectStartup.calls.
Definition listing := match force_pieces (Regs.module_code_allocated (program (stopping i))) with
  | Some os => os | None => [] end.
Definition observed shared q := match requests with
  | [(j,item)] => match OutsideDispatch.checked_pc (stopping j) listing item with
    | Some pc => andb (Nat.eqb pc q) (andb (OutsideSelected.window stopping where_at (view F.linked) [] j listing item)
        (match OutsideEntry.restrict stopping where_at shared j 9487424 with Some k => String.eqb k F.service | None => false end))
    | None => false end
  | _ => false end.
Example exact_only : observed F.shared 44 = true /\ observed F.shared 43 = false /\
  observed F.shared 45 = false /\ observed (fun _ => Some (key true)) 44 = false /\
  IndirectStartup.valid stopping (view F.linked) [] where_at (fun _ => false) F.linked IndirectStartup.calls = false.
Proof. vm_compute. repeat split. Qed.

Example selected_offer : OutsideSelected.permissions stopping where_at (view F.linked) [] F.linked
    TwoRows.abort F.shared IndirectStartup.calls [].
Proof.
  intros j item Member. change (In (j,item) requests) in Member.
  let calls := eval vm_compute in requests in change (In (j,item) calls) in Member.
  destruct Member as [Eq|[]]. injection Eq as <- <-.
  fold i. assert (Build : force_pieces (Regs.module_code_allocated (program (stopping i))) = Some listing) by (vm_compute; reflexivity).
  rewrite Build.
  do 2 (split; [vm_compute; reflexivity|]). split; [exact offer|].
  eapply Indirect.clear_empty with (T:=F.linked); [intros b H; exact H|reflexivity].
Qed.

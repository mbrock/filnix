(** The caller passes a 64-bit integer to close, whose declaration takes
    a 32-bit integer. We bind the actual call to the library's fast key
    and check the conversion without assuming any helper behavior. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Layout Amd64File SelectCrossEdge ImageViews OutsideReplay.
From Backend Require OutsideEntry OutsideFast Hit ImageBuild ImageEnvironment ResolutionControl FastPair OutsideChoice OutsideRow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module E := ImageEnvironment.
Definition service := impl_symbol 135 "close".
Definition shared x := if x =? 9487424 then Some service else None.
Definition original := table collision true.
Definition linked := E.Table (fun j => (service,9487424) :: E.labels original j)
  (E.inventory original) (E.reserve original) (E.fast original) (E.outside original)
  (E.origins original) (E.singleton_base original).
Definition points := ResolutionControl.points (ls collision).
Example built : ImageBuild.check linked 0 (src collision) (ls collision) points 1 = true.
Proof. vm_compute. reflexivity. Qed.
Definition files := ImageBuild.files linked 0 (src collision) (ls collision) points 1 built
  (fun _ => shared) ImageBuild.inert (fun _ _ => None).
Definition locate x := option_map (fun p => (i,p)) (line_at (addr (files i)) x).

Example positive : match fn_blocks (caller collision) with
  | [b] => match b_insts b with
    | [_; RawCall d _ args] =>
      let s := mkCallSite (b_label b) d (fn_name close) args [] (b_jump b) in
      exists g, OutsideFast.bind files locate i (at_file (view linked) i) s =
        Some (g,135,(9487424,service)) /\ Hit.good s g /\
        OutsideEntry.restrict files locate shared i 9487424 = Some service /\
        indirect_call_conv g d args [WInt 4294967297] = Some (Converted [WInt 1] None)
    | _ => False end
  | _ => False end.
Proof.
  cbn [caller FastPair.send fn_blocks b_insts].
  eexists. split; [vm_compute; reflexivity|]. split; [|split; vm_compute; reflexivity].
  constructor; vm_compute; try reflexivity; try discriminate; try easy; auto 8.
Qed.

(** The same object chooses the adapter for a different signature.
    A compiled owner blocks library selection even when the tag agrees. *)
Definition actual := OutsideRow.object_tag (at_file (view linked) i) (fn_name close).
Example mismatch : OutsideChoice.choose (count:=1) (fun _ => None) (fn_name close) 134 actual = OutsideChoice.adapter.
Proof. vm_compute. reflexivity. Qed.
Example owned : OutsideChoice.choose (fun _ => Some i) (fn_name close) 135 actual = OutsideChoice.compiled i.
Proof. reflexivity. Qed.

Example dispatch : match fn_blocks (caller collision) with
  | [b] => match b_insts b with
    | [_; RawCall d _ args] =>
      let s := mkCallSite (b_label b) d (fn_name close) args [] (b_jump b) in
      exists g, OutsideChoice.selected (fun _ => None) files locate i (at_file (view linked) i) shared s 135 g 9487424 service /\
        indirect_call_conv g d args [WInt 4294967297] = Some (Converted [WInt 1] None)
    | _ => False end
  | _ => False end.
Proof.
  pose proof positive as Hit. cbn [caller FastPair.send fn_blocks b_insts] in Hit |- *.
  destruct Hit as (g & Bind & Good & Shared & Conv). exists g. split; [|exact Conv].
  split; [vm_compute; reflexivity|]. exact (conj Bind (conj Shared Good)).
Qed.

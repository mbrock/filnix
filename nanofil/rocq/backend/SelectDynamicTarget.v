(** A retained pointer supplies the name of its function object, if it
    has one. The linker accounts for that name before the processor
    chooses between the fast entry and the adapter. An interior address
    fails the check even when its lower names a function. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Amd64Flow Amd64ProcedureLoop Amd64NativeHeap Amd64File
  SelectRuntime SelectImport SelectIndirectLink SelectDynamicForm.
From Backend Require SelectRejected.
Local Open Scope Z_scope.

Section Targets.
Context (w : SelectRuntime.world) (md : Syntax.module) {rt code} (a : addresses rt code) (ge : genv).

Lemma classify {OutsideStep : OpenIR.effect} K m ro u lw cap addr sig args result :
  needs_dynamic md = true -> dynamic_links w md a ge -> accounts OutsideStep w md a ge ->
  forallb (local_path md sig args result) md = true -> home_lower w K m ro u lw cap ->
  (cap = OpaqueFn lw /\ outside_function w lw /\ SelectFootprint.function_header u lw) \/
  (function_check_res ge (mkPtr addr cap) = Some (RTrap NotAFunction) /\
    (forall n, cap = Fn n -> function_pointer ge n = Some (mkPtr lw (Fn n)))) \/
  exists n tag entry, cap = Fn n /\ addr = lw /\ function_lower w n = Some lw /\
    function_pointer ge n = Some (mkPtr lw (Fn n)) /\
    (fast_object w n = Some (tag,entry) \/ (tag = 0 /\ fast_object w n = None /\ exists generic, generic_header w lw generic)) /\
    ((exists g need ws res, find_direct n md = Some (Semantics.Defined g) /\
       (Abi.public_object g = Some (FastAndGeneric tag need ws res) \/
        (tag = 0 /\ 0 < sig /\ Abi.public_object g = Some (GenericOnly need ws res)))) \/
     exists b adapter, indirect_row w md a ge n lw b tag adapter /\ promise OutsideStep w md a ge n lw b tag adapter).
Proof.
  intros Dynamic Links Account All Root.
  destruct cap as [|b|b|n|ext|token key|lower];
    try (right; left; split; [reflexivity|intros; discriminate]).
  2,3: destruct Root as [[[Native _]|(b & obj & _ & _ & _ & Eq & _)]|[(n & Eq & _)|[(d & Eq & <- & Row & Header)|(k & i & Eq & _)]]]; try discriminate;
    try solve [inversion Native as [|id]; subst; destruct (ro id); discriminate | destruct (ro b); discriminate].
  2: { left. auto. }
  right.
  pose proof (SelectRejected.pinned_function _ _ _ _ _ _ _ Root) as Pin.
  destruct (Links Dynamic) as (Globals & Fast & _ & Generic & _).
  destruct (Account Dynamic n lw Pin) as [[g Find]|(b & tag & adapter & Row & Promise)].
  - pose proof (visible_function _ _ _ (Globals _ _ _ Find Pin) eq_refl) as Global.
    destruct (Z.eqb_spec lw addr) as [<-|Diff].
    + destruct (local_spec _ _ _ _ _ _ All Find) as [(need & ws & res & Object & Pos & Strong & _)|
        (tag & need & ws & res & _ & Object & _)].
      { destruct (Generic _ _ _ _ _ _ Strong Find Pin Object) as (addr & NoneFound & Header & _).
        right. exists n,0,addr. repeat split; try assumption.
        - right. split; [reflexivity|]. split; [exact NoneFound|now exists addr].
        - left. exists g,need,ws,res. split; [exact Find|]. right. auto. }
      destruct (Fast _ _ _ _ _ _ _ Find Pin Object) as [entry Table].
      right. exists n,tag,entry. repeat split; try assumption; [now left|]. left. exists g,need,ws,res. auto.
    + left. split; [|intros t [= <-]; exact Global]. unfold function_check_res. cbn [ptr_cap].
      rewrite Global. cbn [ptr_addr]. now rewrite (proj2 (Z.eqb_neq _ _) Diff).
  - pose proof Row as (Global & _ & _ & _ & _ & entry & generic & _ & Table & _).
    destruct (Z.eqb_spec lw addr) as [<-|Diff].
    + right. exists n,tag,entry. repeat split; try assumption.
      * destruct Table as [[FastRow _]|(Zero & _ & NoneFound & _ & Header)]; [now left|].
        right. split; [exact Zero|]. split; [exact NoneFound|now exists generic].
      * right. now exists b,adapter.
    + left. split; [|intros t [= <-]; exact Global]. unfold function_check_res. cbn [ptr_cap].
      rewrite Global. cbn [ptr_addr]. now rewrite (proj2 (Z.eqb_neq _ _) Diff).
Qed.
End Targets.

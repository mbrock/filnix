(** The IR executes free in the caller's frame. A normal return leaves
    its bindings alone, although the native call clobbers scratch
    registers. A failed check stops at the call itself. *)

From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64File
  Located LocatedAllocation Gimso SelectRep SelectFile SelectDriver SelectStack SelectImportResult SelectFree.
Import ListNotations.

Section Step.
Context (md : Syntax.module) (ge : genv) (l : lconfig) (site : call_site) (src : value) (p : ptr).
Let lo := layout_of md.
Let lf := lc_frame l.
Let old := view (lo_place lo (lf_fn lf)) (lf_store lf).
Let call := Call CVoid (Global free_name) [Arg P src].
Definition invocation := lf_doomed lf = None /\
  lf_at lf = Exec (site_label site) (call :: site_rest site) (site_jump site) /\
  map_option (arg_x ge old) [Arg P src] = Some [WPtr p] /\
  find_fn ge free_name = None /\ lookup free_name (ge_globals ge) = None /\
  ge_free ge (WPtr p) (lc_mem l) = free_res (WPtr p) (lc_mem l).

Lemma eval_free : invocation ->
  inst_step ge (frame_of lo lf) (lc_mem l) call =
  match free_res (WPtr p) (lc_mem l) with
  | Some (RVal _,m) => Some (IContinue old (lf_locals lf) m)
  | Some (RTrap why,_) => Some (IStop (Trap why))
  | Some (RUnchecked why,_) => Some (IStop (Unchecked why))
  | None => None end.
Proof.
  intros (_ & _ & Args & Find & Global & Free).
  unfold call,inst_step. change (fr_env (frame_of lo lf)) with old.
  rewrite Args,Find. unfold external_call, external_target. rewrite Global.
  change (negb (is_free_name free_name)) with false. rewrite Free.
  destruct (free_res _ _) as [[[[]|why|why] m]|]; reflexivity.
Qed.

Lemma continued v m : invocation -> free_res (WPtr p) (lc_mem l) = Some (ok,m) ->
  lstep ge lo l (resume_at l site m (refresh (lf_store lf) v)).
Proof.
  intros Site Free. pose proof (eval_free Site) as Run. rewrite Free in Run.
  destruct Site as (Doom & At & _).
  set (next := resume_external (config_of lo l) site old m).
  destruct l as [fr cs mem fuel].
  eapply lstep_local with (s0:=lf_store lf) (s1:=refresh (lf_store lf) v)
    (s2:=refresh (lf_store lf) v) (c':=next); [apply loses_same| |reflexivity| | |apply loses_same].
  - apply step_next. change (step ge (config_of lo (mkLConfig lf cs mem fuel)) = Next next).
    unfold step. cbn [config_of c_frame c_mem lc_frame lc_mem fr_at fr_doomed frame_of].
    rewrite At,Doom. change (lc_mem (mkLConfig fr cs mem fuel)) with mem in Run. rewrite Run.
    cbn [doomed_result call frame_of fr_doomed]. now rewrite Doom.
  - intros h Keep. apply (refresh_loses (Abi.module_symbols md) (lf_fn lf)). intro Lost.
    apply Keep. change (lost_during lo (lf_fn lf) (lf_at lf) h). rewrite At. split; [discriminate|exact Lost].
  - change (Located.writes (lo_place lo (lf_fn lf)) (point_defs (lf_fn lf) (lf_at lf)) old old
      (refresh (lf_store lf) v) (refresh (lf_store lf) v)). rewrite At.
    split; [intros n k T [Bad|Bad]; easy|reflexivity].
Qed.

Lemma refused why : invocation -> free_res (WPtr p) (lc_mem l) = Some (RTrap why,lc_mem l) ->
  lfinal ge lo l (Trap why).
Proof.
  intros Site Free. pose proof (eval_free Site) as Run. rewrite Free in Run.
  destruct Site as (Doom & At & _). exists (lf_store lf). split; [apply loses_same|].
  change (final ge (config_of lo l) (Trap why)). unfold final,step.
  change (c_frame (config_of lo l)) with (frame_of lo lf). change (c_mem (config_of lo l)) with (lc_mem l).
  change (fr_at (frame_of lo lf)) with (lf_at lf). change (fr_doomed (frame_of lo lf)) with (lf_doomed lf).
  rewrite At,Doom,Run. reflexivity.
Qed.
End Step.

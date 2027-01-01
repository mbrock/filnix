(** A service can change the result and the caller's memory, but it
    cannot change which instruction follows the call. When the call
    ends its block, we can check the return once before any reply. *)
From Stdlib Require Import List Bool Arith Lia.
From Nanofil Require Import Syntax Values Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Emit Amd64File Amd64Compiled
  Amd64AuditCompiler Amd64ProcedureLoop Amd64Survives Located SelectLayout Gimso SelectDriver SelectWindows
  SelectRouting SelectCompare SelectImportLane ServiceRequest.
From Backend Require ServiceGuard ServiceBack ServiceScalar SelectDynamicForm SelectFamilies
  SelectFastForm SelectFastWindow SelectDirect.
Import ListNotations.

Definition exit_item x n eb := Item (index x) (fn x) (lowered x) (context x) (Terminator n eb).

Definition check x := match SelectDriver.action x with
  | Instruction n eb k _ => Nat.eqb (S k) (length (eb_insts eb)) && SelectFamilies.fam_return (exit_item x n eb)
  | _ => false end.

(** The source suffix includes any instructions erased by allocation.
    We recover it from the same aligned group as the guard, rather
    than inferring a source position from the line number alone. *)
Lemma group_after os md x l n eb k op idx dst p sig argv size cells need results tmp lab tail jump :
  SelectDriver.site os md x l (start os x) ->
  lf_at (lc_frame l) = Exec lab (Let tmp F CheckFunction [Tmp p] :: RawCall (binding_of (context x) dst) (Tmp tmp) argv :: tail) jump ->
  SelectDriver.action x = Instruction n eb k op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  exists b pre g post, nth_error (fn_blocks (fn x)) n = Some b /\
    nth_error (allocated_blocks (lowered x)) n = Some eb /\
    aligned (lowered x) b eb (pre ++ g :: post) /\ flat_map chosen pre = firstn k (eb_insts eb) /\
    chosen g = [op] /\ lab = b_label b /\ jump = b_jump b /\
    tail = flat_map SelectLayout.source post ++ residual b (pre ++ g :: post) /\ real_head tail.
Proof.
  intros (X & _ & Listed & Match) Point Act Dec Ok.
  unfold SelectDriver.matches in Match. rewrite Act,Point in Match. destruct Match as [[_ At]|[Resume _]].
  2: { exact (False_rect _ (Nat.lt_irrefl _ (proj1 (resume_bound os md _ _ Resume)))). }
  destruct At as (b & pre & g & post & B & E & Align & Prefix & Pick & Src & _).
  unfold SelectFamilies.fam_dynamic_for,SelectDynamicForm.admits in Ok. rewrite Act,Dec,B in Ok.
  apply andb_true_iff in Ok as [_ Ok]. destruct (slot _ _) as [aux|]; [|discriminate].
  destruct (Abi.call_signature _ _) as [actual'|]; [|discriminate]. rewrite !andb_true_iff in Ok.
  destruct Ok as [[[[[[[[[[[[[[_ _] _] _] _] _] Source] _] _] _] _] _] _] _] _].
  destruct (SelectFastForm.source_spec _ _ _ _ _ Source) as (q & rest & Tail & _ & _ & Real).
  destruct (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as [Form _]. subst op.
  destruct (SelectFastWindow.fast_source _ _ _ _ _ _ _ _ _ _ _ _ _ Align Prefix Pick eq_refl Real Tail)
    as (lead & Group & Skip & Rest).
  rewrite Group,<- app_assoc in Src. cbn [app] in Src. rewrite <- Rest in Src.
  injection Src as Label Body Jump. subst lab jump.
  assert (Head : real_head (Let tmp F CheckFunction [Tmp p] :: RawCall (binding_of (context x) dst) (Tmp tmp) argv :: tail)) by exact I.
  rewrite Body in Head. apply SelectDirect.no_prefix in Head; [subst lead|exact Skip].
  cbn [app] in Body. injection Body as _ _ Body. subst tail.
  exists b,pre,g,post. split; [exact B|]. split; [exact E|]. split; [exact Align|].
  split; [exact Prefix|]. split; [exact Pick|]. split; [reflexivity|]. split; [reflexivity|]. now split.
Qed.

Lemma site_after os md x l n eb k op idx dst p sig argv size cells need results tmp lab tail jump :
  SelectDriver.site os md x l (start os x) ->
  lf_at (lc_frame l) = Exec lab (Let tmp F CheckFunction [Tmp p] :: RawCall (binding_of (context x) dst) (Tmp tmp) argv :: tail) jump ->
  SelectDriver.action x = Instruction n eb k op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> check x = true ->
  let y := exit_item x n eb in
  SelectFamilies.fam_return y = true /\ finish os x = start os y /\ In y (items md) /\
  forall z, lf_fn (lc_frame z) = fn x -> lf_at (lc_frame z) = Exec lab tail jump ->
    SelectDriver.site os md y z (finish os x).
Proof.
  intros Site Point Act Dec Ok Test y.
  destruct (group_after os md x l n eb k op idx dst p sig argv size cells need results tmp lab tail jump
    Site Point Act Dec Ok) as (b & pre & g & post & B & E & Align & Prefix & Pick & Label & Jump & Rest & _).
  subst lab jump. destruct Site as (X & _ & Listed & _).
  unfold check in Test. rewrite Act,andb_true_iff,Nat.eqb_eq in Test. destruct Test as [Last Ret].
  assert (Ops : eb_insts eb = flat_map chosen (pre ++ [g]) ++ flat_map chosen post).
  { rewrite <- flat_map_app,<- app_assoc. exact (proj1 (proj2 (proj2 (proj2 Align)))). }
  assert (Zero : flat_map chosen post = []).
  { pose proof (f_equal (@length _) Ops) as Len. rewrite length_app,flat_map_app,length_app,Prefix,length_firstn in Len.
    cbn [flat_map] in Len. rewrite Pick in Len. cbn [app length] in Len. apply length_zero_iff_nil. lia. }
  rewrite Zero,app_nil_r in Ops.
  assert (Start : finish os x = start os y).
  { unfold finish,start,emitted,y,exit_item. rewrite Act. cbn [action index fn lowered context].
    rewrite Ops at 2. rewrite flat_map_app,Prefix,flat_map_app,length_app. cbn [flat_map]. rewrite Pick,app_nil_r.
    cbn [flat_map]. rewrite app_nil_r. lia. }
  destruct (item_facts md x X) as (At & Plain & Plan & Ctx & _).
  assert (Y : In y (items md)).
  { apply item_origin. exists (index x),(fn x),(lowered x),(context x).
    split; [exact At|]. split; [exact Plain|]. split; [exact Plan|]. split; [exact Ctx|]. right.
    apply in_app_iff. right. apply numbered_in. exists n,eb. split; [exact E|].
    apply in_app_iff. right. apply in_app_iff. right. now left. }
  split; [exact Ret|]. split; [exact Start|]. split; [exact Y|]. intros z Fn Pt.
  split; [exact Y|]. split; [exact Fn|]. split; [exact Listed|]. unfold SelectDriver.matches. rewrite Pt.
  split; [exact Start|]. exists b,(pre ++ [g]),post. rewrite <- app_assoc.
  split; [exact B|]. split; [exact E|]. split; [exact Align|]. split; [exact (eq_sym Ops)|].
  split; [exact Zero|]. now rewrite Rest.
Qed.

(** The copy changes the store, so we use only the function and source
    point of the resumed frame. A single-file run stays on every line
    of the return by construction. *)
Theorem continues extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a)
    c st locals lab body jump m fuel x n eb k op idx dst p sig argv size cells need results addr tmp tail xs :
  let f := fn x in let l := cursor f st locals [] lab body jump m fuel in
  let q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs in
  let lower := cursor f (ServiceGuard.checked_store st q) locals [] lab (code q :: tail) jump m fuel in
  SelectDriver.site os md x l (start os x) -> body = Let tmp F CheckFunction [Tmp p] :: code q :: tail ->
  SelectDriver.action x = Instruction n eb k op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> check x = true ->
  stays_on route (emitted (exit_item x n eb)) ->
  ServiceBack.continues extra svc L w md os a ge route c lower (continuation lower q) (call_machine c)
    (finish os x) (fun z j _ => ServiceScalar.path extra svc L w md os a ge route c 0
      (fun next i => exists y, SelectFamilies.fam_return y = true /\ SelectDriver.site os md y next i /\
        stays_on route (emitted y)) z j).
Proof.
  intros f l q lower Site Body Act Dec Family Test Stay.
  destruct (site_after os md x l n eb k op idx dst p sig argv size cells need results tmp lab tail jump
    Site ltac:(unfold l; rewrite Body; reflexivity) Act Dec Family Test) as (Ret & Start & Member & Next).
  split; [exists (exit_item x n eb); now split|].
  intros ev out t next _ _ _ _ _ _ _. exists (exit_item x n eb).
  split; [exact Ret|]. split; [apply Next; reflexivity|exact Stay].
Qed.

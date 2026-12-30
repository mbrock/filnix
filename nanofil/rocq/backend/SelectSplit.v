(** Both unsigned conversions branch at the signed limit. The short
    path converts directly. The other path adjusts the operand and
    jumps over the short path. Neither path changes the located state
    until the compiler writes the result to its home. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Amd64Labels Located Gimso SelectRep SelectFile SelectFragment
  SelectRoutes SelectSpill.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition split_code prefix jump small large direct done :=
  prefix ++ ins0 jump [sym small] :: (large ++ ins0 "jmp" [sym done] :: label small ::
    (direct ++ [label done])).

Section Paths.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig)
  (route : routing a) (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop).
Context {result : FileCall.exit_contract}.
Let run := run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

Lemma straight pc lines u post :
  let last := pc + List.length lines in
  placed_at code pc lines -> (forall j, pc < j < last -> cut j = false) ->
  stays_on route lines -> trace a c lo l lines u post -> (forall v, post v -> run (cut last) l last v) ->
  run (match lines with [] => cut pc | _ => false end) l pc u.
Proof.
  revert pc u. induction lines as [|[| |op suf args|] tail IH]; intros pc u last Here Open Stay Run End; try contradiction.
  - unfold last in End. cbn [List.length] in End. rewrite Nat.add_0_r in End. now apply End.
  - destruct (placed_cons _ _ _ _ Here) as [At Next]. destruct Run as [Safe Step].
    eapply routed_line; [exact At|apply Stay; now left|exact Safe|]. intro h. destruct (Step h pc) as (v & Eq & More).
    rewrite Eq. exists l. split; [apply rt_refl|].
    assert (Size : last = S pc + List.length tail) by (unfold last; cbn [List.length]; lia).
    replace (cut (S pc)) with (match tail with [] => cut (S pc) | _ => false end).
    + rewrite Size in End. refine (IH _ _ Next _ _ More End); [intros; apply Open; lia|intros line H; apply Stay; now right].
    + destruct tail; [reflexivity|]. symmetry. apply Open. cbn [List.length] in Size. lia.
Qed.

Lemma split_run pc u prefix jump small large direct done cc mid post :
  let lines := split_code prefix jump small large direct done in let last := pc + List.length lines in
  unique_labels code = true -> placed_at code pc lines -> (forall j, pc < j < last -> cut j = false) ->
  prefix <> [] -> direct <> [] -> large <> [] ->
  jump <> "call" -> stays_on route prefix -> stays_on route large -> stays_on route direct ->
  file_decode code (ins0 jump [sym small]) = Some (Basic (Jump (Some cc) small)) ->
  (forall h j v, file_step a h j (ins0 jump [sym small]) v = option_map (fun n => (Go n,v))
    (resume_pc code (S j) (if condition_holds cc (flags v) then Some small else None))) ->
  trace a c lo l prefix u mid ->
  (forall v, mid v -> if condition_holds cc (flags v) then trace a c lo l direct v post
                      else trace a c lo l large v post) ->
  (forall v, post v -> run (cut last) l last v) -> run false l pc u.
Proof.
  intros lines last Unique Here Open P D G NotCall HeadStay BigStay ShortStay Decode Branch Pre Arms End.
  unfold lines,split_code in Here. destruct (placed_split _ _ _ _ Here) as [Start Rest].
  set (b := pc + List.length prefix) in *.
  destruct (placed_cons _ _ _ _ Rest) as [Test After]. destruct (placed_split _ _ _ _ After) as [Big Rest2].
  set (j := S b + List.length large) in *.
  destruct (placed_cons _ _ _ _ Rest2) as [Jump Rest3]. destruct (placed_cons _ _ _ _ Rest3) as [Small Rest4].
  destruct (placed_split _ _ _ _ Rest4) as [Short Rest5]. set (k := S (S j) + List.length direct) in *.
  destruct (placed_cons _ _ _ _ Rest5) as [Done _].
  assert (Size : last = S k) by (unfold last,lines,split_code,k,j,b; rewrite length_app; cbn [List.length];
    rewrite length_app; cbn [List.length]; rewrite length_app; cbn [List.length]; lia).
  assert (Before : pc < b) by (unfold b; destruct prefix; [contradiction|cbn; lia]).
  assert (Exit : forall v, post v -> run (cut k) l k v).
  { intros v V. rewrite Open by lia. eapply routed_skip; [exact Done|]. rewrite Size in End. now apply End. }
  pose proof (straight pc prefix u mid Start ltac:(intros; apply Open; lia) HeadStay Pre) as Head.
  fold b in Head. rewrite Open in Head by lia. replace false with (match prefix with [] => cut pc | _ => false end)
    by (destruct prefix; contradiction || reflexivity). apply Head. intros v V. specialize (Arms v V).
  eapply routed_line; [exact Test|now apply ordinary_here| |].
  - eexists. split; [exact Decode|]. intros p n r E. rewrite file_attempted_basic in E. discriminate.
  - intro h. unfold ins0 in Branch. rewrite Branch. destruct (condition_holds _ _); unfold resume_pc.
    + rewrite (local_target _ _ _ Unique Small). exists l. split; [apply rt_refl|]. rewrite Open by lia.
      pose proof (straight _ _ _ _ Short ltac:(intros; apply Open; lia) ShortStay Arms Exit) as Path.
      destruct direct; [contradiction|exact Path].
    + exists l. split; [apply rt_refl|]. rewrite Open by lia.
      pose proof (straight _ _ _ _ Big ltac:(intros; apply Open; lia) BigStay Arms) as Path.
      fold j in Path. destruct large; [contradiction|]. apply Path. intros t T. rewrite Open by lia.
      eapply routed_line; [exact Jump|apply ordinary_here; discriminate| |].
      * exists (Basic (Amd64AuditDecode.Jump None done)). split; [reflexivity|]. intros p n r E. rewrite file_attempted_basic in E. discriminate.
      * intro h'. assert (Step : file_step a h' j (ins0 "jmp" [sym done]) t = Some (Go (S k),t)).
        { change (option_map (fun n => (Go n,t)) (label_pc code done) = Some (Go (S k),t)).
          now rewrite (local_target _ _ _ Unique Done). }
        unfold ins0 in Step. rewrite Step. exists l. split; [apply rt_refl|]. rewrite Size in End. now apply End.
Qed.
End Paths.

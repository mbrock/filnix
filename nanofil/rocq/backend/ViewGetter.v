(** A successful call reads both cache words. Neither a cold pair nor
    a partially published pair explains this return. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics Term.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  Amd64AuditRegisters Amd64AuditTransfer SelectFunctionGet FunctionImage ImageViews
  SelectImportedExample ViewFiles ViewHonest ViewReady ViewRun SelectCrossEdge.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** The same spelling selects different pairs, but each file also
    keeps the other pair under a name that its code never uses. *)
Example two_files : (forall i, compiles_to_amd64 (md i) (listing i) /\
    honest (w i) (ViewFiles.rt i) /\ ready (w i) (md i) (entry i) /\
    environment_of (md i) (ViewFiles.rt i) (ge i) /\ fresh i spare) /\
  rows src str = Some (Cache 816 2192,true) /\ rows dst spare = rows src str /\
  rows dst str = Some (Cache 832 2256,true) /\ rows src spare = rows dst str.
Proof.
  split; [|repeat split]. intro i. split; [apply compiled|]. split; [apply honest_views|].
  split; [apply hit_ready|]. split; [apply environment|]. apply reserve. now left.
Qed.

(** These clauses test the proposed data case alongside the function
    case. The image machine still runs the original [FunctionImage.step]. *)
Definition defines_data i n tag flag := exists lk a items fs,
  In (IData n lk a items) (SelectCrossEdge.program (files i)) /\
  EmitData.linkage_flags lk = Some (TAtom tag,fs) /\ flag = EmitData.has_readonly fs.
Definition function_binding w i j n b := let A := files i in let B := files j in
  outside_name (SelectCrossEdge.program A) n /\ function_ok (SelectCrossEdge.program B) n = true /\
  imported w n = true /\ function_lower w n = Some b /\
  symbol_address (rt B) (function_object_symbol (name_text n)) = Some (b-16).
Definition data_binding w i j n g := let A := files i in let B := files j in
  let b := payload_base g in value_only_import (SelectCrossEdge.program A) n /\ exists flag,
    defines_data j n "export" flag /\ imported_data w n = Some (g,flag) /\
    symbol_address (rt B) (".LpizlonatedGP_" ++ name_text n) = Some (address g) /\
    symbol_address (rt B) (data_object_symbol (name_text n)) = Some (b-16) /\
    Term.lookup n (ge_globals (env A)) = Some (mkPtr b (Amd64Checks.object_cap (global_id b) flag)).
Inductive getter_request (w : world) i j n u : (machine -> Prop) -> Prop :=
| getter_pair_request b : (function_binding w i j n b \/
    exists g, data_binding w i j n g /\ SelectRuntime.published u g /\ b = payload_base g) ->
    getter_request w i j n u (fun t => mapped t = mapped u /\
      (forall x, ~ (limit u - stack_slack <= x < stack u) -> bytes t x = bytes u x) /\
      kept_regs u t caller_saved /\ reg64_at t RAX = b /\ reg64_at t RDX = b).

Definition explains_get D u receive := exists n l,
  getter_route files locate src dst 153 n /\ nth_error (listing src) 22 = Some l /\
  helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] /\
  getter_request (active_world V src D) src dst n u receive.
Lemma zero_excludes D u receive : word_at u 16 = 0 \/ word_at u 24 = 0 -> ~ explains_get D u receive.
Proof.
  intros Zero (n & l & _ & _ & _ & Request). destruct Request as [b [(_ & _ & Bad & _)|(g & ([Copy _] & flag & _ & Cache & _) & (_ & _ & A & B) & _)]]; [discriminate|].
  destruct (copied src n Copy) as [_ ->]. change (Some (SelectRuntime.Cache 16 64,false) = Some (g,flag)) in Cache.
  injection Cache as <- <-. change (word_at u 16 = 64) in A. change (word_at u 24 = 64) in B. lia.
Qed.
Lemma binding D : data_binding (active_world V src D) src dst key (Cache 16 64).
Proof.
  split.
  - split; [|repeat split]. exists address_of_g. eexists. eexists. split; [now left|]. split; [now left|now left].
  - exists false. split.
    + exists LExport,16,[Zero 16]. eexists. split; [right; right; now left|]. split; reflexivity.
    + split; [reflexivity|]. vm_compute. easy.
Qed.
Lemma post : mapped after = mapped before /\
  (forall x, ~ (limit before - stack_slack <= x < stack before) -> bytes after x = bytes before x) /\
  kept_regs before after caller_saved /\ reg64_at after RAX = 64 /\ reg64_at after RDX = 64.
Proof.
  destruct facts as (Sp & _ & _ & _ & _ & _ & Limit). unfold after,last,tested,pair,pushed.
  revert Sp Limit. generalize before. intros u Sp Limit. split; [reflexivity|]. split.
  - intros x Away. unfold stack,stack_slack in Away. rewrite Sp,Limit in Away.
    change (write_at S64 (bytes u) 131336 50184 x = bytes u x). apply write_bytes_outside. cbn. lia.
  - split; [|split; reflexivity]. intros r Not. destruct r; try reflexivity; try (rewrite Sp; reflexivity);
      exfalso; apply Not; unfold caller_saved; simpl; auto 12.
Qed.
Theorem crossed : reached [] src 22 before /\ reached events src 23 after /\
  exists receive, explains_get empty_frame before receive /\ receive after.
Proof.
  split; [exact start|]. split; [exact path|]. eexists. split.
  - exists key,(Ins "call" None [OPlt (LSym getter)]). split.
    + split; [discriminate|]. split; [vm_compute; reflexivity|]. exists (ViewFiles.addr dst 153). vm_compute. easy.
    + split; [exact (proj1 (crosses before))|]. split; [reflexivity|]. apply getter_pair_request with (b:=64).
      right. exists (Cache 16 64). split; [apply binding|]. split; [exact (proj1 (proj2 (proj2 facts)))|reflexivity].
  - exact post.
Qed.

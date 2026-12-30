(** A warm [[getter]] needs both words to hold the payload address.
    If either word is zero, only the cold path can explain the call. *)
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

(** The call at line 22 enters the provider at line 153. Its request
    must explain both words that the provider reads there. *)
Definition explains_get D c u receive := exists n l,
  getter_route files locate src dst 153 n /\ nth_error (listing src) 22 = Some l /\
  helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] /\
  FunctionImage.getter_request files (active_world V src D) c src dst n l u receive.
Lemma zero_is_cold D c u receive : word_at u 16 = 0 \/ word_at u 24 = 0 -> explains_get D c u receive ->
  exists l K ro, receive = cold_result files (active_world V src D) src c l K ro u (Cache 16 64) false.
Proof.
  intros Zero (n & l & _ & _ & _ & Request).
  destruct Request as [b [(_ & _ & Bad & _)|(g & ([Copy _] & flag & _ & Cache & _) & (_ & _ & A & B) & _)]|
    loc K ro arr g flag _ _ [[Copy _] _] Cache _ _ _ _ _]; [discriminate| |];
    destruct (copied src n Copy) as [_ ->]; change (Some (SelectRuntime.Cache 16 64,false) = Some (g,flag)) in Cache;
    injection Cache as <- <-.
  - change (word_at u 16 = 64) in A. change (word_at u 24 = 64) in B. lia.
  - now exists loc,K,ro.
Qed.
Lemma binding D : data_binding files (active_world V src D) src dst key (Cache 16 64).
Proof.
  split.
  - split; [|repeat split]. exists address_of_g. eexists. eexists. split; [now left|]. split; [now left|now left].
  - exists false. split.
    + exists LExport,16,[Zero 16]. eexists. split; [right; right; now left|]. split; reflexivity.
    + split; [reflexivity|]. vm_compute. easy.
Qed.
Lemma provider D : provider_row files (active_world V src D) (at_file V dst) src dst key.
Proof.
  intros g flag _ Row. change (Some (Cache 16 64,false) = Some (g,flag)) in Row.
  injection Row as <- <-. split; reflexivity.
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
  exists receive, explains_get empty_frame (entry src) before receive /\ receive after.
Proof.
  split; [exact start|]. split; [exact path|]. eexists. split.
  - exists key,(Ins "call" None [OPlt (LSym getter)]). split.
    + split; [discriminate|]. split; [vm_compute; reflexivity|]. exists (ViewFiles.addr dst 153). vm_compute. easy.
    + split; [exact (proj1 (crosses before))|]. split; [reflexivity|]. apply getter_pair_request with (b:=64).
      right. exists (Cache 16 64). split; [apply binding|]. split; [exact (proj1 (proj2 (proj2 facts)))|reflexivity].
  - exact post.
Qed.

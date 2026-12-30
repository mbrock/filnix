(** The caller gets the address from the other file's instructions.
    The library summary plays no part in this execution. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge
  Amd64AuditRegisters Amd64AuditTransfer SelectFunctionGet FunctionImage ImageViews SelectImportedExample ViewFiles ViewReady.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition index j x := find (fun p => addr j p =? x) (seq 0 (List.length (listing j))).
Definition layout j : addresses (rt j) (listing j).
Proof.
  refine (exact_addresses _ _ (addr j) (index j) _ _ (fun _ => None) _ _).
  - intros i Bound. assert (All : forallb (fun k => (0 <=? addr j k) && (addr j k <? size_modulus S64))
      (seq 0 (List.length (listing j))) = true) by (both j; vm_compute; reflexivity).
    apply forallb_forall with (x:=i) in All; [now rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in All|rewrite in_seq; lia].
  - intros x i. split.
    + intro E. apply find_some in E. rewrite in_seq,Z.eqb_eq in E. intuition lia.
    + intros [Bound <-]. assert (All : forallb (fun p => match index j (addr j p) with
        | Some k => Nat.eqb k p | None => false end) (seq 0 (List.length (listing j))) = true) by (both j; vm_compute; reflexivity).
      apply forallb_forall with (x:=i) in All; [|rewrite in_seq; lia].
      destruct (index _ _) as [k|]; [apply Nat.eqb_eq in All; now subst|discriminate].
  - discriminate.
  - intros name i At. cbn [rt symbol_address]. unfold symbols. now rewrite At.
Defined.
Definition files i := File (md i) (listing i) (rt i) (layout i) (ge i) (fun _ => None).
Definition locate x := match index src x with
  | Some p => Some (src,p) | None => option_map (fun p => (dst,p)) (index dst x) end.
Definition reloc i := symbol_address (rt i).
Lemma crosses u : nth_error (listing src) 22 = Some (Ins "call" None [OPlt (LSym getter)]) /\
  foreign files locate reloc src (Ins "call" None [OPlt (LSym getter)]) u = Some (dst,153%nat).
Proof. vm_compute. easy. Qed.
Definition quiet : havoc := fun _ => false.
Fixpoint run (fuel : nat) log i p u := match fuel with
  | O => Some (log,i,p,u)
  | S n => match nth_error (listing i) p with
    | Some (Label (LSym _)) => run n log i (S p) u
    | Some (Ins op suf args) => match step files locate reloc i p quiet (Ins op suf args) u with
      | Some (next j q change,v) => run n (match change with Some e => e::log | None => log end) j q v
      | _ => None end
    | _ => None end end.
Definition reached := reaches files locate reloc src (entry src).
Lemma follows n log i p u out j q v : reached log i p u -> run n log i p u = Some (out,j,q,v) -> reached out j q v.
Proof.
  revert log i p u. induction n as [|n IH]; intros log i p u Run; cbn [run].
  - intros [= <- <- <- <-]. exact Run.
  - destruct (nth_error _ _) as [[name|fixed|op suf args|dir]|] eqn:At; try discriminate.
    + destruct name; try discriminate. eapply IH. eapply skip; [exact Run|exact At].
    + destruct (step _ _ _ _ _ _ _ _) as [[[k r change|why] t]|] eqn:Step; try discriminate.
      eapply IH. eapply FunctionImage.execute; [exact Run|exact At|exact Step].
Qed.
Definition before := match run 17 [] src 5 state with Some (_,_,_,u) => u | _ => cold end.
From Backend Require Amd64GetterCache.
Definition pushed := set_reg S64 RSP 131336 (set_bytes (write_at S64 (bytes before) 131336 50184) before).
Definition pair := Amd64GetterCache.cache_pair 64 pushed.
Definition tested := Amd64GetterCache.cache_test 64 pair quiet.
Definition last := Amd64GetterCache.cache_test 64 tested quiet.
Definition after := set_reg S64 RSP 131344 last.
Definition events := [back dst src 23 after; into src 22 before dst 153].
Lemma advance n log i p u j q ch v out k r t :
  (match nth_error (listing i) p with Some (Ins op suf args) =>
    step files locate reloc i p quiet (Ins op suf args) u | _ => None end) = Some (next j q ch,v) ->
  run n (match ch with Some e => e::log | None => log end) j q v = Some (out,k,r,t) ->
  run (S n) log i p u = Some (out,k,r,t).
Proof. cbn [run]. destruct (nth_error _ _) as [[| |op suf args|]|]; try discriminate. now intros ->. Qed.
Lemma facts : get_reg S64 RSP before = 131344 /\ accessible S64 131336 before = true /\
  published before (Cache 16 64) /\ published pushed (Cache 16 64) /\
  accessible S64 131336 last = true /\ read_at S64 (bytes last) 131336 = 50184 /\ limit before = 131072.
Proof. vm_compute. easy. Qed.
Lemma start : reached [] src 22 before.
Proof.
  { assert (T : match run 17 [] src 5 state with Some ([],i,p,_) => i = src /\ p = 22%nat | _ => False end) by (vm_compute; easy).
    unfold before. destruct (run 17 [] src 5 state) as [[[[[|e es] i] p] u]|] eqn:R; try contradiction.
    destruct T as [-> ->]. eapply follows; [|exact R]. apply begin_at. reflexivity. }
Qed.
Lemma path : reached events src 23 after.
Proof.
  eapply (follows 8 _ _ _ _ _ _ _ _ start).
  pose proof facts as H. unfold events, after, last, tested, pair, pushed in *.
  generalize dependent before. intros u H.
  set (pushed := set_reg S64 RSP 131336 (set_bytes (write_at S64 (bytes u) 131336 50184) u)) in *.
  set (pair := Amd64GetterCache.cache_pair 64 pushed) in *.
  set (tested := Amd64GetterCache.cache_test 64 pair quiet) in *.
  set (last := Amd64GetterCache.cache_test 64 tested quiet) in *.
  set (after := set_reg S64 RSP 131344 last) in *.
  rename u into before.
  destruct H as (Sp & M & Warm & (A & B & X & Y) & Page & Return & Limit).
  eapply advance with (j:=dst) (q:=153%nat) (ch:=Some (into src 22 before dst 153)) (v:=pushed).
  { change (match enter_local (layout src) 22 153 before with Some (Go _,v) => Some (next dst 153 (Some (into src 22 before dst 153)),v) | _ => None end = Some (next dst 153 (Some (into src 22 before dst 153)),pushed)).
    unfold enter_local. rewrite Sp. change (wrap S64 (131344-8)) with 131336. rewrite M. reflexivity. }
  eapply advance with (j:=dst) (q:=154%nat) (ch:=None) (v:=set_reg S64 RAX 64 pushed).
  { let l := eval vm_compute in (nth_error (listing dst) 153) in change (nth_error (listing dst) 153) with l.
    cbn beta iota. unfold step.
    match goal with |- context [file_step ?a ?h ?p ?l ?u] => change (file_step a h p l u) with
      (Amd64File.extra_step (layout dst) quiet 153 (LoadLinked ".LpizlonatedGP_g" 0 RAX) pushed) end.
    unfold Amd64File.extra_step. change (linked_word (rt dst) ".LpizlonatedGP_g" 0) with (Some 16). cbn beta iota zeta.
    change (accessible S64 16 pushed = true) in A. change (read_at S64 (bytes pushed) 16 = 64) in X. rewrite A,X. reflexivity. }
  eapply advance with (j:=dst) (q:=155%nat) (ch:=None) (v:=pair).
  { let l := eval vm_compute in (nth_error (listing dst) 154) in change (nth_error (listing dst) 154) with l.
    cbn beta iota. unfold step.
    match goal with |- context [file_step ?a ?h ?p ?l ?u] => change (file_step a h p l u) with
      (Amd64File.extra_step (layout dst) quiet 154 (LoadLinked ".LpizlonatedGP_g" 8 RDX) (set_reg S64 RAX 64 pushed)) end.
    unfold Amd64File.extra_step. change (linked_word (rt dst) ".LpizlonatedGP_g" 8) with (Some 24). cbn beta iota zeta.
    change (accessible S64 24 (set_reg S64 RAX 64 pushed) = true) in B.
    change (read_at S64 (bytes (set_reg S64 RAX 64 pushed)) 24 = 64) in Y. rewrite B,Y. reflexivity. }
  eapply advance with (j:=dst) (q:=156%nat) (ch:=None) (v:=tested); [reflexivity|].
  eapply advance with (j:=dst) (q:=157%nat) (ch:=None) (v:=tested); [reflexivity|].
  eapply advance with (j:=dst) (q:=158%nat) (ch:=None) (v:=last); [reflexivity|].
  eapply advance with (j:=dst) (q:=159%nat) (ch:=None) (v:=last); [reflexivity|].
  eapply advance with (j:=src) (q:=23%nat) (ch:=Some (back dst src 23 after)) (v:=after); [|reflexivity].
  change (step files locate reloc dst 159 quiet (Ins "ret" None []) last = Some (next src 23 (Some (back dst src 23 after)),after)).
  unfold step. change (foreign files locate reloc dst (Ins "ret" None []) last) with (@None (Fin.t 2 * nat)).
  cbn [routed_line outside_call file_step local_call helper_form extra_decode is_ret procedure_step].
  change (get_reg S64 RSP last) with 131336. rewrite Page,Return. reflexivity.
Qed.

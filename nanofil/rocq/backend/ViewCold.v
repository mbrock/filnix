(** The caller gets the address from the other file's instructions.
    This example shows one execution with concrete runtime helpers.
    We have yet to prove [honest] for a runtime whose start helper
    takes the lock and whose end helper releases it. We also have yet
    to prove [links_at] for a pair of files with a cold crossing.
    A caller that receives its arguments in a packet has no proof
    for a cache miss under this contract. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge
  Amd64AuditRegisters Amd64AuditTransfer SelectFunctionGet FunctionImage ImageViews SelectImportedExample ViewFiles ViewReady.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require ImageCold Amd64GetterCold.
Definition start v := set_reg S64 RAX 1 (set_bytes (write_at S64 (bytes v) (top v+8) (reg64_at v RSI)) v).
Definition finish v := set_bytes (write_at S64 (write_at S64 (bytes v) 16 64) 24 64) v.
Definition rt i := mkLinkage (symbols i) (fun name v =>
  if String.eqb name Amd64GetterCold.begin_name then
    if (reg64_at v RDI =? 128) && (reg64_at v RDX =? 16) && (reg64_at v RCX =? 48) &&
       (word_at v 16 =? 0) && (word_at v 24 =? 0) then Some (start v) else None
  else if String.eqb name Amd64GetterCold.end_name && (reg64_at v RDI =? 128)
       then Some (finish v) else call_helper (ViewFiles.rt i) name v) (helper_stop (ViewFiles.rt i)).
Definition origin := mkFunctionCall (call_label (entry src)) (fn src) [] memory cold.
Definition index j x := find (fun p => addr j p =? x) (seq 0 (List.length (listing j))).
Definition layout j : addresses (rt j) (listing j).
Proof.
  refine (Build_addresses _ _ (addr j) (index j) _ _ (fun _ => None) _ _).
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
Definition reached := reaches files locate reloc src origin.
Lemma follows n log i p u out j q v : reached log i p u -> run n log i p u = Some (out,j,q,v) -> reached out j q v.
Proof.
  revert log i p u. induction n as [|n IH]; intros log i p u Run; cbn [run].
  - intros [= <- <- <- <-]. exact Run.
  - destruct (nth_error _ _) as [[name|fixed|op suf args|dir]|] eqn:At; try discriminate.
    + destruct name; try discriminate. eapply IH. eapply skip; [exact Run|exact At].
    + destruct (step _ _ _ _ _ _ _ _) as [[[k r change|why] t]|] eqn:Step; try discriminate.
      eapply IH. eapply FunctionImage.execute; [exact Run|exact At|exact Step].
Qed.

Definition before := match run 17 [] src 5 cold with Some (_,_,_,u) => u | _ => cold end.
Definition after := match run 19 [] src 22 before with Some (_,_,_,u) => u | _ => cold end.
Definition events := match run 19 [] src 22 before with Some (log,_,_,_) => log | _ => [] end.
Definition itinerary log := match log with
  | [back a b p _; into x r _ y q] => a = dst /\ b = src /\ p = 23%nat /\
      x = src /\ r = 22%nat /\ y = dst /\ q = 153%nat
  | _ => False end.
Lemma arrived : reached [] src 22 before.
Proof.
  assert (T : match run 17 [] src 5 cold with Some ([],i,p,_) => i = src /\ p = 22%nat | _ => False end) by (vm_compute; easy).
  unfold before. destruct (run 17 [] src 5 cold) as [[[[[|e es] i] p] u]|] eqn:R; try contradiction.
  destruct T as [-> ->]. eapply follows; [|exact R]. apply begin_at. reflexivity.
Qed.
Example crossed : reached [] src 22 before /\ cache_pair before (Cache 16 64) 0 /\
  reached events src 23 after /\ itinerary events /\ published after (Cache 16 64) /\
  reg64_at after RAX = 64 /\ reg64_at after RDX = 64 /\ stack after = stack before /\
  word_at after (top before + 8) = reg64_at before RSI.
Proof.
  split; [exact arrived|]. split; [vm_compute; easy|]. split.
  - assert (T : match run 19 [] src 22 before with Some (_,i,p,_) => i = src /\ p = 23%nat | _ => False end) by (vm_compute; easy).
    unfold events,after. destruct (run 19 [] src 22 before) as [[[[log i] p] u]|] eqn:R; try contradiction.
    destruct T as [-> ->]. exact (follows _ _ _ _ _ _ _ _ _ arrived R).
  - vm_compute. easy.
Qed.

Example accepted : FunctionImage.no_relocations files dst key false.
Proof. exists LExport,16,[Zero 16],[]. split; [right; right; now left|]. repeat split. Qed.

Definition relocated := [IData key LExport 16 [Sym key 0]].
Example refused : forall other, SelectCrossEdge.program (other dst) = relocated -> ~ FunctionImage.no_relocations other dst key false.
Proof.
  intros other Program (lk & a & items & fs & InData & _ & _ & Empty).
  rewrite Program in InData. destruct InData as [E|[]]. injection E as L A I. subst. discriminate.
Qed.

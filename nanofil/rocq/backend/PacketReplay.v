(** The processor may leave flags undefined. We replay the instructions
    with a choice of flags at each step and check the addresses they touch. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  SelectStack SelectMap SelectFramedSafety FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime
  PacketPlacement PacketSpace PacketLinks PacketFirst PacketStates PacketFacts PacketScan.
From Backend Require PacketRoot SelectLibrary SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import PacketTrace.
Fixpoint execute_n (n : nat) (hs : list havoc) : Fin.t 2 * nat * machine := match n with
  | O => (src,5%nat,input)
  | S k => let '(i,p,u) := execute_n k (tl hs) in
    match nth_error (code (pair i)) p with
    | Some (Label (LSym _)) => (i,S p,u)
    | Some (Ins _ _ _ as l) => match step pair locate relocate i p (hd quiet hs) l u with
      | Some (next j q _,v) => (j,q,v)
      | _ => (i,p,u) end
    | _ => (i,p,u) end end.
Definition permits (inside : bool) i (a len : Z) (r0 : rights) :=
  let rd := match r0 with Read => true | Write => false end in
  let sp := if inside then 132056 else 132424 in
  ((98304 <=? a) && (a+len <=? sp + (if rd then 8 else 0))) ||
  ((128 <=? a) && (a+len <=? 152) && (rd || ((a =? 144) && (len =? 8)))) ||
  ((len =? 8) && (256 <=? a) && (a <? 768) && (a mod 8 =? 0)) ||
  (rd && (len =? 8) && (if Fin.eq_dec i src then (a =? 41048) || (a =? 41032) || (a =? 41056) else a =? 41472)) ||
  (inside && rd && (len =? 8) && ((a =? 8) || (a =? 16) || (a =? 24) || (a =? 32) || (a =? 40))).
Definition state n hs := snd (execute_n n hs).
Definition before hs := state 154 hs.
Definition pushed hs := push_address (before hs) k.
Definition answer hs := state 244 hs.
Definition get_in hs := state 94 hs.
Definition get_out hs := state 98 hs.
Lemma saved_in hs : forallb (block_ok (before hs)) (seq 0 168) = true.
Proof. vm_compute; reflexivity. Qed.
Lemma saved_out hs : forallb (block_ok (answer hs)) (seq 0 168) = true.
Proof. vm_compute; reflexivity. Qed.

(** The C function [struct pp pass_pp(struct pp a) { return a; }]
    returns two pointers. We run its optimized IR through the allocated
    emitter and execute the fast entry through the return instruction.
    The second [[lower]] arrives on the stack, unlike the first. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Procedure Amd64SetjmpRestore Amd64Compiled Amd64AuditWorld Amd64AuditInterface Amd64AuditCompiler
  Amd64StaticUsesLines SelectTerms SelectRep SelectFootprint SelectBuffer.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition pair := ir_fn{ "export" "pass_pp"(P %"v0", P %"v1") -> (RTuple [P;P]) {
  @"start": => (JRets [Tmp (TAtom "v0"); Tmp (TAtom "v1")]) } }.
Definition md := [IFunc pair].
Definition lookup f := if name_eqb f (TAtom "first") then Some 4096 else
  if name_eqb f (TAtom "second") then Some 6144 else None.
Definition args := [WPtr (mkPtr 4133 (Fn (TAtom "first"))); WPtr (mkPtr 6201 (Fn (TAtom "second")))].
Definition memory := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None).
Definition cells := fold_left (fun m (p : Z * Z) => write_at S64 m (fst p) (snd p))
  [(4080,4096);(4088,4096+131*2^48);(6128,6144);(6136,6144+131*2^48);
   (8192,45056);(60008,5000);(60016,6144);(60032,1)] (fun _ => 0).
Definition regs r := match r with RSP => 60008 | RBP => 60320 | RDI => 60032 | RSI => 8192
  | RCX => 4133 | R8 => 4096 | R9 => 6201 | _ => 0 end.
Definition start := mkMachine regs (fun _ => false) cells (fun _ => true).
Definition request := mkFunctionCall "pizlonatedFIP12865_pass_pp" pair args memory start.
Definition retained := plain (fun _ => False).
Definition ro (_ : oid) := false.
Definition lent_bytes x := 60032 <= x < 60072.

Lemma permission : loan lent_bytes request 4.
Proof.
  constructor; [reflexivity|vm_compute; easy| |exact (fun _ H => H)].
  intros x B. split; [reflexivity|].
  change (60008 + 8 <= x < 60032 + 8 + 8*4) in B.
  change (~ (45056 - 32768 <= x < 60008 + 8 \/ 8192 <= x < 8192 + 24 \/ 8192 + 128 <= x < 8192 + 640)). lia.
Qed.

Theorem admitted : admit lookup lent_bytes md request 4 retained ro.
Proof.
  split; [vm_compute; reflexivity|]. split; [now left|]. split; [reflexivity|].
  split; [exact permission|]. split; [intros t _ _ v _ _; constructor; intros; contradiction|].
  split.
  { constructor; [exists 4096|constructor; [exists 6144|constructor]].
    all: split; [reflexivity|split; [vm_compute; repeat split; easy|intros y Range]];
      change (~ (45056 - 32768 <= y < 60008 + 8 \/ 8192 <= y < 8192 + 24 \/ 8192 + 128 <= y < 8192 + 640) /\
        ~ 60032 <= y < 60032 + 8 + 8*4); lia. }
  split; [repeat constructor|].
  eexists _,_,(fun r => match r with R8 => Fn (TAtom "first") | _ => CNone end).
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split.
  - constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|].
    intros r I. change (In r [R8]) in I. destruct I as [<-|[]]. right. exists (TAtom "first"). now split.
  - split; [vm_compute; easy|]. split.
    + split; [vm_compute; easy|]. split; [left; vm_compute; easy|]. reflexivity.
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [right; exists (TAtom "second"); now split|exact I].
Qed.

Definition run := match force_pieces (module_code_allocated md) with
  | Some os => run_procedure quiet_runtime no_havoc (call_label request) (output_lines os) start
  | None => None end.

Lemma observations : match run with
  | Some (Returned target,v,_) =>
    mapped v = (fun _ => true) /\ read_at S8 (bytes v) 60032 = 0 /\
    read_at S64 (bytes v) 60040 = 4133 /\ read_at S64 (bytes v) 60048 = 4096 /\
    read_at S64 (bytes v) 60056 = 6201 /\ read_at S64 (bytes v) 60064 = 6144 /\
    function_header v 4096 /\ function_header v 6144 /\
    target = 5000 /\ stack v = 60016 /\ get_reg S64 RBP v = 60320 /\
    map (fun r => get_reg S64 (Amd64AllocatedHome.home_register r) v) callee_saved_hregs = [0;0;0;0;0] /\
    read_at S64 (bytes v) 8208 = 0
  | _ => False end.
Proof. vm_compute. repeat split; easy. Qed.

Example returns_both : match run with
  | Some (Returned target,v,_) => reply lookup retained ro memory request 4 target v (Rets args)
  | _ => False end.
Proof.
  pose proof observations as H. destruct run as [[[why v] tr]|]; [destruct why|]; try contradiction.
  destruct H as (Map & Flag & X & A & Y & B & F & G & Pc & Sp & Bp & Saves & Link).
  split; [constructor; intros; contradiction|]. split; [intros; now rewrite Map|].
  split; [exact Flag|]. split.
  - split; [reflexivity|]. split.
    + split; [exact X|]. change (read_at S64 (bytes v) (base request + 8 + 8) = 4096) in A.
      rewrite A. split; [right; left; exists (TAtom "first"); now split|reflexivity].
    + split; [exact Y|]. change (read_at S64 (bytes v) (base request + 24 + 8) = 6144) in B.
      rewrite B. split; [right; left; exists (TAtom "second"); now split|reflexivity].
  - split; [exact Pc|]. split; [exact Sp|]. split; [exact Bp|]. split; [|exact Link].
    cbn [map callee_saved_hregs] in Saves. injection Saves as E1 E2 E3 E4 E5.
    intros r I. destruct I as [<-|[<-|[<-|[<-|[<-|[]]]]]];
      [exact E1|exact E2|exact E3|exact E4|exact E5].
Qed.

(** A caller that grants one byte too few cannot admit this call.
    A different valid function header cannot stand in for either lower. *)
Example short_loan : ~ admit lookup (fun x => 60032 <= x < 60071) md request 4 retained ro.
Proof.
  intros (_ & _ & _ & Loan & _).
  pose proof (granted _ _ _ Loan 60071 ltac:(vm_compute; easy)) as H. vm_compute in H. easy.
Qed.

Example wrong_lower : match run with
  | Some (Returned target,v,_) =>
    ~ reply lookup retained ro memory request 4 target v
      (Rets [WPtr (mkPtr 4133 (Fn (TAtom "first"))); WPtr (mkPtr 6201 (Fn (TAtom "first")))])
  | _ => False end.
Proof.
  pose proof observations as H. destruct run as [[[why v] tr]|]; [destruct why|]; try contradiction.
  destruct H as (_ & _ & _ & _ & _ & B & _).
  intros (_ & _ & _ & (_ & _ & _ & _ & Name) & _).
  change (Some 4096 = Some (read_at S64 (bytes v) 60064)) in Name. rewrite B in Name. discriminate.
Qed.

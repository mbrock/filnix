(** A recursive call can reach a function with locals even in a file
    with a single definition. We exhibit the space its entry requires
    without assuming that the compiler accepts the recursive call. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditTable Amd64File Amd64Poll Amd64Compiled Amd64AuditCompiler Amd64AuditInterface
  Amd64AuditWorld SelectTerms SelectRep Gimso SelectRuntime SelectLocalSpace.
From Backend Require PlainHandles.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Module Spin.
Import IRNotation.
Definition spin := ir_fn{ "export" "spin"() -> RVoid {
  @"entry": alloca "cell" 8; call void $"spin" () => ret void
} }.
End Spin.
Import Spin.
Definition program := [IFunc spin].
Definition w := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => False)
  (fun _ _ => True) (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) arena_origins 2064
  (fun _ => None) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (2^47,2^47+65536).
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols program) spin) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition s := set_bytes (fun x => if (x =? 25616) || (x =? 29456) || (x =? 25640) || (x =? 29480) then 1 else bytes ArenaEntry.s x) ArenaEntry.s.
Definition c := mkFunctionCall (symbol spec) spin [] ArenaEntry.m s.
Lemma entry : ready w program c.
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i [E|[]] Found. injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|].
    exists spec, (Amd64AuditWorld.World s ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor.
      * vm_compute. easy.
      * reflexivity.
      * vm_compute. easy.
      * vm_compute. easy.
      * left. vm_compute. easy.
      * intros r Bad. contradiction.
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (SelectFootprint.plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [apply PlainHandles.empty_callers; reflexivity|].
      split; [intros n; exact I|].
      split; [intros n g flag; discriminate|]. split; [|split; [apply PlainHandles.empty_shadows|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]]].
      split.
      * intros fn [E|[]] which Kind. injection E as Eq. subst fn.
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
          [do 3 right; left; reflexivity| |do 4 right; left; reflexivity|];
          intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split.
      * split; [intros o info (key & [E|[E|[E|[E|[E|[]]]]]]); injection E as A B C; subst; vm_compute; easy|].
        intros x Meta. split; [reflexivity|]. pose proof (arena_meta _ Meta).
        change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia.
  - exact I.
  - intros n b x Bad. discriminate.
  - exact (initial_bytes _ _ _ arena_ready).
  - exact (initial_regions _ _ _ arena_ready).
  - reflexivity.
  - split; [intros n lk a items link flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[]]. destruct I as [Bad|[Bad|[]]]; discriminate.
  - intros n g sig (((f & b & d & [E|[]] & B & I) & _) & _). injection E as <-.
    destruct B as [<-|[]]. destruct I as [Bad|[Bad|[]]]; discriminate.
  - intros n ((g & b & d & args & [E|[]] & B & I) & F & _). injection E as <-.
    destruct B as [<-|[]]. destruct I as [Bad|[Bad|[]]]; [discriminate|]. injection Bad as A U V. subst. discriminate.
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[]]. destruct I as [Bad|[Bad|[]]]; discriminate.
  - intros. split; [exact I|reflexivity].
  - intros. split; [exact I|reflexivity].
  - intros. split; [exact I|reflexivity].
  - constructor; [| |intros; vm_compute; easy|unfold stable; intros; exact I]. all: intros _;
      split; [vm_compute; easy|]; split; [reflexivity|]; split; [vm_compute; easy|];
      split; [vm_compute; easy|]; intros x _ i r Bad; discriminate.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.
Example nested_entry : ready w program c /\ nested program /\ local_objects (call_function c) <> [] /\ local_requirements w program c.
Proof.
  split; [exact entry|]. split.
  - let bs := eval hnf in (fn_blocks spin) in match bs with ?b :: _ => exists spin,b,spin,CVoid,(@nil arg) end.
    do 4 (split; [vm_compute; intuition congruence|]). left. exists (fn_name spin). vm_compute. intuition congruence.
  - split; [discriminate|exact (initial_locals _ _ _ entry)].
Qed.

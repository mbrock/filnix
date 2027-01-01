(** The caller receives a function pointer and a wide integer. We place
    the function object and the caller's metadata in a concrete memory
    and check that the caller can start there. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks Gimso Amd64NativeHeap
  Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectFootprint SelectRuntime SelectTerms
  SelectContext SelectMap SelectFramedSafety SelectCrossMap SelectImport SelectCrossEdge FunctionImage.
From Backend Require SelectFreeLink ImageViews PlainHandles.
From Backend Require Import FastPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition origins := [(Some ("send","c"),16543,1024);(Some ("send","n"),16558,1280)].
Definition w := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True) (fun _ m => m_regions m = [])
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) origins 2064
  (fun n => if name_eqb n (fn_name narrow) then Some 4096 else None)
  (fun _ => False) (fun _ _ => False)
  (fun n => if name_eqb n (fn_name narrow) then Some (135,8197) else None)
  (fun n => name_eqb n (fn_name narrow)) [] empty_frame (0,0).
Definition V := @ImageViews.constant 2 w.
Definition spec : interface.
Proof. let value := eval vm_compute in (function_interface (module_symbols src) send) in
  lazymatch value with Some ?x => exact x end. Defined.
Lemma pin n lo : function_lower w n = Some lo -> lo = 4096.
Proof. cbn [w function_lower]. destruct (name_eqb _ _); congruence. Qed.
Lemma meta x : metadata w x -> 896 <= x < 16580.
Proof.
  intros [Free|[(o & info & (key & [E|[E|[]]]) & Range)|[(n & lo & Found & Range)|(b & Bad & _)]]]; try contradiction.
  - change (2064-16 <= x < 2064) in Free. lia.
  - injection E as H B C; subst; lia.
  - injection E as H B C; subst; lia.
  - rewrite (pin _ _ Found) in Range. unfold function_bytes in Range. lia.
Qed.
Lemma no_copy n : ~ copies_global src n.
Proof. intros (g & bl & d & [E|[]] & B & I). injection E as <-. destruct B as [<-|[]]. destruct I as [Bad|[Bad|[]]]; discriminate. Qed.
Lemma caller_ready : SelectRuntime.ready w src first.
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [repeat constructor|]].
    2: { intros g ix [E|[]] Found. injection E as <-. change (Some spec = Some ix) in Found.
      injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World input ArenaEntry.m (fun _ => false) (fun _ => Fn (fn_name narrow))).
    do 4 (split; [reflexivity|]).
    split; [|split; [reflexivity|split; [intros ix [Bad|[Bad|[Bad|[]]]]; discriminate|repeat split]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|].
      intros r [<-|[]]. right. exists (fn_name narrow). now split.
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [apply PlainHandles.empty_callers; reflexivity|].
      split.
      { unfold public_packet. cbn zeta. intro n. unfold paired in *.
        change (args_of (call_function first)) with ([(TAtom "x",Integer L (LocReg "r8"));(TAtom "fn",Pointer (LocReg "d") (LocReg "c"))]).
        change (bindings (call_function first) (call_arguments first)) with ([(TAtom "x",WInt wide);(TAtom "fn",WPtr (mkPtr 4096 (Fn (fn_name narrow))))]).
        cbn [Term.lookup]. destruct (name_eqb n (TAtom "x")); [reflexivity|].
        destruct (name_eqb n (TAtom "fn")); [|exact I]. split; [reflexivity|].
        exists 4096. split; [reflexivity|]. right. left. exists (fn_name narrow). vm_compute; repeat split; easy. }
      split; [intros n g flag; discriminate|]. split; [|split; [apply PlainHandles.empty_shadows|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]]].
      split.
      { intros f [E|[]] which Kind. injection E as Eq. subst f.
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
          [left; reflexivity| |right; left; reflexivity|];
          intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split. }
      split.
      * intros o info (key & [E|[E|[]]]); injection E as H B C; subst; vm_compute; easy.
      * intros x Meta. split; [reflexivity|]. change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)).
        pose proof (meta _ Meta). lia.
  - reflexivity.
  - intros n lo x Row Range. rewrite (pin _ _ Row) in Range.
    change (~ (98304 <= x < 131400+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). unfold function_bytes in Range. lia.
  - exact (initial_bytes _ _ _ arena_ready).
  - exact (initial_regions _ _ _ arena_ready).
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n [H _]. contradiction (no_copy n).
  - intros n g sig [[H _] _]. contradiction (no_copy n).
  - intros n ((g & bl & d & args & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[]]. destruct I as [Bad|[Bad|[]]]; discriminate.
  - intros n [H _]. contradiction (no_copy n).
  - intros. now split.
  - intros v t m K ro arr b obj a z value Region _ _ Found. rewrite Region in Found. discriminate.
  - intros v t m K ro arr b obj a ptr lw Region _ _ _ Found. rewrite Region in Found. discriminate.
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.

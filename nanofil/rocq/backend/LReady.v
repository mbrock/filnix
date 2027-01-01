(** The initial machine must represent both data objects before the
    first call. We check the published pointers and leave the high
    interval available for the worker's local. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks Gimso Amd64NativeHeap
  Amd64Machine Amd64Word Amd64Memory Amd64Procedure Amd64GetterCache SelectRep SelectFootprint SelectRuntime SelectTerms
  SelectHeap SelectCall SelectCrossEdge SelectLocalSpace InitialCaps LData LMachine LIR LRun.
From Backend Require PlainHandles.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
(** Each getter cache points to a different global object in the initial heap. *)
Definition caches n := if name_eqb n (TAtom "first_data") then Some (Cache 16 4096,false) else
  if name_eqb n (TAtom "second_data") then Some (Cache 48 8192,false) else None.
(** The root's world publishes the wrapper address and sets aside the high interval for locals. *)
Definition w := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  (fun v _ => accessible S32 32 v = true) (fun _ _ => released) (fun _ => (0,0)) caches root_origins 2064
  (fun n => if name_eqb n (fn_name wrapfn) then Some 24576 else None) (fun _ => False) (fun _ _ => False) (fun _ => None)
  (fun n => name_eqb n (fn_name wrapfn)) [] empty_frame (lo,hi).
(** The compiler supplies the calling convention against which we check the root's arguments. *)
Definition spec : interface.
Proof. let value := eval vm_compute in (function_interface (module_symbols ma) root) in
  lazymatch value with Some ?x => exact x end. Defined.
Ltac cache_cases E := cbn [w data_cache] in E; unfold caches in E; destruct (name_eqb _ _) in E;
  [|destruct (name_eqb _ _) in E; [|discriminate]]; injection E as <- <-.
(** Only the wrapper contributes a function address to the metadata check. *)
Lemma pin n b : function_lower w n = Some b -> b = 24576.
Proof. cbn [w function_lower]. destruct (name_eqb _ _); congruence. Qed.
(** Three intervals suffice to bound every byte of runtime metadata. *)
Lemma meta x : metadata w x -> 2048 <= x < 2064 \/ 200000 <= x < 300000 \/ 24560 <= x < 24576.
Proof.
  intros [Free|[(o & info & (key & [E|[E|[]]]) & Range)|[(n & b & Found & Range)|(? & BadOpaque & _)]]]; try contradiction.
  - exact (or_introl Free).
  - injection E as H B C; subst; lia.
  - injection E as H B C; subst; lia.
  - rewrite (pin _ _ Found) in Range. unfold function_bytes in Range. destruct Range as [R|[[u Bad] _]]; [auto|discriminate].
Qed.
(** Both global objects have disjoint machine storage and match their initial IR bytes. *)
Lemma heap : SelectHeap.heap m0 (fun _ => false) (arrays_of input) input.
Proof.
  constructor.
  2: { intros b r d other F G Ne. rows F; rows G; first [congruence|vm_compute; intuition discriminate]. }
  all: intros b r Found; rows Found.
  1: constructor; vm_compute; easy.
  1: constructor; vm_compute; easy.
  3: reflexivity.
  3: reflexivity.
  3: split; reflexivity.
  3: split; reflexivity.
  3: intros x [Bad _]; exfalso; apply Bad; vm_compute; reflexivity.
  3: intros x [Bad _]; exfalso; apply Bad; vm_compute; reflexivity.
  3: intros; vm_compute; reflexivity.
  3: intros; vm_compute; reflexivity.
  all: try reflexivity.
  all: intros x Range; cbn in Range; assert (X : exists i, 0 <= i < 8 /\ x = (if x <? 8192 then 4096 else 8192)+i)
    by (destruct (Z.ltb_spec x 8192); [exists (x-4096)|exists (x-8192)]; lia);
    destruct X as (t & Bound & Eq); destruct (Z.ltb_spec x 8192); try lia;
    subst x; assert (D : t=0 \/ t=1 \/ t=2 \/ t=3 \/ t=4 \/ t=5 \/ t=6 \/ t=7) by lia;
    destruct D as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; easy.
Qed.
(** Neither initial object needs an auxiliary array for stored pointers. *)
Lemma zero b r : object_region b (m_regions m0) = Some r -> arrays_of input b = 0.
Proof. intro F. rows F; vm_compute; reflexivity. Qed.
(** The runtime can use its reserved addresses without overwriting either object. *)
Lemma clear x : reserved input x -> outside m0 (arrays_of input) x.
Proof.
  intros X b r F. split; [|intros [Bad _]; exact (Bad (zero _ _ F))].
  change (32768 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768) in X. rows F; cbn; lia.
Qed.
(** The root takes both pointers as arguments and copies no global by name. *)
Lemma no_copy n : ~ copies_global ma n.
Proof. intros (g & bl & d & [E|[]] & B & I). injection E as <-. destruct B as [<-|[]]. destruct I as [Bad|[]]; discriminate. Qed.
(** Each argument register carries the [[capability]] of its own global object. *)
Definition auth r := match r with RCX => ptr_cap p | R9 => ptr_cap q | _ => CNone end.
(** The concrete heap, registers and stack meet the root's machine entry conditions. *)
Lemma ready : SelectRuntime.ready w ma first.
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [repeat constructor|]].
    2: { intros g ix [E|[]] Found. injection E as <-. change (Some spec = Some ix) in Found.
      injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World input m0 (fun _ => false) auth).
    do 4 (split; [reflexivity|]).
    split; [|split; [reflexivity|split; [intros ix [Bad|[Bad|[Bad|[Bad|[]]]]]; discriminate|repeat split]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|].
      intros r [<-|[<-|[]]]; left; [exact (RegionRoot m0 (fun _ => false) (global_id 4096) _ eq_refl)|exact (RegionRoot m0 (fun _ => false) (global_id 8192) _ eq_refl)].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => True)). split.
      { intros t Map Change. apply heap_on_all. apply (heap_outside _ _ _ _ _ heap Map).
        intros x Inside. eapply proj1. apply Change. intro X. apply Inside,clear.
        change (32768 <= x < 131400 \/ 144 <= x < 152 \/ 256 <= x < 768) in X.
        change (32768 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768). lia. }
      split; [intros x X b r _; apply clear; exact X|]. split.
      { apply no_frames; [vm_compute; reflexivity|]. apply PlainHandles.plain_roots. intros b r _ F. change (object_region b (m_regions m0) = Some r) in F. rows F.
        - apply (SelectRuntime.registered w _ _ _ _ (TAtom "first_data") (Cache 16 4096) false eq_refl). vm_compute. repeat split.
        - apply (SelectRuntime.registered w _ _ _ _ (TAtom "second_data") (Cache 48 8192) false eq_refl). vm_compute. repeat split. }
      split.
      { unfold public_packet. cbn zeta. intro n. unfold paired in *.
        change (args_of (call_function first)) with ([(TAtom "q",Pointer (LocReg "r8") (LocReg "r9"));(TAtom "p",Pointer (LocReg "d") (LocReg "c"))]).
        change (bindings (call_function first) (call_arguments first)) with ([(TAtom "q",WPtr q);(TAtom "p",WPtr p)]).
        cbn [Term.lookup]. destruct (name_eqb n (TAtom "q")); [|destruct (name_eqb n (TAtom "p")); [|exact I]];
          (split; [reflexivity|]); [exists 8192|exists 4096]; (split; [reflexivity|]); left; left; split.
        - exact (RegionRoot m0 (fun _ => false) (global_id 8192) _ eq_refl).
        - right. exists (global_id 8192). easy.
        - exact (RegionRoot m0 (fun _ => false) (global_id 4096) _ eq_refl).
        - right. exists (global_id 4096). easy. }
      split.
      { intros n g flag E. cache_cases E; (split; [reflexivity|]); (split; [reflexivity|]); intros _ _; vm_compute; repeat split; eexists; repeat split. }
      split.
      { split.
        - intros f [E|[]] which Kind. injection E as Eq. subst f.
          destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
            [left; reflexivity| |right; left; reflexivity|];
            intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; vm_compute; repeat split.
        - split; [intros o info (key & [E|[E|[]]]); injection E as H B C; subst; vm_compute; easy|].
          intros x Meta. split; [reflexivity|]. change (~ (32768 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768)).
          pose proof (meta _ Meta). lia. }
      split; [apply PlainHandles.plain_shadow; split; [intros lw b flag|split; intros lw n]; intros (d & r & a & _ & F & _ & NZ & _); exact (False_rect _ (NZ (zero _ _ F)))|].
      split; [|apply empty_registration]. intros x Word b r _ F. split.
      * assert (X : x < 4080 \/ 8200 <= x).
        { destruct Word as [R|Meta|Frame|n g flag Entry Range|g Bad|u b0 r0 a lw Change D Found P NZ].
          - change (32768 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768) in R. lia.
          - pose proof (meta _ Meta). lia.
          - destruct Frame as (p & o & _ & HighP & Range). change (131408 <= p) in HighP.
            destruct Range as [[Range|(ix & [Low _] & Range)]|(q & Aux & Range)]; try lia.
            pose proof (storage_floor _ 131408 p o q 131408 (Z.le_refl _) ltac:(lia) Aux) as Low.
            change (131408 <= q) in Low. lia.
          - cache_cases Entry; cbn [address] in Range; lia.
          - contradiction.
          - contradiction (NZ (zero _ _ Found)). }
        change (object_region b (m_regions m0) = Some r) in F. rows F; cbn; lia.
      * split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; exfalso; exact (Bad (zero _ _ F)).
  - reflexivity.
  - intros n b x Row Range. rewrite (pin _ _ Row) in Range.
    change (~ (32768 <= x < 131408+8*0 \/ 128 <= x < 152 \/ 256 <= x < 768)). unfold function_bytes in Range. lia.
  - intro x. change (0 <= m_bytes m0 x < 256). cbn [m0 m_bytes]. destruct (x =? 4096),(x =? 8192); lia.
  - split; intros b r F; change (object_region b (m_regions m0) = Some r) in F; rows F; vm_compute; easy.
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[]]; discriminate|].
    intros n g flag E x. cache_cases E; cbn [address];
      match goal with |- ?a <= x < ?b -> _ => change (a <= x < b -> ~ (32768 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768) /\
        ~ (32768 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768)); lia end.
  - intros n [H _]. contradiction (no_copy n).
  - intros n g sig [[H _] _]. contradiction (no_copy n).
  - intros n ((g & bl & d & args & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[]]. destruct I as [Eq|[]]. injection Eq as U V W. subst. split; [reflexivity|eexists; reflexivity].
  - intros n [H _]. contradiction (no_copy n).
  - intros v t m Mark Change. split; [|reflexivity]. change (accessible S32 32 v = true) in Mark.
    change (accessible S32 32 t = true). unfold accessible in *. rewrite all_mapped_spec in Mark |- *. intros ix I. cbn in I.
    rewrite (proj2 (Change (32+ix) ltac:(change (~ (32768 <= 32+ix < 131400 \/ 144 <= 32+ix < 152 \/ 256 <= 32+ix < 768)); lia))). now apply Mark.
  - intros v t m K ro arrays b r a z value Mark _ _ _ _ _ _ Map _. split; [|reflexivity].
    change (accessible S32 32 t = true). unfold accessible. rewrite Map. exact Mark.
  - intros v t m K ro arrays b r a z value Mark _ _ _ _ _ _ _ _ _ _ _ Map _. split; [|reflexivity].
    change (accessible S32 32 t = true). unfold accessible. rewrite Map. exact Mark.
  - apply flat_locals; [reflexivity|]. intros f [E|[]]. injection E as <-. reflexivity.
  - unfold inline_space,cc,cc_at,stack_slack. change (tls (call_machine first)) with 128. change (limit (call_machine first)) with 65536.
    split; [vm_compute; easy|]. intros x X. split; [reflexivity|lia].
  - apply empty_confined.
Qed.
(** All three files share the same nonempty global table, and every live object starts below the local reserve. *)
Theorem populated : SelectRuntime.ready w ma first /\ stable w /\ local_space w = (lo,hi) /\
  2^47 <= lo /\ room (lo,hi) m0 LIR.budget /\ sources_ok ga [WPtr p;WPtr q] m0 /\
  (forall i, ge_globals (SelectCrossEdge.env (files i)) = globals) /\ globals <> [] /\
  (forall i r, object_region i (m_regions m0) = Some r -> r_life r = Live -> Values.addr i < 2^47 /\ r_end r <= 2^47).
Proof.
  split; [exact ready|]. split; [intros v m t Mark _; exact Mark|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split; [exact space|]. split.
  - split; [intros z [<-|[<-|[]]]; eexists; now split|]. split; [intro x; exact I|].
    intros z [E|[E|[]]]; injection E as <-; eexists; split; [reflexivity|discriminate|reflexivity|discriminate].
  - split; [exact LMachine.shared|].
    split; [discriminate|]. intros i r F. rows F; vm_compute; easy.
Qed.

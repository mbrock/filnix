(** Only the copy path loads the thread pointer and calls the helper.
    The address and lower survive the guards in RAX and RCX. The
    helper expects them in RSI and RDX and takes zero as its last argument. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Runtime Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Amd64Checks Amd64Labels Located Gimso SelectRep SelectReturn SelectInv
  SelectRuntime SelectRetained SelectFile SelectRouting SelectMoves SelectSpill SelectDataFrame
  SelectDataExit SelectDataTest SelectDataDecision SelectDataCall.
From Backend Require SelectRoutes SelectPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition setup d := [ins "mov" "q" [reg "rax";reg "rsi"]; ins "mov" "q" [reg "rcx";reg "rdx"];
  ins "mov" "q" [mem (-d) "rbp"; reg "rdi"]; ins "xor" "l" [reg "ecx";reg "ecx"]].
Definition suffix empty done rc := [ins0 "call" [plt helper]; ins "mov" "q" [reg "rax";reg "rdx"];
  ins0 "jmp" [sym done]; label empty; ins "xor" "l" [reg "edx";reg "edx"]; label done] ++ ending rc.

Lemma argument v t x b : decide v x b = Copy -> bytes t = bytes v ->
  reg64_at t RSI = x -> reg64_at t RDX = b -> return_input t.
Proof.
  unfold decide,return_input,word_at. cbn zeta. intros Chosen B X L. rewrite B,X,L.
  destruct (x =? 0); [discriminate|]. destruct (b =? 0) eqn:N; [discriminate|].
  destruct (Z.land _ _ =? 0) eqn:F; [|discriminate]. destruct (x mod 8 =? 0) eqn:A; [|discriminate].
  destruct (x <? b) eqn:Lo; [discriminate|]. destruct (x <? read_at S64 (bytes v) (b-16)) eqn:Hi; [|discriminate].
  apply Z.eqb_neq in N. apply Z.eqb_eq in F,A. apply Z.ltb_ge in Lo. apply Z.ltb_lt in Hi. auto.
Qed.

Section Setup.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code}
  (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout) (cut : nat -> bool)
  (rep : function_call -> lconfig -> nat -> machine -> Prop) (w : world) (md : Syntax.module)
  (c : function_call) (l : lconfig) (rc : rctx) (K : SelectFootprint.tracked) (ro : oid -> bool) (arr : oid -> Z).
Let s := call_machine c.
Let m := lc_mem l.
Hypothesis Ready : ready w md c.

Lemma prepare u d x b : returning w md c l rc K ro arr u ->
  slot (rc_cx rc) KThread = Some d -> 8 <= d <= depth rc ->
  get_reg S64 RAX u = x -> get_reg S64 RCX u = b ->
  trace a c lo l (setup d) u (fun t => returning w md c l rc K ro arr t /\ bytes t = bytes u /\
    mapped t = mapped u /\ stack t = stack u /\ reg64_at t RSI = x /\ reg64_at t RDX = b /\ tls t = tls s).
Proof.
  intros State Slot D <- <-. pose proof (registers _ _ _ _ _ _ _ _ _ State) as (BP & _ & _ & _ & Words).
  set (v := set_reg S64 RSI (get_reg S64 RAX u) u).
  set (t := set_reg S64 RDX (get_reg S64 RCX u) v).
  destruct (read_saved a c lo l rc u (area _ _ _ _ _ _ _ _ _ State) t d "rdi" RDI (tls s) D eq_refl BP eq_refl
    (Words _ _ (or_intror (or_intror (or_introl (ex_intro _ d (conj Slot (conj eq_refl eq_refl))))))))
    as (op & suf & args & E & Safe & Step). injection E as <- <- <-.
  split.
  - exists (Basic (Ordinary (IMov S64 (SReg RAX) RSI))). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intros h pc. exists v. split; [reflexivity|]. split.
    + exists (Basic (Ordinary (IMov S64 (SReg RCX) RDX))). split; [reflexivity|].
      intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
    + intros h' pc'. exists t. split; [reflexivity|]. split; [exact Safe|].
      intros g j. exists (set_reg S64 RDI (tls s) t). split; [apply Step|]. split.
      * exists (Basic (Ordinary (IBinary BXor S32 (SReg RCX) RCX))). split; [reflexivity|].
        intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
      * intros f i. eexists. split; [reflexivity|]. cbn [trace]. split.
        -- eapply moved; [exact Ready|exact State|reflexivity|reflexivity|reflexivity|reflexivity|intros r; destruct r; reflexivity].
        -- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. unfold reg64_at,tls,get_reg,v,t.
           repeat split; (etransitivity; [apply wrap_wrap|apply wrap_wrap]).
Qed.

Theorem send pc u d x b obj empty done :
  returns_outside a c /\ services mode w md c -> fn_ret (call_function c) = RData ->
  (forall t xs, returning w md c l rc K ro arr t ->
    reports (function_lower w) result ge lo c l t K ro (RetData xs) (get_reg S64 RCX t)) ->
  compiles_to_amd64 md code -> honest w rt -> rc_framed rc = true -> objects_fit (m_regions m) ->
  returning w md c l rc K ro arr u -> scan w c u -> stack u mod 16 = 0 ->
  slot (rc_cx rc) KThread = Some d -> 8 <= d <= depth rc ->
  get_reg S64 RAX u = x -> get_reg S64 RCX u = addr b -> decide u x (addr b) = Copy ->
  K b -> object_region b (m_regions m) = Some obj -> r_life obj = Live -> addr b <= x < r_end obj -> x mod 8 = 0 ->
  lfinal ge lo l (RetData (data_words m x (Z.to_nat (Z.max 0 (r_end obj-x) / 8)))) ->
  guards a mode (OutsideStep:=OutsideStep) (result:=result) ge lo cut rep c l pc u (setup d ++ suffix empty done rc).
Proof.
  intros Out Sig Report Built H Framed Fit State Scan Align Slot D A C Chosen Member Found LiveObj Range Al Final Here Interior Reach.
  destruct (SelectRoutes.placed_split _ _ _ _ Here) as [Start Rest].
  cbn [setup suffix app List.length] in Interior.
  refine (SelectPair.run_trace_from_by a mode ge lo cut rep c l pc u (setup d) _ _
    (prepare u d x (addr b) State Slot D A C) Start _ _).
  - intros line [<-|[<-|[<-|[<-|[]]]]] v; apply ordinary_here; discriminate.
  - intros; apply Interior; change (List.length (setup d)) with 4%nat in *; lia.
  - intros t (New & B & Map & SP & X & L & Thread) Path.
    destruct (SelectRoutes.placed_cons _ _ _ _ Rest) as [Call R1].
    destruct (SelectRoutes.placed_cons _ _ _ _ R1) as [Move R2].
    destruct (SelectRoutes.placed_cons _ _ _ _ R2) as [Jump R3].
    destruct (SelectRoutes.placed_cons _ _ _ _ R3) as [_ R4].
    destruct (SelectRoutes.placed_cons _ _ _ _ R4) as [_ R5].
    destruct (SelectRoutes.placed_cons _ _ _ _ R5) as [Label End].
    destruct Built as (os & Build & Eq & Unique).
    refine (SelectDataCall.copy a mode ge lo cut rep w md c l rc K ro arr Ready Out Sig Report _ t b obj x done _
      (ex_intro _ os (conj Build (conj Eq Unique))) H Framed Fit New
      (same_scan _ _ _ _ _ _ B Map SP (pages _ _ _ _ _ _ _ _ _ State) Scan) (eq_trans (f_equal (fun z => z mod 16) SP) Align)
      Member Found LiveObj Range Al X L Thread (argument _ _ _ _ Chosen B X L) Final (Path Reach) Call Move Jump
      (SelectRoutes.local_target _ _ _ Unique Label) End _ _).
    + lia.
    + intros; apply Interior; change (List.length (setup d)) with 4%nat in *; lia.
Qed.
End Setup.

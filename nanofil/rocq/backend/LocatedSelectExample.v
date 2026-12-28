(** A function checks a pointer and reads one word through it.
    We relate each instruction in its fast entry to the located
    program and account for each memory operand, even on a fault. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64LoopGuard Amd64AuditWorld Amd64AuditCheck
  Amd64AuditDecode Amd64AuditEffect Amd64AuditInterface Amd64AuditSafety
  Amd64Compiled Amd64AuditCompiler Amd64WordPipeline
  Amd64WordFile Located LocatedAllocation Gimso.
From Backend Require Abi Regs Amd64Step Amd64CursorExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Module Source.
Import IRNotation.
Definition fetch :=
  ir_fn{ "export" "fetch"(P %"p") -> (RClass L) {
    @"entry":
      %"q" : A = (Check 0 8 Read 8) %"p";
      %"v" : L = (RawLoad LdL 0) %"q"
      => ret %"v"
  } }.
End Source.
Import Source.

Definition md := [IFunc fetch].
Definition sy := Abi.module_symbols md.
Definition lo := allocated_layout sy.
Definition pm := lo_place lo fetch.
Definition outputs := Eval vm_compute in
  match force_pieces (Regs.module_code_allocated md) with Some os => os | None => [] end.
Definition code := output_lines outputs.

Definition entry := "pizlonatedFIP1066_fetch".
Definition limits := CallBounds 72 [RCX].

Lemma validated : Validate.valid md = Some true.
Proof. vm_compute. reflexivity. Qed.

Lemma compiled : force_pieces (Regs.module_code_allocated md) = Some outputs.
Proof. vm_compute. reflexivity. Qed.

(** The compiler determines the frame size and the register that
    carries the [[capability]]. We check both against the interface
    that the whole-file theorem supplies. *)
Lemma audited : exists spec, bounds spec = limits /\ symbol spec = entry /\
    safe_entry sy fetch spec code.
Proof.
  assert (Words : word_file md) by (apply word_file_test_spec; vm_compute; reflexivity).
  destruct (word_file_safe _ validated Words) as (os & Built & Safe).
  rewrite compiled in Built. injection Built as <-.
  destruct (Safe fetch (or_introl eq_refl)) as (spec & Interface & Checked).
  assert (Shape : option_map (fun i => (bounds i, symbol i)) (function_interface sy fetch) =
                  Some (limits,entry)) by (vm_compute; reflexivity).
  unfold sy in Shape. rewrite Interface in Shape. injection Shape as Depth Name.
  exists spec. auto.
Qed.

(** The caller supplies any address bits in RDX. The audit world
    relates RCX to an object or a null capability and relates the
    object headers to the IR region map. Permission depends on these
    facts alone, so we need no assumption about payload contents. *)
Definition argument w := WPtr (mkPtr (root_word w RDX) (authority w RCX)).

Definition ready name f xs m s :=
  name = entry /\ f = fetch /\ exists w, well_placed limits w /\
    xs = [argument w] /\ m = objects w /\ s = initial w.

(** The code may save registers below the return address, update
    the thread's frame link and read the argument's object header.
    None of these permissions extends into the payload. *)
Definition owned (s : machine) (m : mem) (p n : Z) (r : rights) :=
  let sp0 := get_reg S64 RSP s in
  let tp := get_reg S64 RDI s in
  let base := get_reg S64 RCX s in
  (sp0 - stack_depth limits <= p /\ p + n <= sp0 + 8 /\ (r = Write -> p + n <= sp0)) \/
  (tp <= p /\ p + n <= tp + 24 /\ (r = Write -> p = tp + 16 /\ n = 8)) \/
  (r = Read /\ (exists obj, object_region base (m_regions m) = Some obj) /\
   base - 16 <= p /\ p + n <= base).

(** The prologue copies RDX to R10 and RCX to the slot at -24(%rbp).
    The located call starts with these homes already filled. *)
Definition homes w : store := fun h =>
  match h with
  | HReg Regs.HR10 => CWord (WInt (root_word w RDX))
  | HSlot 24 => CCap (authority w RCX)
  | _ => CWord (WInt 0)
  end.

Definition first w := mkFrame fetch [(TAtom "p",argument w)] [] None (Enter (TAtom "entry") None).
Definition start w := mkLConfig (placed (first w) (homes w)) [] (objects w) (-1).
Definition checking w :=
  let at_check := match fn_blocks fetch with
                  | b :: _ => Exec (b_label b) (b_insts b) (b_jump b)
                  | [] => fr_at (first w)
                  end in
  mkLConfig (mkLFrame fetch (homes w) [] None at_check) [] (objects w) (-2).

Lemma temps : pm_temps pm = [(TAtom "p",P); (TAtom "q",A); (TAtom "v",L)].
Proof. vm_compute. reflexivity. Qed.

Lemma pointer_home w : read_temp pm (homes w) (TAtom "p") P = Some (argument w).
Proof.
  assert (Addr : pm_home pm (TAtom "p") = HReg Regs.HR10) by (vm_compute; reflexivity).
  assert (Cap : pm_lower pm (TAtom "p") = HSlot 24) by (vm_compute; reflexivity).
  unfold read_temp. rewrite Addr, Cap. reflexivity.
Qed.

Lemma loaded_argument w : loaded pm (fr_env (first w)) (homes w).
Proof.
  unfold loaded. rewrite temps.
  intros n k x [Eq|[Eq|[Eq|[]]]] Value; injection Eq as <- <-;
    try discriminate Value. injection Value as <-. apply pointer_home.
Qed.

Lemma enter_check ge w : lreachable ge lo (start w) (checking w).
Proof.
  apply rt_step.
  eapply lstep_local with (s0 := homes w) (s1 := homes w) (s2 := homes w)
    (c' := config_of lo (checking w)); try apply loses_same; try reflexivity.
  - apply step_next. reflexivity.
  - split; [|intros; reflexivity]. intros n k InTemps [Defined|Changed].
    + contradiction.
    + exfalso. apply Changed. reflexivity.
Qed.

(** The audit can establish a stronger alignment than [access_through]
    asks for. Dropping that requirement preserves the bounds and rights. *)
Lemma byte_alignment m p c n r al :
  access_res m p c n r al = Some ok -> access_res m p c n r 1 = Some ok.
Proof.
  unfold access_res, cap_access_res. destruct c; try discriminate;
    destruct (object_region _ _) as [obj|]; try discriminate;
    destruct (_ && _)%bool; try discriminate;
    destruct r; cbn [readonly_access_res]; try discriminate;
    unfold aligned_res; now rewrite Z.mod_1_r.
Qed.

Lemma permitted w p n r : allowed limits w p n r ->
  owned (initial w) (objects w) p n r \/
  access_through (view pm (homes w)) (objects w)
    (next_uses (lf_at (lc_frame (checking w)))) p n r.
Proof.
  intros [Low High WriteOK|Low High WriteOK|root obj ReadOnly [<-|[]] Found Low High
         |root obj al [<-|[]] Found Low High Granted].
  - left. left. auto.
  - left. right. left. auto.
  - left. right. right. split; [exact ReadOnly|]. split; [now exists obj|auto].
  - right. exists (TAtom "p"), (root_word w RDX), (authority w RCX).
    split; [now left|]. split.
    + unfold view. rewrite temps. cbn [flat_map fst snd]. rewrite pointer_home. reflexivity.
    + exact (byte_alignment _ _ _ _ _ _ Granted).
Qed.

(** The selection rule quantifies over a fresh tick at every step.
    We can replay the prefix with any choices of undefined flags
    that agree through the last instruction already executed. *)
Lemma replay rt hs s n pc u : arrives rt hs entry code s n pc u ->
  forall hs', (forall k j, (k < n)%nat -> hs' k j = hs k j) ->
    arrives rt hs' entry code s n pc u.
Proof.
  intro Run. induction Run as [pc At|n pc u name Run IH At|
    n pc u op suffix args dst v next Run IH At Step Next]; intros hs' Agree.
  - now constructor.
  - eapply ArriveLabel; [now apply IH|exact At].
  - eapply ArriveNext; [apply IH; intros; apply Agree; lia|exact At| |exact Next].
    rewrite Agree by lia. exact Step.
Qed.

(** ## Matching the machine prefix

    The first push enters the IR block. The rest of the run stays
    at the fused [[check]], whose operand still names the pointer
    when the machine loads through it. This relation proves access
    safety without claiming that the return values agree. *)

Definition represents rt s l pc u :=
  exists w schedule n, well_placed limits w /\ s = initial w /\
    arrives rt schedule entry code s n pc u /\
    ((l = start w /\ pc = 5%nat /\ u = s) \/ l = checking w).

Section Selection.
Context (rt : linkage) (hs : nat -> nat -> havoc) (ge : genv).
Hypothesis honest : forall w, well_placed limits w -> poll_contract limits w rt.

Theorem fetch_selected : selected ready owned rt hs ge lo code.
Proof.
  refine {| sel_rep := represents rt |}.
  - intros name f xs m s pc (-> & -> & w & Layout & -> & -> & ->) Entry.
    exists (first w), (homes w), (-1). split; [reflexivity|]. split; [lia|].
    split; [apply loaded_argument|]. exists w, hs, 0%nat.
    split; [exact Layout|]. split; [reflexivity|]. split; [now constructor|].
    change (Some 5%nat = Some pc) in Entry. injection Entry as <-. left. auto.
  - intros s l pc u name (w & sched & n & Layout & Init & Run & Phase) At.
    exists w, sched, n. split; [exact Layout|]. split; [exact Init|].
    split; [eapply ArriveLabel; eassumption|].
    destruct Phase as [(_ & -> & _)|Here]; [discriminate At|now right].
  - intros s l tick pc u op suffix args dst v next
      (w & sched & n & Layout & Init & Run & Phase) At Step Next.
    exists (checking w). split.
    + destruct Phase as [(-> & _)| ->]; [apply enter_check|apply rt_refl].
    + set (sched' := fun k => if Nat.eqb k n then hs tick else sched k).
      exists w, sched', (S n). split; [exact Layout|]. split; [exact Init|].
      split; [|now right]. eapply ArriveNext with (dst := dst) (pc := pc) (u := u).
      * eapply replay; [exact Run|]. intros k j Earlier. unfold sched'.
        rewrite (proj2 (Nat.eqb_neq k n) ltac:(lia)). reflexivity.
      * exact At.
      * unfold sched'. now rewrite Nat.eqb_refl.
      * exact Next.
  - intros s l pc u op suffix args (w & sched & n & Layout & -> & Run & Phase) At.
    destruct Phase as [(-> & -> & ->)| ->].
    + change (Some (Ins "push" (Some "q") [OReg "rbp"]) = Some (Ins op suffix args)) in At.
      injection At as <- <- <-. exists Push. split; [reflexivity|].
      intros addr width need Touch. injection Touch as <- <- <-. left. left.
      pose proof (stack_extent _ _ Layout) as Range. pose proof (stack_top _ _ Layout) as Top.
      change (8 <= 72 <= sp w) in Range.
      unfold Amd64Step.effective_address. cbn [Amd64Step.address_base Amd64Step.address_displacement
        stack_depth limits]. fold (sp w). rewrite wrap_small; lia.
    + destruct audited as (spec & Depth & Name & Safe).
      unfold safe_entry in Safe. rewrite Depth, Name in Safe.
      destruct (proj2 (Safe w rt sched Layout (honest w Layout) n pc u Run) _ _ _ At)
        as (o & Decode & Before & _).
      exists o. split; [exact Decode|]. intros addr width need Touch.
      exact (permitted _ _ _ _ (proj1 (Before _ _ _ Touch))).
Defined.

Corollary fetch_authorized xs m s tick pc u op suffix args :
  allocation_sound md lo -> ge_module ge = md -> ready entry fetch xs m s ->
  arrives rt hs entry code s tick pc u -> nth_error code pc = Some (Ins op suffix args) ->
  exists fr fuel c, call_frame fetch xs = Some fr /\
    reachable ge (mkConfig fr [] m fuel) c /\
    exists o, audit_decode (Ins op suffix args) = Some o /\
      forall addr n need, touches o = Operand addr n need ->
        let p := Amd64Step.effective_address addr u in
        owned s (c_mem c) p n need \/
        access_through (fr_env (c_frame c)) (c_mem c) (next_uses (fr_at (c_frame c))) p n need.
Proof.
  intros Sound Module. exact (attempts_authorized ready owned rt hs ge lo code fetch_selected
    md entry fetch xs m s tick pc u op suffix args Sound Module (or_introl eq_refl)).
Qed.
End Selection.

(** The caller from [Amd64CursorExamples] reaches the payload load.
    The eight bytes at 8192 require the argument's capability. *)
Import Amd64CursorExamples.
Example payload_attempt :
  ready entry fetch [WPtr (mkPtr 8192 (Obj 8192))] (objects cursor_world) cursor_machine /\
  ~ owned cursor_machine (objects cursor_world) 8192 8 Read /\
  nth_error code 27 = Some (Ins "mov" (Some "q") [OMem (LInt 0) "rax"; OReg "r10"]) /\
  exists u, arrives no_helpers (fun _ _ _ => false) entry code cursor_machine 21 27 u /\
    Amd64Step.effective_address (Amd64Step.mkAddress RAX 0) u = 8192.
Proof.
  split.
  - split; [reflexivity|]. split; [reflexivity|]. exists cursor_world.
    split; [apply cursor_layout; lia|]. repeat split.
  - split.
    + unfold owned. cbv zeta. intros [(_ & Upper & _)|[(_ & Upper & _)|(_ & _ & _ & Upper)]];
        vm_compute in Upper; contradiction.
    + split; [reflexivity|].
      set (tr := observe_at 24 no_helpers (fun _ _ _ => false) code 0 5 cursor_machine).
      exists (at_event cursor_machine tr 21). split; [|vm_compute; reflexivity].
      assert (Seen : option_map fst (nth_error tr 21) = Some 27) by (vm_compute; reflexivity).
      destruct (nth_error tr 21) as [[pc out]|] eqn:At; [|discriminate].
      injection Seen as ->. eapply visit_arrives; [|exact At].
      exists 5%nat. split; [reflexivity|apply observe_at_path].
Qed.

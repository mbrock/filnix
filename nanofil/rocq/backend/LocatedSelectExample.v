(** A function checks a pointer and reads one word through it.
    We relate each instruction in its fast entry to the located
    program and account for each memory operand, even on a fault.
    When the processor stops, the IR returns the word in RDX or
    traps on the same pointer. Both paths preserve the heap. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64LoopGuard Amd64AuditWorld Amd64AuditCheck
  Amd64AuditDecode Amd64AuditEffect Amd64AuditInterface Amd64AuditSafety
  Amd64Compiled Amd64AuditCompiler Amd64WordPipeline Amd64Memory Amd64NativeHeap
  Amd64Checks Amd64Guarded Amd64ProcedureFlow Amd64AuditGuardArrival Amd64AuditDecodeProof
  Amd64WordFile Located LocatedAllocation Gimso.
From Backend Require Abi Regs Amd64Step Amd64CursorExamples Amd64HalfReachExamples Amd64AuditExamples.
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
    object headers to the IR region map. To identify the value the
    processor reads, we also need agreement on the payload bytes. *)
Definition argument w := WPtr (mkPtr (root_word w RDX) (authority w RCX)).

Definition payload (m : mem) (b : byte_map) :=
  forall base obj, object_region base (m_regions m) = Some obj ->
    forall x, base <= x < r_end obj -> b x = m_bytes m x /\ 0 <= m_bytes m x < 256.

(** The prologue pushes the old frame pointer and reserves 48 bytes.
    Its stack limit test must pass because the IR has no stack alarm. *)
Definition caller w := well_placed limits w /\ payload (objects w) (bytes (initial w)) /\
  read_at S64 (bytes (initial w)) (thread w) < sp w - 56.

Definition ready name f xs m s :=
  name = entry /\ f = fetch /\ exists w, caller w /\
    xs = [argument w] /\ m = objects w /\ s = initial w.

(** The fast entry clears the exception flag and returns an integer
    in RDX. The access reporter instead receives the offending address
    and lower bound in RDI and RSI. Neither path changes any object. *)
Definition result (why : procedure_exit) (v : machine) (o : outcome) (m : mem) :=
  payload m (bytes v) /\ (exists ro, represents_headers m ro v) /\
  match why, o with
  | Returned _, Ret (WInt x) => get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = x
  | AccessFailure, Semantics.Trap reason =>
      exists c ro, represents_headers m ro v /\ native_root m ro (get_reg S64 RSI v) c /\
        access_res m (get_reg S64 RDI v) c 8 Read 8 = Some (RTrap reason)
  | _, _ => False
  end.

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
Definition registers w x : store := fun h =>
  match h with
  | HReg Regs.HR10 => CWord (WInt x)
  | HSlot 24 => CCap (authority w RCX)
  | _ => CWord (argument w)
  end.

Definition homes w := registers w (root_word w RDX).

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

Lemma pointer_home w x : read_temp pm (registers w x) (TAtom "p") P =
    Some (WPtr (mkPtr x (authority w RCX))).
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
    + unfold view, homes. rewrite temps. cbn [flat_map fst snd]. rewrite pointer_home. reflexivity.
    + exact (byte_alignment _ _ _ _ _ _ Granted).
Qed.

(** ## Finishing the located call

    The [[check]] writes the argument to a ghost home. The load
    overwrites R10, so the dead pointer and the result now share
    the result's bits. The IR still reads the proof from its own home. *)

Definition bindings w x := [(TAtom "p", WPtr (mkPtr x (authority w RCX)));
  (TAtom "q", argument w); (TAtom "v", WInt x)].

Lemma value_home : pm_home pm (TAtom "v") = HReg Regs.HR10.
Proof. vm_compute. reflexivity. Qed.

Lemma contents w x : view pm (registers w x) = bindings w x.
Proof.
  assert (Ghost : pm_home pm (TAtom "q") = HGhost (TAtom "q") false) by (vm_compute; reflexivity).
  unfold view. rewrite temps. cbn [flat_map fst snd]. rewrite pointer_home.
  unfold read_temp. rewrite Ghost, value_home. reflexivity.
Qed.

Definition remaining_at n := Exec (TAtom "entry")
  (skipn n (flat_map b_insts (fn_blocks fetch))) (JRet (Tmp (TAtom "v"))).
Definition after w n x := mkLConfig (mkLFrame fetch (registers w x) [] None (remaining_at n))
  [] (objects w) (-2).
Definition next_config w n name value := mkConfig
  (mkFrame fetch (put name value (bindings w (root_word w RDX))) [] None (remaining_at n))
  [] (objects w) (-2).
Definition verdict w := access_res (objects w) (root_word w RDX) (authority w RCX) 8 Read 8.

Lemma zero_offset w : raw_address (root_word w RDX) 0 = root_word w RDX.
Proof. unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. apply get_reg_range. Qed.

Lemma check_step_ir ge w :
  step ge (config_of lo (checking w)) =
  match verdict w with
  | Some (RVal _) => Next (next_config w 1 (TAtom "q") (argument w))
  | Some (RTrap why) => Done (Semantics.Trap why)
  | Some (RUnchecked why) => Done (Unchecked why)
  | None => Stuck "instruction"
  end.
Proof.
  change (config_of lo (checking w)) with (mkConfig (mkFrame fetch (view pm (homes w))
    [] None (remaining_at 0)) [] (objects w) (-2)).
  unfold homes. rewrite contents. unfold verdict.
  cbn -[access_res raw_address root_word authority objects Z.modulo].
  rewrite zero_offset. destruct (access_res _ _ _ _ _ _) as [[[]|why|why]|]; reflexivity.
Qed.

Lemma checked_ir ge w : verdict w = Some ok ->
  lstep ge lo (checking w) (after w 1 (root_word w RDX)).
Proof.
  intro Pass. eapply lstep_local with (s0 := homes w) (s1 := homes w) (s2 := homes w)
    (c' := next_config w 1 (TAtom "q") (argument w)); try apply loses_same; try reflexivity.
  - apply step_next. change (step ge (config_of lo (checking w)) = Next (next_config w 1 (TAtom "q") (argument w))).
    now rewrite check_step_ir, Pass.
  - change (writes pm [TAtom "q"] (view pm (homes w))
      (put (TAtom "q") (argument w) (bindings w (root_word w RDX))) (homes w) (homes w)).
    unfold writes, homes. rewrite contents, temps. split; [|intros; reflexivity].
    intros n k [E|[E|[E|[]]]] [Def|Changed]; injection E as <- <-;
      try (exfalso; apply Changed; reflexivity); try (destruct Def as [Bad|[]]; discriminate Bad).
    assert (Ghost : pm_home pm (TAtom "q") = HGhost (TAtom "q") false) by (vm_compute; reflexivity).
    unfold read_temp. rewrite Ghost. reflexivity.
Qed.

Lemma load_ir ge w x : verdict w = Some ok -> load_bytes (objects w) (root_word w RDX) 8 = x ->
  lstep ge lo (after w 1 (root_word w RDX)) (after w 2 x).
Proof.
  intros Pass Value. pose proof (byte_alignment _ _ _ _ _ _ Pass) as Allowed.
  eapply lstep_local with (s0 := homes w) (s1 := homes w) (s2 := registers w x)
    (c' := next_config w 2 (TAtom "v") (WInt x)); try apply loses_same; try reflexivity.
  - apply step_next. change (step ge (mkConfig (mkFrame fetch (view pm (homes w)) [] None
      (remaining_at 1)) [] (objects w) (-2)) = Next (next_config w 2 (TAtom "v") (WInt x))).
    unfold homes. rewrite contents. cbn -[access_res raw_address load_bytes root_word authority objects Z.modulo].
    unfold Ops.int_load_res. rewrite zero_offset, Allowed. cbn -[load_bytes root_word objects].
    now rewrite Value.
  - change (writes pm [TAtom "v"] (view pm (homes w))
      (put (TAtom "v") (WInt x) (bindings w (root_word w RDX))) (homes w) (registers w x)).
    unfold writes, homes. rewrite contents, temps. split.
    + intros n k [E|[E|[E|[]]]] [Def|Changed]; injection E as <- <-;
        try (exfalso; apply Changed; reflexivity); try (destruct Def as [Bad|[]]; discriminate Bad);
        unfold read_temp; rewrite value_home; reflexivity.
    + intros h Other. assert (Different : h <> HReg Regs.HR10).
      { rewrite <- value_home. intro Eq. apply (Other (TAtom "v") L); simpl; auto.
        left. exact Eq. }
      destruct h as [r| |]; try reflexivity. destruct r; try reflexivity; contradiction.
Qed.

Lemma returned_ir ge w x : 0 <= x < size_modulus S64 ->
  lfinal ge lo (after w 2 x) (Ret (WInt x)).
Proof.
  intro Range. exists (registers w x). split; [apply loses_same|].
  change (step ge (mkConfig (mkFrame fetch (view pm (registers w x)) [] None (remaining_at 2))
    [] (objects w) (-2)) = Done (Ret (WInt x))).
  rewrite contents. change (Done (Ret (WInt (x mod 2^64))) = Done (Ret (WInt x))).
  now rewrite Z.mod_small by exact Range.
Qed.

(** ## Following a finite suffix

    We reason backwards from each possible stop. The relation below
    records exactly the labels and instructions of a suffix, allowing
    a fresh choice of undefined flags at every instruction. *)

Inductive finishes rt why v : nat -> machine -> Prop :=
| finish_here pc u h l : nth_error code pc = Some l ->
    procedure_step rt h l u = Some (Stop why,v) -> finishes rt why v pc u
| finish_next pc u h l dst t next : nth_error code pc = Some l ->
    procedure_step rt h l u = Some (Continue dst,t) -> next_pc code pc dst = Some next ->
    finishes rt why v next t -> finishes rt why v pc u.

Definition ensures rt (post : procedure_exit -> machine -> Prop) pc u :=
  forall why v, finishes rt why v pc u -> post why v.

Lemma one_line rt post pc u l : nth_error code pc = Some l ->
  (forall h, match procedure_step rt h l u with
     | Some (Stop why,v) => post why v
     | Some (Continue dst,t) => forall next, next_pc code pc dst = Some next -> ensures rt post next t
     | None => True
     end) -> ensures rt post pc u.
Proof.
  intros At H why v Run. inversion Run as [i s h line Here Go|i s h line dst t next Here Go Next Tail];
    subst; rewrite At in Here; injection Here as <-; specialize (H h); rewrite Go in H.
  - exact H.
  - exact (H _ Next _ _ Tail).
Qed.

(** A check either falls through or jumps to the reporter. The
    check runner's decision covers both destinations and every
    choice of flags, so we need no separate proof for each branch. *)
Lemma check_suffix rt post body pc u :
  placed_at code pc body -> Forall shared_line body ->
  (forall hs, exists dst t next, run_check hs body u = Some (dst,t) /\
    resume_pc code (pc + List.length body) dst = Some next /\ ensures rt post next t) ->
  ensures rt post pc u.
Proof.
  intros Here Lines. revert pc u Here. induction Lines as [|l body Shared Rest IH]; intros pc u Here Run.
  - destruct (Run (fun _ _ => false)) as (dst & t & next & Step & Next & Finish).
    injection Step as <- <-. rewrite Nat.add_0_r in Next. injection Next as <-. exact Finish.
  - destruct (placed_tail _ _ _ _ Here) as (At & Tail). apply (one_line _ _ _ _ _ At). intro h.
    destruct (check_step h l u) as [[[name|] t]|] eqn:Step.
    + rewrite (arrived_check_step rt _ _ _ _ _ Shared Step).
      destruct (Run (fun _ => h)) as (d & s & next & Go & Next & Finish).
      cbn [run_check] in Go. rewrite Step in Go. injection Go as <- <-.
      intros j Eq. change (label_pc code name = Some j) in Eq.
      change (label_pc code name = Some next) in Next. rewrite Next in Eq. now injection Eq as <-.
    + rewrite (arrived_check_step rt _ _ _ _ _ Shared Step). intros j Eq. injection Eq as <-.
      apply IH; [exact Tail|]. intro hs.
      destruct (Run (fun i => match i with O => h | S k => hs k end)) as (d & s & next & Go & Next & Finish).
      cbn [run_check] in Go. rewrite Step in Go. exists d,s,next. split; [exact Go|].
      cbn [List.length] in Next. rewrite Nat.add_succ_r in Next. now split.
    + destruct (Run (fun _ => h)) as (d & s & next & Go & _).
      cbn [run_check] in Go. rewrite Step in Go. discriminate.
Qed.

(** Each application reads the next instruction from the compiled
    listing and uses the decoder's proof of its machine semantics. *)
Local Ltac advance :=
  match goal with |- ensures ?rt ?post ?pc ?u =>
    let line := eval vm_compute in (nth_error code pc) in
    lazymatch line with Some ?l =>
      apply (one_line rt post pc u l eq_refl); let h := fresh "h" in intro h;
      lazymatch l with
      | Label _ => change (forall next, Some (S pc) = Some next -> ensures rt post next u)
      | _ => let op := eval vm_compute in (audit_decode l) in
        lazymatch op with Some ?o => rewrite (audit_decode_sound rt h l o u eq_refl) end;
        cbn [audit_step Amd64Step.step Amd64Step.source_value Amd64Step.binary_writes
          Amd64Step.binary_value compare_size compare_flags];
        try match goal with
        | |- context [if Amd64Step.accessible ?z ?a ?s then _ else _] =>
            destruct (Amd64Step.accessible z a s); [|exact I]
        | |- context [option_map _ (symbol_address _ ?name)] =>
            destruct (symbol_address rt name); [|exact I]; cbn [option_map]
        end
      end;
      try (let j := fresh "j" in let E := fresh "Eq" in intros j E; injection E as <-)
    end
  end.

Definition heap_intact w t := same_headers (objects w) (initial w) t /\
  payload (objects w) (bytes t).

Definition matches_stop w why v := heap_intact w v /\
  match why with
  | Returned _ => verdict w = Some ok /\ get_reg S64 RAX v = 0 /\
      get_reg S64 RDX v = read_at S64 (bytes v) (root_word w RDX)
  | AccessFailure => (exists reason, verdict w = Some (RTrap reason)) /\
      get_reg S64 RDI v = root_word w RDX /\ get_reg S64 RSI v = root_word w RCX
  | StackOverflow => False
  end.

Lemma good_path rt w u : heap_intact w u -> get_reg S64 RAX u = root_word w RDX ->
  verdict w = Some ok -> ensures rt (matches_stop w) 27 u.
Proof.
  intros Heap Addr Pass. do 5 advance. split; [exact Heap|]. split; [exact Pass|].
  split.
  - repeat rewrite get_set_reg_other by discriminate. rewrite get_reg_set_flags, get_64_set_32.
    rewrite Z.lxor_nilpotent. reflexivity.
  - repeat first [rewrite get_set_reg_other by discriminate | rewrite get_reg_set_flags |
      rewrite get_set_reg_same by easy | rewrite wrap_wrap].
    unfold Amd64Step.effective_address. cbn [Amd64Step.address_base Amd64Step.address_displacement].
    rewrite Addr, Z.add_0_r. unfold root_word, get_reg. rewrite wrap_wrap.
    rewrite wrap_small by apply read_at_range. reflexivity.
Qed.

(** The prologue and the failure reporter write only the frame and
    thread record. Their stores cannot change a header or payload. *)
Lemma outside_heap w u v : well_placed limits w -> heap_intact w u ->
  mapped v = mapped u ->
  (forall a, (a < sp w - 72 \/ sp w + 8 <= a) -> (a < thread w \/ thread w + 24 <= a) ->
    bytes v a = bytes u a) -> heap_intact w v.
Proof.
  intros Layout [[Map Head] Data] Same Away.
  assert (Eq : forall b obj, object_region b (m_regions (objects w)) = Some obj ->
    forall a, b - 16 <= a < Z.max b (r_end obj) -> bytes v a = bytes u a).
  { intros b obj Found a Range. pose proof (frames_apart _ _ Layout _ _ Found) as Frame.
    cbn [limits stack_depth] in Frame. pose proof (threads_apart _ _ Layout _ _ Found).
    apply Away; lia. }
  split.
  - split; [now rewrite Same|]. intros b obj Found a Range.
    rewrite (Eq _ _ Found a) by lia. exact (Head _ _ Found _ Range).
  - intros b obj Found a Range. rewrite (Eq _ _ Found a) by lia. exact (Data _ _ Found _ Range).
Qed.

Local Ltac simplify_regs :=
  cbn [bytes set_bytes set_flags set_reg]; unfold Amd64Step.effective_address;
  cbn [Amd64Step.address_base Amd64Step.address_displacement];
  repeat first [rewrite get_set_reg_other by discriminate | rewrite get_reg_set_flags |
    rewrite get_reg_set_bytes | rewrite get_set_reg_same by easy | rewrite wrap_wrap].

Local Ltac limits_of w Layout :=
  let Range := fresh "Range" in pose proof (stack_extent _ _ Layout) as Range;
  change (8 <= 72 <= sp w) in Range; pose proof (stack_top _ _ Layout);
  pose proof (thread_top _ _ Layout); pose proof (distinct_areas _ _ Layout) as Apart;
  cbn [stack_depth limits] in Apart;
  assert (Thread : 0 <= thread w < size_modulus S64) by apply get_reg_range.

Lemma bad_path rt w u : well_placed limits w -> heap_intact w u ->
  get_reg S64 RAX u = root_word w RDX -> get_reg S64 RCX u = root_word w RCX ->
  get_reg S64 RBP u = sp w - 8 -> read_at S64 (bytes u) (sp w - 16) = thread w ->
  (exists reason, verdict w = Some (RTrap reason)) -> ensures rt (matches_stop w) 37 u.
Proof.
  intros Layout Heap Addr Base Frame Saved Fail. limits_of w Layout. do 11 advance.
  split.
  - eapply outside_heap; [exact Layout|exact Heap|reflexivity|]. intros a Stack RecordArea.
    simplify_regs. rewrite Frame.
    replace (sp w - 8 + -8) with (sp w - 16) by lia.
    rewrite (wrap_small S64 (sp w - 16)) by lia. rewrite Saved.
    rewrite (wrap_small S64 _ Thread), (wrap_small S64 (thread w + 16)) by lia.
    unfold write_at.
    rewrite write_bytes_outside by (cbn; lia).
    rewrite (wrap_small S64 (sp w - 8 + -32)), (wrap_small S64 (sp w - 8 + -40)) by lia.
    repeat rewrite write_bytes_outside by (cbn; lia). reflexivity.
  - split; [exact Fail|]. split; simplify_regs; unfold root_word, get_reg in *;
      rewrite wrap_wrap; assumption.
Qed.

Definition cx := Amd64AuditExamples.named_context "fetch".

Lemma guard_path rt w u : well_placed limits w -> heap_intact w u ->
  get_reg S64 RAX u = root_word w RDX -> get_reg S64 RCX u = root_word w RCX ->
  get_reg S64 RBP u = sp w - 8 -> read_at S64 (bytes u) (sp w - 16) = thread w ->
  ensures rt (matches_stop w) 16 u.
Proof.
  intros Layout [Head Data] Addr Base Frame Saved.
  pose proof (headers_unchanged _ _ _ _ (entry_headers _ _ Layout) Head) as Headers.
  pose proof (entry_roots _ _ Layout RCX (or_introl eq_refl)) as Root.
  pose proof (headers_at_operand _ _ _ _ _ _ Headers Root eq_refl eq_refl Base) as Input.
  destruct (guard_decides cx u _ _ _ _ None 8 Read 8 ltac:(unfold supported_check; lia)
    Input Addr Base I) as (pass & Decision & Branch). fold (verdict w) in Decision.
  eapply check_suffix; [|apply (shared_guard cx None 8 Read 8)|].
  - exact (placed_in_piece (firstn 16 code) (guard_lines cx None 8 Read 8) (skipn 27 code)).
  - intro hs. destruct (Branch hs) as (t & Run & Bytes & Map & Reg).
    assert (Heap : heap_intact w t).
    { apply (outside_heap w u t Layout (conj Head Data) Map). intros. now rewrite Bytes. }
    assert (Keep : forall r, r <> RDX -> get_reg S64 r t = get_reg S64 r u).
    { intros r Ne. unfold get_reg. now rewrite Reg. }
    destruct (verdict w) as [[[]|reason|reason]|] eqn:Answer; try discriminate Decision;
      injection Decision as <-.
    + eexists _, t, 27%nat. split; [exact Run|]. split; [reflexivity|].
      apply good_path; try assumption. now rewrite Keep by discriminate.
    + eexists _, t, 37%nat. split; [exact Run|]. split; [reflexivity|].
      apply bad_path; try assumption; try (now rewrite Keep by discriminate).
      * now rewrite Bytes.
      * now exists reason.
Qed.

(** The stack comparison reads the limit after the push. Separation
    from the thread record lets us use the caller's original limit. *)
Lemma from_entry rt w : caller w -> ensures rt (matches_stop w) 5 (initial w).
Proof.
  intros [Layout [Data Limit]]. limits_of w Layout. do 5 advance.
  match goal with |- context [if ?c then _ else _] => assert (Safe : c = false) end.
  { unfold Amd64Step.condition_holds. erewrite flags_set_flags_defined by reflexivity.
    simplify_regs. fold (sp w) (thread w). rewrite Z.add_0_r.
    repeat rewrite wrap_small by lia. rewrite read_write_at_apart by (cbn; lia).
    rewrite (wrap_small S64 48), wrap_small by lia. apply negb_false_iff, Z.ltb_lt. lia. }
  rewrite Safe. clear Safe. intros j E. injection E as <-. do 6 advance.
  apply guard_path; [exact Layout| | | | |].
  - apply (outside_heap w (initial w)); [exact Layout| |reflexivity|].
    + split; [split; reflexivity|exact Data].
    + intros a Stack Area. simplify_regs. fold (sp w).
      rewrite (wrap_small S64 (sp w - 8)) by lia. unfold write_at.
      repeat rewrite wrap_small by lia. repeat rewrite write_bytes_outside by (cbn; lia). reflexivity.
  - simplify_regs. unfold root_word, get_reg. now rewrite wrap_wrap.
  - simplify_regs. fold (sp w). rewrite (wrap_small S64 (sp w - 8)) by lia.
    rewrite read_write_at_same. unfold root_word, get_reg. now repeat rewrite wrap_wrap.
  - simplify_regs. fold (sp w). now rewrite wrap_small by lia.
  - simplify_regs. fold (sp w) (thread w). rewrite (wrap_small S64 (sp w - 8)) by lia.
    repeat rewrite wrap_small by lia.
    rewrite read_write_at_apart by (cbn; lia).
    replace (sp w - 8 + -8) with (sp w - 16) by lia. rewrite read_write_at_same.
    now apply wrap_small.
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
    when the machine loads through it. At a return we must take
    both located steps, since the check cannot itself return a word. *)

Lemma from_arrival rt hs w tick pc u : caller w ->
  arrives rt hs entry code (initial w) tick pc u -> ensures rt (matches_stop w) pc u.
Proof.
  intros Ready Run. induction Run as [pc At|n pc u name Run IH At|
    n pc u op suffix args dst v next Run IH At Step Next].
  - change (Some 5%nat = Some pc) in At. injection At as <-. now apply from_entry.
  - intros why v End. apply IH. eapply finish_next with (h := hs n pc) (dst := None);
      [exact At|reflexivity|reflexivity|exact End].
  - intros why t End. apply IH. eapply finish_next; eassumption.
Qed.

Lemma payload_word m ro base c a b : native_root m ro base c ->
  access_res m a c 8 Read 8 = Some ok -> payload m b ->
  load_bytes m a 8 = read_at S64 b a.
Proof.
  intros [|lower obj Found] Pass Data; [discriminate|].
  pose proof (Amd64Access.access_bounds _ _ _ _ _ _ _ _ Found Pass) as Bounds.
  specialize (Data _ _ Found). symmetry. transitivity (read_at S64 (m_bytes m) a).
  - apply read_at_agree. intros i Range. cbn in Range. apply Data. lia.
  - apply (read_at_load_bytes S64). intros i Range. cbn in Range. apply Data. lia.
Qed.

Lemma finish_ir ge w why v : well_placed limits w -> matches_stop w why v ->
  exists last o, lreachable ge lo (checking w) last /\ lfinal ge lo last o /\
    same_exit why o /\ result why v o (lc_mem last).
Proof.
  intros Layout [[Head Data] Answer].
  pose proof (headers_unchanged _ _ _ _ (entry_headers _ _ Layout) Head) as Headers.
  pose proof (entry_roots _ _ Layout RCX (or_introl eq_refl)) as Root.
  destruct why; [| |contradiction].
  - destruct Answer as (Pass & Clear & Word).
    set (x := read_at S64 (bytes v) (root_word w RDX)).
    exists (after w 2 x), (Ret (WInt x)). split.
    + eapply rt_trans; apply rt_step; [now apply checked_ir|].
      apply load_ir; [exact Pass|exact (payload_word _ _ _ _ _ _ Root Pass Data)].
    + split; [apply returned_ir, read_at_range|]. split; [exact I|].
      split; [exact Data|]. split; [now exists (read_only w)|now split].
  - destruct Answer as ([reason Fail] & Addr & Base).
    exists (checking w), (Semantics.Trap reason). split; [apply rt_refl|]. split.
    + exists (homes w). split; [apply loses_same|].
      change (step ge (config_of lo (checking w)) = Done (Semantics.Trap reason)).
      now rewrite check_step_ir, Fail.
    + split; [exact I|]. split; [exact Data|]. split; [now exists (read_only w)|].
      exists (authority w RCX), (read_only w). rewrite Addr, Base. auto.
Qed.

Definition represents rt s l pc u :=
  exists w schedule n, caller w /\ s = initial w /\
    arrives rt schedule entry code s n pc u /\
    ((l = start w /\ pc = 5%nat /\ u = s) \/ l = checking w).

Section Selection.
Context (rt : linkage) (hs : nat -> nat -> havoc) (ge : genv).
Hypothesis honest : forall w, well_placed limits w -> poll_contract limits w rt.

Theorem fetch_selected : selected ready owned result rt hs ge lo code.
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
  - intros s l pc u op suffix args (w & sched & n & [Layout _] & -> & Run & Phase) At.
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
  - intros s l tick pc u op suffix args why v (w & sched & n & Ready & -> & Run & Phase) At StopAt.
    pose proof (from_arrival _ _ _ _ _ _ Ready Run why v
      (finish_here _ _ _ _ _ _ _ At StopAt)) as Answer.
    destruct (finish_ir ge w why v (proj1 Ready) Answer) as (last & o & Reach & End).
    exists last, o. split; [|exact End]. destruct Phase as [(-> & _)| ->]; [|exact Reach].
    exact (rt_trans _ _ _ _ _ (enter_check ge w) Reach).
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
  intros Sound Module. exact (attempts_authorized ready owned result rt hs ge lo code fetch_selected
    md entry fetch xs m s tick pc u op suffix args Sound Module (or_introl eq_refl)).
Qed.
End Selection.

(** The caller from [Amd64CursorExamples] reaches the payload load.
    The eight bytes at 8192 require the argument's capability. *)
Import Amd64CursorExamples.
Definition example_world := World cursor_machine Amd64HalfReachExamples.half_memory
  (read_only cursor_world) (authority cursor_world).

Example payload_attempt :
  ready entry fetch [WPtr (mkPtr 8192 (Obj 8192))] (objects example_world) cursor_machine /\
  ~ owned cursor_machine (objects example_world) 8192 8 Read /\
  nth_error code 27 = Some (Ins "mov" (Some "q") [OMem (LInt 0) "rax"; OReg "r10"]) /\
  exists u, arrives no_helpers (fun _ _ _ => false) entry code cursor_machine 21 27 u /\
    Amd64Step.effective_address (Amd64Step.mkAddress RAX 0) u = 8192.
Proof.
  split.
  - split; [reflexivity|]. split; [reflexivity|]. exists example_world.
    split; [|repeat split]. split.
    + destruct (cursor_layout 72 ltac:(lia)) as [A B C D E F G H J K].
      constructor; [exact A|exact B|exact C|exact D|exact E|exact F|exact G|exact H|exact J|].
      intros r [<-|[]]. exact (RegionRoot (objects example_world) (read_only example_world)
        8192 (mkRegion 8192 8208 Heap Live) eq_refl).
    + split; [|vm_compute; reflexivity]. intros base obj Found x Range.
      cbn [example_world objects Amd64HalfReachExamples.half_memory m_regions object_region r_base] in Found.
      destruct (8192 =? base) eqn:Eq; [|discriminate]. apply Z.eqb_eq in Eq. subst base.
      injection Found as <-. cbn [r_end] in Range.
      cbn [example_world initial objects Amd64HalfReachExamples.half_memory m_bytes].
      change (bytes cursor_machine) with (Amd64ProcedureExamples.read_back_bytes 2048).
      unfold Amd64ProcedureExamples.read_back_bytes, write_at.
      repeat rewrite write_bytes_outside by (cbn; lia). split; [reflexivity|].
      unfold Amd64HalfReachExamples.half_data. destruct (x =? 8192), (x =? 8200); lia.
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

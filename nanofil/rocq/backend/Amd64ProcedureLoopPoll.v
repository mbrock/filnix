(** The first store to the live object succeeds. The poll on
    the back edge changes the object header to read-only. We
    follow the emitted instructions back to the [[check]] and
    show that the first word remains intact at the reporter.

    This native execution models the callback in the CPU
    test. The IR comparison for a clear poll request assumes
    the runtime leaves the header alone. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Poll Amd64Labels Amd64ReuseAgreementPath Amd64Procedure Amd64ProcedureExamples
  Amd64ProcedureAgreement Amd64ProcedureLoop Amd64ProcedureLoopExamples
  Amd64ProcedureLoopCount.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The poll callback

    The incoming thread requests a slow poll. Our callback
    models the protection change in the CPU test. It sets
    the read-only bit in a mapped header byte and may change
    every caller-saved register and every arithmetic flag. *)

Definition requested n :=
  let s := repeat_machine n in
  set_bytes (write_at S8 (bytes s) 6152 2) s.

Section Protection.
Variable volatile : gpr -> Z.
Variable returned_flags : havoc.

Definition protect s :=
  let b := bytes s in
  let saved g :=
    match g with
    | RSP | RBP | RBX | R12 | R13 | R14 | R15 => regs s g
    | _ => wrap S64 (volatile g)
    end in
  mkMachineState saved returned_flags
    (write_at S8 b 8190 (Z.lor (read_at S8 b 8190) 2)) (mapped s) (x87 s) (xmm_bits s).

Lemma protect_only_header s a :
  a <> 8190 -> bytes (protect s) a = bytes s a.
Proof.
  intro Away. cbn [bytes protect]. unfold write_at, write_bytes.
  destruct ((_ <=? a) && (a <? _)) eqn:Here; [|reflexivity].
  apply andb_true_iff in Here as [Low High]. apply Z.leb_le in Low.
  apply Z.ltb_lt in High. change (a < 8191) in High. lia.
Qed.

Definition poll_linkage :=
  mkLinkage (symbol_address count_linkage)
    (fun name s => if String.eqb name poll_helper && accessible S8 8190 s
                   then Some (protect s) else None) no_stops.

Definition run_protected hs n :=
  run_loop 63 poll_linkage hs repeat_entry repeat_code (requested n).

Local Opaque repeat_code.

(** ## Observing the visits

    We record the result of the header test at the branch on
    line 36. We also keep every memory operand through RAX,
    the slow poll and its inputs, the back edge and the
    reporter call. Each state in the trace follows an actual
    instruction of the procedure. *)

Inductive poll_event :=
| HeaderTest (passed : bool)
| WriteThrough (w : write_event)
| SlowPoll (thread location frame parent origin lower old_flags new_flags before after : Z)
| BackEdge
| Report.

Definition note (pc : nat) l s t rest :=
  if through_rax l then WriteThrough (payload l s t) :: rest else
  if Nat.eqb pc 36 then HeaderTest (flags s ZF) :: rest else
  if Nat.eqb pc 46 then
    let b := bytes s in
    SlowPoll (get_reg S64 RDI s) (get_reg S64 RSI s)
      (read_at S64 b 6160) (read_at S64 b 4032)
      (read_at S64 b 4040) (read_at S64 b 4048)
      (read_at S8 b 8190) (read_at S8 (bytes t) 8190)
      (read_at S64 b 8192) (read_at S64 (bytes t) 8192) :: rest
  else if Nat.eqb pc 50 then BackEdge :: rest else
  if Nat.eqb pc 74 then Report :: rest else rest.

Fixpoint poll_trace s (trace : procedure_trace) :=
  match trace with
  | [] => []
  | (pc,t) :: rest =>
      let tail := poll_trace t rest in
      match nth_error repeat_code (Z.to_nat pc) with
      | Some l => note (Z.to_nat pc) l s t tail
      | None => tail
      end
  end.

Definition protection_trace x :=
  [HeaderTest true;WriteThrough (put_count x);SlowPoll 6144 12320 4032 4624 12288 8192 0 2 x x;
   BackEdge;HeaderTest false;Report].

Local Fixpoint writes (events : list poll_event) :=
  match events with
  | [] => []
  | WriteThrough w :: rest => w :: writes rest
  | _ :: rest => writes rest
  end.

Local Lemma all_writes s trace :
  writes_from s trace = writes (poll_trace s trace).
Proof.
  revert s. induction trace as [|[pc t] rest IH]; intro s; [reflexivity|].
  cbn [writes_from poll_trace]. rewrite IH.
  destruct (nth_error _ _) as [l|]; [|reflexivity].
  unfold note. destruct (through_rax l); [reflexivity|].
  repeat match goal with
  | |- context[if Nat.eqb ?a ?b then _ else _] => destruct (Nat.eqb a b)
  end; reflexivity.
Qed.

(** At the reporter RBX already holds the decremented count.
    The object still contains the original count. The other
    word and the frame link retain their earlier values. *)
Definition denial x t :=
  get_reg S64 RDI t = 8192 /\ get_reg S64 RSI t = 8192 /\ get_reg S64 RDX t = 12352 /\
  get_reg S64 RBX t = wrap S64 (x-1) /\ get_reg S64 R12 t = 8192 /\
  read_at S64 (bytes t) 6160 = 4032 /\ read_at S64 (bytes t) 4040 = 12288 /\
  read_at S64 (bytes t) 4048 = 8192 /\ read_at S8 (bytes t) 8190 = 2 /\
  read_at S64 (bytes t) 8192 = x /\ read_at S64 (bytes t) 8200 = 95.

Local Definition reports hs fuel tick pc s x events :=
  match run_at fuel poll_linkage hs repeat_code tick pc s with
  | Some (AccessFailure,t,tr) => poll_trace s tr = events /\ denial x t
  | _ => False
  end.

Local Lemma advance_note hs fuel tick pc s x events l dst t next rest :
  nth_error repeat_code pc = Some l ->
  procedure_step poll_linkage (hs tick pc) l s = Some (Continue dst,t) ->
  next_pc repeat_code pc dst = Some next ->
  (match l with Ins _ _ _ => note pc l s t rest | _ => rest end) = events ->
  reports hs fuel (next_tick tick l) next t x rest ->
  reports hs (S fuel) tick pc s x events.
Proof.
  intros At Step Jump <- Tail. unfold reports in *. cbn [run_at].
  rewrite At, Step, Jump.
  destruct (run_at fuel _ _ _ _ _ _) as [[[why u] tr]|]; [|contradiction].
  destruct why; try contradiction.
  destruct l as [[|sym]| |op sz args|]; try discriminate Step.
  - cbn [Amd64Procedure.record_instruction]. injection Step as _ ->. exact Tail.
  - destruct Tail as [Seen End]. split; [|exact End].
    cbn [poll_trace Amd64Procedure.record_instruction]. now rewrite Nat2Z.id, At, Seen.
Qed.

(** ## The frame and header

    The machine keeps the thread pointer, its parent frame,
    the saved origin and the [[lower]] word in separate
    slots. The only change to the object header is the
    read-only bit in the flags byte. *)

Definition poll_memory b byte :=
  read_at S64 b 4048 = 8192 /\ read_at S64 b 8176 = 8208 /\
  read_at S8 b 8190 = byte /\ read_at S64 b 4080 = 6144 /\ read_at S8 b 6152 = 2 /\
  read_at S64 b 6160 = 4032 /\ read_at S64 b 4032 = 4624 /\
  read_at S64 b 4040 = 12288 /\ read_at S64 b 8200 = 95.

Definition poll_frame s byte :=
  get_reg S64 RBP s = 4096 /\ get_reg S64 R12 s = 8192 /\
  mapped s = read_back_mapped /\ poll_memory (bytes s) byte.

Local Lemma keep_frame b byte x :
  poll_memory b byte -> poll_memory (write_at S64 b 8192 x) byte.
Proof.
  unfold poll_memory. rewrite !read_write_at_apart by (cbn [size_bytes];lia). auto.
Qed.

Local Lemma protect_frame s x :
  poll_frame s 0 -> read_at S64 (bytes s) 8192 = x ->
  poll_frame (protect s) 2 /\ read_at S64 (bytes (protect s)) 8192 = x /\
  get_reg S64 RBX (protect s) = get_reg S64 RBX s.
Proof.
  intros (BP & Addr & Maps & Data) Word. unfold poll_memory in Data.
  destruct Data as (Lower & End & Clear & Rest).
  split.
  - refine (conj BP (conj Addr (conj Maps _))).
    unfold poll_memory. cbn [bytes protect].
    rewrite Clear, read_write_at_same, !read_write_at_apart by (cbn [size_bytes];lia).
    exact (conj Lower (conj End (conj eq_refl Rest))).
  - split; [|reflexivity]. cbn [bytes protect].
    rewrite read_write_at_apart by (cbn [size_bytes];lia). exact Word.
Qed.

Local Ltac fetch dst rest :=
  match goal with
  | |- reports ?hs (S ?fuel) ?tick ?pc ?s ?x ?expected =>
    let line := eval vm_compute in (nth_error repeat_code pc) in
    let at_pc := fresh "Code" in
    assert (at_pc : nth_error repeat_code pc = line) by (vm_compute; reflexivity);
    eapply (advance_note _ _ _ _ _ _ _ _ dst _ _ rest at_pc); clear at_pc
  end.

Local Ltac quiet :=
  match goal with
  | |- reports _ _ _ _ _ _ ?events => fetch (@None string) events
  end.

Local Ltac decode :=
  lazy -[set_reg get_reg read_at accessible set_flags binary_flags write_at
         set_bytes effective_address flags bytes raw_reg binary_value wrap protect].

Local Ltac plain :=
  quiet; [decode; reflexivity|reflexivity|reflexivity|cbn [next_tick]].

Local Ltac given fact :=
  quiet; [decode; rewrite fact; reflexivity|reflexivity|reflexivity|cbn [next_tick]].

Local Ltac memory_at s pos maps :=
  match goal with
  | |- context[accessible ?z (effective_address (mkAddress ?g ?off) ?t) ?t] =>
    let A := fresh "Addr" in
    let M := fresh "Maps" in
    assert (A : effective_address (mkAddress g off) t = pos)
      by (first [reflexivity
          | change (wrap S64 (get_reg S64 g s + off) = pos);
            match goal with
            | Known : get_reg S64 g s = _ |- _ => now rewrite Known
            end]);
    rewrite A; clear A;
    assert (M : accessible z pos t = true)
      by (change (all_mapped (size_bytes z) (mapped s) pos = true); now rewrite maps);
    rewrite M; clear M; cbn [bytes set_reg set_flags]
  end.

Local Ltac from_memory s pos maps fact :=
  quiet; [decode; memory_at s pos maps; rewrite fact; reflexivity
         |reflexivity|reflexivity|cbn [next_tick]].

(** Both visits run the very same check. We stop just before
    the branch so that the continuation can use the result of
    the header test. *)

Local Lemma before_branch hs fuel tick s x events byte :
  poll_frame s byte -> (byte = 0 \/ byte = 2) ->
  (forall t, poll_frame t byte -> bytes t = bytes s ->
    get_reg S64 RAX t = 8192 -> get_reg S64 RCX t = 8192 ->
    get_reg S64 RBX t = get_reg S64 RBX s -> flags t ZF = (byte =? 0) ->
    reports hs fuel (12+tick) 36 t x events) ->
  reports hs (12+fuel) tick 24 s x events.
Proof.
  intros (BP & Addr & Maps & Data) Bit K. pose proof Data as (Lower & End & Bits & _).
  cbn [Nat.add]. given Addr.
  from_memory s 4048 Maps Lower.
  do 4 plain.
  from_memory s 8176 Maps End.
  do 4 plain.
  from_memory s 8190 Maps Bits.
  apply K; try reflexivity.
  - exact (conj BP (conj Addr (conj Maps Data))).
  - destruct Bit as [->| ->]; reflexivity.
Qed.

(** ## The second visit

    After the poll the branch on line 36 must go to the
    reporter. We check the address, the lower bound and the
    write descriptor in its three argument registers. *)

Local Lemma reporter hs tick s x :
  poll_frame s 2 -> get_reg S64 RAX s = 8192 -> get_reg S64 RCX s = 8192 ->
  get_reg S64 RBX s = wrap S64 (x-1) -> read_at S64 (bytes s) 8192 = x ->
  reports hs 4 tick 71 s x [Report].
Proof.
  intros (_ & Addr & _ & Lower & _ & Flag & _ & _ & Frame & _ & Origin & Other) A C Word Last.
  given A. plain. plain.
  assert (Line : nth_error repeat_code 74 =
    Some (ins0 "call" [plt "filc_optimized_access_check_fail"])) by (vm_compute; reflexivity).
  unfold reports. cbn [run_at]. rewrite Line.
  cbn [procedure_step ins0 plt]. split.
  - cbn [poll_trace]. rewrite Nat2Z.id, Line. reflexivity.
  - unfold denial. repeat split; try reflexivity; try assumption.
    change (wrap S64 (wrap S64 (get_reg S64 RCX s)) = 8192).
    now rewrite C.
Qed.

Local Lemma second_check hs tick s x :
  poll_frame s 2 -> get_reg S64 RBX s = wrap S64 (x-1) ->
  read_at S64 (bytes s) 8192 = x ->
  reports hs 17 tick 24 s x [HeaderTest false;Report].
Proof.
  intros Frame Word Last.
  apply (before_branch _ 5 _ _ _ _ _ Frame (or_intror eq_refl)).
  intros t Ready Bytes A C Reg Flag.
  fetch (Some ".Lcount_down..fail.8.1.1") ([Report]).
  - decode. rewrite Flag. reflexivity.
  - match goal with |- _ = ?rhs => unify rhs (Some 71%nat) end. vm_compute. reflexivity.
  - change (HeaderTest (flags t ZF) :: [Report] = [HeaderTest false;Report]).
    now rewrite Flag.
  - apply reporter; [exact Ready|exact A|exact C|now rewrite Reg|now rewrite Bytes].
Qed.

Local Lemma return_origin b :
  poll_memory b 2 -> poll_memory (write_at S64 b 4040 12288) 2.
Proof.
  unfold poll_memory. intros (Lower & End & Bits & Thread & Poll & Frame & Link & _ & Other).
  rewrite read_write_at_same, !read_write_at_apart by (cbn [size_bytes];lia).
  repeat split; assumption.
Qed.

Local Definition after_poll := [BackEdge;HeaderTest false;Report].

Local Lemma resume_body hs tick s x :
  poll_frame s 2 -> get_reg S64 RBX s = wrap S64 (x-1) ->
  read_at S64 (bytes s) 8192 = x ->
  reports hs 21 tick 47 s x after_poll.
Proof.
  intros (BP & Addr & Maps & Data) Reg Last.
  plain.
  quiet; [decode; memory_at s 4040 Maps; reflexivity|reflexivity|reflexivity|cbn [next_tick]].
  quiet; [reflexivity|reflexivity|reflexivity|cbn [next_tick]].
  fetch (Some ".Lcount_down.body") ([HeaderTest false;Report]).
  - reflexivity.
  - match goal with |- _ = ?rhs => unify rhs (Some 24%nat) end. vm_compute. reflexivity.
  - reflexivity.
  - apply second_check.
    + exact (conj BP (conj Addr (conj Maps (return_origin _ Data)))).
    + exact Reg.
    + cbn [bytes set_bytes set_reg].
      rewrite read_write_at_apart by (cbn [size_bytes];lia). exact Last.
Qed.

Local Definition with_poll x := SlowPoll 6144 12320 4032 4624 12288 8192 0 2 x x :: after_poll.

Local Lemma callback hs tick s x :
  poll_frame s 0 -> get_reg S64 RBX s = wrap S64 (x-1) ->
  read_at S64 (bytes s) 8192 = x ->
  get_reg S64 RDI s = 6144 -> get_reg S64 RSI s = 12320 ->
  reports hs 22 tick 46 s x (with_poll x).
Proof.
  intros Frame Reg Last D I.
  destruct (protect_frame s x Frame Last) as (Ready & Preserved & Saved).
  pose proof Frame as (_ & _ & Maps & Lower & _ & Clear & _ & _ & Top & Parent & Origin & _).
  pose proof Ready as (_ & _ & _ & _ & _ & Readonly & _).
  assert (Mapped : accessible S8 8190 s = true) by (unfold accessible; now rewrite Maps).
  fetch (@None string) after_poll.
  - decode. rewrite Mapped. reflexivity.
  - reflexivity.
  - cbn [note Nat.eqb through_rax existsb Amd64ProcedureAgreement.uses_accumulator orb].
    now rewrite D, I, Lower, Top, Parent, Origin, Clear, Readonly, Last, Preserved.
  - apply resume_body; [exact Ready|now rewrite Saved|exact Preserved].
Qed.

(** ## Reaching the first poll

    A counter other than one leaves a nonzero word after
    subtraction. In particular zero wraps to the largest
    word. The branch takes us to the poll in either case. *)

Local Lemma slow_path hs tick s x :
  poll_frame s 0 -> get_reg S64 R10 s = wrap S64 (x-1) -> flags s ZF = false ->
  read_at S64 (bytes s) 8192 = x ->
  reports hs 28 tick 40 s x (with_poll x).
Proof.
  intros (BP & Addr & Maps & Data) Next More Last.
  pose proof Data as (_ & _ & _ & Thread & Poll & _).
  given More. given Next.
  from_memory s 4080 Maps Thread.
  from_memory s 6152 Maps Poll.
  do 2 plain.
  apply callback; try reflexivity.
  - exact (conj BP (conj Addr (conj Maps Data))).
  - change (get_reg S64 RBX (set_reg S64 RBX (wrap S64 (x-1)) s) = wrap S64 (x-1)).
    rewrite get_set_reg_same by lia. apply wrap_wrap.
  - exact Last.
Qed.

Local Lemma after_store hs tick s x :
  poll_frame s 0 -> get_reg S64 RBX s = x -> wrap S64 (x-1) <> 0 ->
  read_at S64 (bytes s) 8192 = x ->
  reports hs 30 tick 38 s x (with_poll x).
Proof.
  intros (BP & Addr & Maps & Data) <- More Last.
  do 2 plain. apply slow_path.
  - exact (conj BP (conj Addr (conj Maps Data))).
  - change (get_reg S64 R10 (set_reg S64 R10 (wrap S64 (get_reg S64 RBX s + (-1))) s)
      = wrap S64 (get_reg S64 RBX s - 1)).
    rewrite get_set_reg_same by lia. now rewrite wrap_wrap.
  - change ((wrap S64 (get_reg S64 R10
      (set_reg S64 R10 (wrap S64 (get_reg S64 RBX s + (-1))) s) - 0) =? 0) = false).
    rewrite get_set_reg_same by lia. rewrite Z.sub_0_r, !wrap_wrap.
    apply Z.eqb_neq. exact More.
  - exact Last.
Qed.

Local Lemma first_store hs tick s x :
  poll_frame s 0 -> get_reg S64 RBX s = x -> wrap S64 (x-1) <> 0 ->
  get_reg S64 RAX s = 8192 -> flags s ZF = true ->
  reports hs 32 tick 36 s x (protection_trace x).
Proof.
  intros (BP & Addr & Maps & Data) Reg More A Pass.
  fetch (@None string) (WriteThrough (put_count x) :: with_poll x).
  - decode. now rewrite Pass.
  - reflexivity.
  - change (HeaderTest (flags s ZF) :: (WriteThrough (put_count x) :: with_poll x) =
      protection_trace x). now rewrite Pass.
  - cbn [next_tick]. fetch (@None string) (with_poll x).
    + decode. memory_at s 8192 Maps. rewrite Reg. reflexivity.
    + reflexivity.
    + change (WriteThrough (payload count_store s
        (set_bytes (write_at S64 (bytes s) 8192 x) s)) :: with_poll x =
        WriteThrough (put_count x) :: with_poll x).
      unfold payload, put_count. cbn [bytes set_bytes]. rewrite A, Reg, read_write_at_same.
      rewrite wrap_small; [reflexivity|]. rewrite <- Reg. apply get_reg_range.
    + apply after_store.
      * exact (conj BP (conj Addr (conj Maps (keep_frame _ _ _ Data)))).
      * exact Reg.
      * exact More.
      * cbn [bytes set_bytes]. rewrite read_write_at_same. apply wrap_small.
        rewrite <- Reg. apply get_reg_range.
Qed.

(** ## Starting at the exported label

    The prologue has no runtime call. We reuse the ordinary
    entry calculation up to the move of the symbolic count.
    The poll request already occupies the thread byte before
    the first check runs. *)

Local Lemma early_step pc l h s :
  (pc < 21)%nat -> nth_error repeat_code pc = Some l ->
  procedure_step count_linkage h l s = procedure_step poll_linkage h l s.
Proof.
  intros Small At.
  let initial := eval vm_compute in (firstn 21 repeat_code) in
  assert (Prefix : firstn 21 repeat_code = initial) by (vm_compute; reflexivity).
  assert (Line : nth_error (firstn 21 repeat_code) pc = Some l).
  { rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Small). exact At. }
  rewrite Prefix in Line.
  do 21 (destruct pc as [|pc]; [injection Line as <-; reflexivity|]). lia.
Qed.

Local Lemma early_note pc l s t events :
  (pc < 21)%nat -> through_rax l = false -> note pc l s t events = events.
Proof.
  intros Small Quiet. unfold note. rewrite Quiet.
  repeat match goal with
  | |- context[if Nat.eqb pc ?b then _ else _] => rewrite (proj2 (Nat.eqb_neq pc b) ltac:(lia))
  end. reflexivity.
Qed.

Local Lemma ordinary_entry hs n tick pc s t fuel x events :
  (n+pc <= 21)%nat ->
  Amd64ProcedureLoopCount.enter_count hs n tick pc s = Some t ->
  reports hs fuel (n+tick) (n+pc) t x events ->
  reports hs (n+fuel) tick pc s x events.
Proof.
  revert tick pc s. induction n as [|n IH]; intros tick pc s Limit.
  - intro Entry. injection Entry as ->. exact (fun H => H).
  - cbn [Amd64ProcedureLoopCount.enter_count].
    destruct (nth_error repeat_code pc) as [[| |op sz args|]|] eqn:At; try discriminate.
    destruct (procedure_step _ _ _ _) as [[[[dst|]|why] u]|] eqn:Step; try discriminate.
    destruct (through_rax _) eqn:Quiet; [discriminate|].
    intros Entry Tail. rewrite (early_step pc _ _ _ ltac:(lia) At) in Step.
    eapply (advance_note _ _ _ _ _ _ _ _ _ _ _ events At Step).
    + reflexivity.
    + apply early_note; [lia|exact Quiet].
    + apply (IH (S tick) (S pc) u ltac:(lia) Entry). rewrite !Nat.add_succ_r. exact Tail.
Qed.

Local Lemma changed_execution hs n :
  wrap S64 (wrap S64 n - 1) <> 0 ->
  reports hs 63 O 5 (requested n) (wrap S64 n) (protection_trace (wrap S64 n)).
Proof.
  intro More.
  assert (Entry : exists s,
      Amd64ProcedureLoopCount.enter_count hs 16 O 5 (requested n) = Some s /\
      poll_frame s 0 /\ regs s R8 = wrap S64 n).
  { unfold requested, repeat_machine. generalize (wrap S64 n). intro seed.
    set (s := raw_reg R8 seed (read_back_machine 8192 2048)).
    set (input := set_bytes (write_at S8 (bytes s) 6152 2) s).
    assert (Ready : match Amd64ProcedureLoopCount.enter_count hs 16 O 5 input with
          | Some t => poll_frame t 0 /\ regs t R8 = seed | None => False end)
      by (vm_compute; repeat split).
    destruct (Amd64ProcedureLoopCount.enter_count _ _ _ _ _) as [t|]; [now exists t|contradiction]. }
  destruct Entry as (s & Enter & Frame & Seed).
  apply (ordinary_entry _ 16 _ 5 _ _ 47 _ _ ltac:(lia) Enter).
  cbn [Nat.add]. plain.
  do 2 (quiet; [reflexivity|reflexivity|reflexivity|cbn [next_tick]]).
  apply (before_branch _ 32 _ _ _ _ 0).
  - destruct Frame as (BP & Addr & Maps & Data). exact (conj BP (conj Addr (conj Maps Data))).
  - left. reflexivity.
  - intros t Ready Bytes A C Reg Flag. apply first_store; try assumption.
    + rewrite Reg, get_set_reg_same by lia. unfold get_reg. now rewrite Seed, !wrap_wrap.
Qed.

(** ## The first write is the only write

    Every input word except one takes the back edge. The
    helper sees that word unchanged in the object, and the
    failure handler receives the address and descriptor of
    the denied eight-byte store. When the input is one the
    function returns before it can poll. *)

Theorem protect_denies_next hs n :
  wrap S64 n <> 1 ->
  exists t tr, run_protected hs n = Some (AccessFailure,t,tr) /\
    poll_trace (requested n) tr = protection_trace (wrap S64 n) /\
    writes_from (requested n) tr = [put_count (wrap S64 n)] /\
    denial (wrap S64 n) t.
Proof.
  intro Again.
  assert (More : wrap S64 (wrap S64 n - 1) <> 0).
  { pose proof (wrap_range S64 n) as Range.
    destruct (Z.eq_dec (wrap S64 n) 0) as [->|NZ].
    - vm_compute. discriminate.
    - rewrite wrap_small by lia. lia. }
  pose proof (changed_execution hs n More) as Run.
  assert (Unique : unique_labels repeat_code = true) by (vm_compute; reflexivity).
  assert (Entry : label_pc repeat_code repeat_entry = Some 5%nat) by (vm_compute; reflexivity).
  unfold run_protected, run_loop. rewrite Unique, Entry.
  unfold reports in Run. destruct (run_at _ _ _ _ _ _ _) as [[[why t] tr]|]; [|contradiction].
  destruct why; try contradiction. destruct Run as [Seen End].
  exists t,tr. split; [reflexivity|]. split; [exact Seen|].
  split; [rewrite all_writes, Seen; reflexivity|exact End].
Qed.

Example one_never_polls hs :
  match run_protected hs 1 with
  | Some (Returned address,t,tr) =>
      poll_trace (requested 1) tr = [HeaderTest true;WriteThrough (put_count 1)] /\
      address = 16384 /\ get_reg S64 RDX t = 1 /\ get_reg S64 RAX t = 0 /\
      read_at S8 (bytes t) 8190 = 0 /\ read_at S64 (bytes t) 8192 = 1 /\
      read_at S64 (bytes t) 6160 = 4624
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

Example protect_three hs :
  match run_protected hs 3 with
  | Some (AccessFailure,t,tr) =>
      poll_trace (requested 3) tr = protection_trace 3 /\
      get_reg S64 RBX t = 2 /\ read_at S64 (bytes t) 8192 = 3
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

End Protection.

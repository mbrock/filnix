(** A native access proof can start at any visit to
    an instruction. To show that the machine can finish
    the procedure, we must also show that it can execute
    the rest of the code.

    We give a progress test for ordinary instructions
    and a separate argument for the return sequence.
    Both use the memory map at entry. The calling
    convention proof keeps that map intact at each visit. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect
  Amd64AuditCheck Amd64AuditRun Amd64AuditABI Amd64AuditABIRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Completing the trace

    Each label costs one unit of fuel but leaves the
    instruction count unchanged. We reconstruct the
    prefix of the trace with the same choices of flags
    that brought the machine to this instruction. *)

Lemma arrival_run rt hs entry code s tick pc v :
  unique_labels code = true -> arrives rt hs entry code s tick pc v ->
  forall fuel why t tr,
    run_at fuel rt hs code tick pc v = Some (why,t,tr) ->
    exists budget before, List.length before = tick /\
      run_loop budget rt hs entry code s = Some (why,t,before ++ tr).
Proof.
  intros Unique Seen. induction Seen as [pc Entry|n pc u name Prev IH LabelAt
    |n pc u op suffix args dst v next Prev IH Line Step Next]; intros fuel why t tr Run.
  - exists fuel,[]. split; [reflexivity|]. unfold run_loop. now rewrite Unique, Entry.
  - apply (IH (S fuel)). cbn [run_at]. rewrite LabelAt. exact Run.
  - assert (More : run_at (S fuel) rt hs code n pc u =
        Some (why,t,(Z.of_nat pc,v) :: tr)).
    { cbn [run_at]. rewrite Line, Step, Next. cbn [next_tick]. now rewrite Run. }
    destruct (IH _ _ _ _ More) as (budget & before & Count & Result).
    exists budget,(before ++ [(Z.of_nat pc,v)]). split.
    + rewrite length_app, Count. cbn. lia.
    + rewrite <- app_assoc. exact Result.
Qed.

Corollary arrival_stop rt hs entry code s tick pc v l why t :
  unique_labels code = true -> arrives rt hs entry code s tick pc v ->
  nth_error code pc = Some l -> procedure_step rt (hs tick pc) l v = Some (Stop why,t) ->
  exists fuel before, List.length before = tick /\
    run_loop fuel rt hs entry code s = Some (why,t,before ++ [(Z.of_nat pc,t)]).
Proof.
  intros Unique Seen Line Step. apply (arrival_run _ _ _ _ _ _ _ _ Unique Seen 1).
  cbn [run_at]. now rewrite Line, Step.
Qed.

(** ## A single step

    We recognize instructions whose only possible fault
    comes from the memory map. The test checks the widths
    of extending moves and the range of immediate operands.
    It excludes operations such as division that depend on
    the values of the operands. *)

Definition falls_through op :=
  match op with
  | Ordinary i =>
      match i with
      | ILoadExt _ x y _ _ | IMovzx x y _ _ | IMovsx x y _ _ => size_ltb x y
      | IExtend z => match z with S8 => false | _ => true end
      | IShift _ z _ _ | IMulImm z _ _ _ | ISar z _ _ | IMulReg z _ _ =>
          match z with S32 | S64 => true | _ => false end
      | IDivide _ _ _ => false
      | _ => true
      end
  | Immediate z n _ => immediate_fits z n
  | TestByte n _ => immediate_fits S8 n
  | Push | Leave | CompareMemory _ _ | Lea _ _ | Exchange _ _ _ | CompareZero _
  | IndexedLea _ _ _ | IndexedLoad _ _ _ | IndexedStore _ _ _ => true
  | _ => false
  end.

Definition bytes_available m v footprint :=
  match footprint with
  | Registers => True
  | Operand a n _ => all_mapped (Z.to_nat n) m (effective_address a v) = true
  | IndexedRead a index | IndexedWrite a index =>
      all_mapped (size_bytes S64) m (indexed_target a index v) = true
  | Helper _ => False
  end.

Lemma base_operand r v :
  effective_address (mkAddress r 0) v = get_reg S64 r v.
Proof.
  unfold effective_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r. apply wrap_small, get_reg_range.
Qed.

Lemma mapped_progress rt h op v :
  falls_through op = true -> bytes_available (mapped v) v (touches op) ->
  exists t, audit_step rt h op v = Some (Continue None,t).
Proof.
  destruct op; try destruct i; cbn [falls_through touches ordinary_footprint bytes_available];
    intros Fits Map; try discriminate; cbn [audit_step step];
    try rewrite Fits; try solve [eexists; reflexivity].
  all: try solve [destruct z; try discriminate; eexists; reflexivity].
  all: try solve [destruct o; eexists; reflexivity].
  all: unfold operand_size in Map; try rewrite Nat2Z.id in Map;
    try rewrite base_operand in Map; unfold accessible.
  all: cbn [andb]; match goal with
    | |- context [if ?c then _ else _] =>
        assert (Ready : c = true) by exact Map; rewrite Ready; eexists; reflexivity
    end.
Qed.

Definition progress_at code pc :=
  match nth_error code pc with
  | Some (Ins name suffix args) =>
      match audit_decode (Ins name suffix args) with
      | Some op => if falls_through op then Some (touches op) else None
      | None => None
      end
  | _ => None
  end.

Lemma progress_line code pc footprint :
  progress_at code pc = Some footprint ->
  exists name suffix args op,
    nth_error code pc = Some (Ins name suffix args) /\
    audit_decode (Ins name suffix args) = Some op /\
    falls_through op = true /\ touches op = footprint.
Proof.
  unfold progress_at. destruct (nth_error code pc) as [[| |name suffix args|]|];
    try discriminate.
  destruct (audit_decode _) as [op|] eqn:Dec; [|discriminate].
  destruct (falls_through op) eqn:Fits; [|discriminate].
  intro Eq. injection Eq as <-. exists name,suffix,args,op. auto.
Qed.

Lemma progress_next a w rt hs entry code tick pc v footprint :
  procedure_abi a code entry -> well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  progress_at code pc = Some footprint ->
  bytes_available (mapped (initial w)) v footprint ->
  exists t, arrives rt hs entry code (initial w) (S tick) (S pc) t.
Proof.
  intros ABI Layout Poll Seen At Map.
  destruct (progress_line _ _ _ At) as (name & suffix & args & op & Line & Dec & Fits & <-).
  destruct (ABI _ _ _ Layout Poll _ _ _ Seen) as [Safe _].
  rewrite <- (proj1 (keep_headers _ _ _ _ Safe)) in Map.
  destruct (mapped_progress rt (hs tick pc) op v Fits Map) as [t Step].
  exists t. eapply ArriveNext with (dst := None); [exact Seen|exact Line| |reflexivity].
  now rewrite (audit_decode_sound _ _ _ _ _ Dec).
Qed.

(** ## Leaving the frame

    The ABI proof gives the address in the base
    register at [leave] and in the stack register at
    [ret]. The caller supplies a map for those two
    words. We then execute both instructions and
    recover the original return address. *)

Lemma abi_operand a w rt hs entry code tick pc v name suffix args op :
  procedure_abi a code entry -> well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  mapped v = mapped (initial w) /\ respects w v op.
Proof.
  intros ABI Layout Poll Seen Line Dec.
  destruct (ABI _ _ _ Layout Poll _ _ _ Seen) as [Safe At].
  destruct (At _ _ _ Line) as [(op' & stack & Dec' & Permit & _) _].
  rewrite Dec in Dec'. injection Dec' as <-.
  exact (conj (proj1 (keep_headers _ _ _ _ Safe)) (proj1 Permit)).
Qed.

Theorem abi_finish a w rt hs entry code tick pc v :
  procedure_abi a code entry -> well_placed a w -> poll_contract a w rt ->
  unique_labels code = true -> arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some (Ins "leave" None []) ->
  nth_error code (S pc) = Some (Ins "ret" None []) ->
  accessible S64 (sp w - 8) (initial w) = true ->
  accessible S64 (sp w) (initial w) = true ->
  exists u target t fuel before,
    arrives rt hs entry code (initial w) (S tick) (S pc) u /\
    procedure_step rt (hs (S tick) (S pc)) (Ins "ret" None []) u =
      Some (Stop (Returned target),t) /\
    restored a w target t /\ List.length before = S tick /\
    run_loop fuel rt hs entry code (initial w) =
      Some (Returned target,t,before ++ [(Z.of_nat (S pc),t)]).
Proof.
  intros ABI Layout Poll Unique Seen Pop Ret Saved Caller.
  destruct (abi_operand _ _ _ _ _ _ _ _ _ _ _ _ Leave ABI Layout Poll Seen Pop eq_refl)
    as [_ Base].
  assert (Ready : bytes_available (mapped (initial w)) v (touches Leave)).
  { cbn [bytes_available touches respects] in *. rewrite base_operand, Base. exact Saved. }
  assert (Line : progress_at code pc = Some (touches Leave)).
  { unfold progress_at. rewrite Pop. reflexivity. }
  destruct (progress_next _ _ _ _ _ _ _ _ _ _ ABI Layout Poll Seen Line Ready) as [u Here].
  destruct (abi_operand _ _ _ _ _ _ _ _ _ _ _ _ Return ABI Layout Poll Here Ret eq_refl)
    as [Map Stack].
  assert (Step : exists target t, procedure_step rt (hs (S tick) (S pc)) (Ins "ret" None []) u =
                 Some (Stop (Returned target),t)).
  { cbn [respects] in Stack. cbn [procedure_step]. unfold accessible in *.
    rewrite Stack, Map, Caller. do 2 eexists. reflexivity. }
  destruct Step as (target & t & Step).
  destruct (arrival_stop _ _ _ _ _ _ _ _ _ _ _ Unique Here Ret Step)
    as (fuel & before & Count & Run).
  exists u,target,t,fuel,before. split; [exact Here|]. split; [exact Step|].
  split; [exact (abi_returns _ _ _ _ _ _ _ _ _ _ ABI Layout Poll Run)|]. now split.
Qed.

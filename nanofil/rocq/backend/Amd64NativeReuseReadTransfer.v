(** A reused pointer load obtains its [[lower]] word from a root
    and can read a shadow array before it reads the address.
    We connect the address read to an earlier guard of the same
    object. This tells us which bytes the guard covers, including
    when the processor faults on the read.

    The runtime must still justify the separate reads of the
    header, the [[aux|shadow array]] and any [[box]]. We recover
    those operands without treating them as object payload. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64LoopAttempt
  Amd64LoopPointerLoad Amd64PointerReadAttemptState Amd64PointerReadAttemptEntry
  Amd64PointerReadAttempt Amd64NativeHeader Amd64NativePolicy Amd64NativeOperand
  Amd64NativeTransfer Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReusePlan
  Amd64NativeReuseSites Amd64NativeReusePolicy Amd64NativeReuseTransfer
  Amd64NativeReuseFlight Amd64NativeReusePointer Amd64NativeReuseReads.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Restoring the checked pointer

    The earlier guard describes a span that contains this
    operand. We require its lower word to agree with the
    root the machine reloaded at this visit. *)

Lemma earlier_pointer_tests rt hs entry code s k u a raw q old delta w :
  earlier_guard rt hs entry code s k u a raw q old ->
  Validate.raw_access raw = Some (q,Validate.XPtr,delta,Read) ->
  get_reg S64 RAX w = raw_address a delta ->
  get_reg S64 RCX w = get_reg S64 RCX old ->
  bytes w = bytes u -> mapped w = mapped u ->
  native_policy w None 8 Read 8.
Proof.
  intros Prior Raw Address Root Bytes Map.
  pose proof (earlier_tests _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prior Raw) as Tests.
  eapply reload_policy; [| | | |exact Tests].
  - rewrite reloaded_lower.
    destruct Prior as (i & lo & hi & r & al & _ & _ & _ & Base & _). exact Base.
  - split; [exact Map|]. intros d Range addr. now rewrite Bytes.
  - rewrite Address, reloaded_address.
    unfold raw_address. symmetry. apply Z.mod_mod. lia.
  - now rewrite reloaded_lower.
Qed.

Definition guarded_reuse_read rt hs entry code s first em p delta raw q part n v :=
  let steps := List.length (pointer_reuse_setup em p delta) in
  let lo := lookup_first first em p delta in
  let pos := lo + read_offset part in
  let l := read_instruction part in
  nth_error code pos = Some l /\
  exists k u a w,
    k + steps <= n /\
    arrives rt hs entry code s k first u /\
    arrives rt hs entry code s (k + steps) lo w /\
    reuse_word rt em p u = Some a /\
    get_reg S64 RAX w = raw_address a delta /\
    reuse_root (reuse_context em) p u = Some (get_reg S64 RCX w) /\
    load_input v = load_input w /\
    read_path part w v /\ read_operand part v = read_target part w /\
    procedure_step rt (hs n pos) l v = pointer_word_step part v (read_target part w) /\
    forall old,
      earlier_guard rt hs entry code s k u a raw q old ->
      reuse_root (reuse_context em) p u = Some (get_reg S64 RCX old) ->
      native_policy w None 8 Read 8 /\
      (part = AddressPart -> full_transfer rt (hs n pos) l w v S64 (mkAddress RAX 0) Read 8).

Lemma reused_read_transfer rt hs entry code s first em p delta raw q part n v :
  Validate.raw_access raw = Some (q,Validate.XPtr,delta,Read) ->
  reuse_read_attempt rt hs entry code s first em p delta part n v ->
  guarded_reuse_read rt hs entry code s first em p delta raw q part n v.
Proof.
  intros Raw (Line & k & u & a & w & Time & Before & Start & Word & Address & Root &
    Bytes & Map & Input & Path & Target & Step).
  split; [exact Line|]. exists k,u,a,w.
  split; [exact Time|]. split; [exact Before|]. split; [exact Start|].
  split; [exact Word|]. split; [exact Address|]. split; [exact Root|].
  split; [exact Input|]. split; [exact Path|]. split; [exact Target|]. split; [exact Step|].
  intros old Prior Saved.
  assert (Lower : get_reg S64 RCX w = get_reg S64 RCX old) by congruence.
  pose proof (earlier_pointer_tests _ _ _ _ _ _ _ _ _ _ _ _ _
    Prior Raw Address Lower Bytes Map) as Tests.
  split; [exact Tests|]. intros ->.
  unfold load_input in Input. injection Input as Addr Base Data Mapping.
  apply full_transfer_decoded;
    [reflexivity|intros; reflexivity| |exact Data|exact Mapping|exact Tests].
  unfold effective_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r, wrap_small by apply get_reg_range. exact Addr.
Qed.

(** ## The proof named by the original load

    We recover the instruction and its proof name from the
    plan of the compiled function. The earlier guard must cover
    this instruction at exactly its original displacement. *)

Local Lemma selected_pointer_read raw q p d delta x need :
  Fuse.proven_access Fuse.Heap raw q (AtValue p) =
    Some (ALoadPointer d delta load_effects (AtValue p)) ->
  Validate.raw_access raw = Some (q,x,delta,need) ->
  x = Validate.XPtr /\ need = Read.
Proof.
  unfold Fuse.proven_access.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t; try discriminate
  end; intros Found Raw; try discriminate Found; now injection Raw as _ <- _ <-.
Qed.

Definition guarded_read_site f pl code pb d delta es place :=
  let ac := ALoadPointer d delta es place in
  exists p pre em i post b raw q,
    place = AtValue p /\ es = load_effects /\
    In b (fn_blocks f) /\ b_label b = pb_label pb /\ In raw (b_insts b) /\
    Validate.raw_access raw = Some (q,Validate.XPtr,delta,Read) /\
    Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac /\
    reuse_emission f pl em /\
    code = pre ++ reuse_lines em (pb_label pb) i ac ++ post /\
    forall rt hs entry s part n v,
      let first := List.length pre in
      let lo := lookup_first first em p delta in
      (read_entry code entry lo part \/
       private_read_labels code entry lo (reuse_context em) (pb_label pb) (decimal i)) ->
      arrives rt hs entry code s n (lo + read_offset part) v ->
      guarded_reuse_read rt hs entry code s first em p delta raw q part n v.

Theorem guarded_read_implementation f pl code pb d delta es place :
  reuse_read_site f pl code pb d delta es place ->
  guarded_read_site f pl code pb d delta es place.
Proof.
  intros (p & pre & em & i & post & Place & Kind & _ & Origin & Emission & Code & ReadAt).
  subst place es.
  destruct Origin as (b & raw & q & x & need & pr & Member & Label & Here & Raw &
                      Reusable & Choice & Selected).
  destruct (selected_pointer_read _ _ _ _ _ _ _ Selected Raw) as [-> ->].
  exists p,pre,em,i,post,b,raw,q.
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact Member|]. split; [exact Label|]. split; [exact Here|].
  split; [exact Raw|]. split; [exact Selected|]. split; [exact Emission|]. split; [exact Code|].
  intros rt hs entry s part n v first lo Safe Seen.
  eapply reused_read_transfer; [exact Raw|]. now apply ReadAt.
Qed.

Definition guarded_reuse_reads md outputs :=
  forall ordinal f pl code pb d delta es place,
    nth_error md ordinal = Some (IFunc f) ->
    nth_error outputs ordinal = Some [code] ->
    lower_function (module_symbols md) f = Some pl ->
    In pb (pl_blocks pl) ->
    In (PInst (FReused (ALoadPointer d delta es place))) (pb_insts pb) ->
    guarded_read_site f pl code pb d delta es place.

Theorem authorized_reuse_reads md outputs :
  native_reuse_reads md outputs -> guarded_reuse_reads md outputs.
Proof.
  intros Reuses ordinal f pl code pb d delta es place Item Piece Lower Block Here.
  apply guarded_read_implementation.
  exact (Reuses _ _ _ _ _ _ _ _ _ Item Piece Lower Block Here).
Qed.

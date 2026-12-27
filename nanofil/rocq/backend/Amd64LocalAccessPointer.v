(** A pointer in a local object occupies one word in the
    payload and one in the [[aux|shadow array]]. Both emitters
    transfer the [[lower]] word first. We follow a visit to
    either instruction back to the same [[check]], keeping
    the effect of the first word when we reach the second. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64LoopGuard
  Amd64LoopOperand Amd64LoopAttempt Amd64LoopAttemptOperand Amd64StackAtomic
  Amd64NativeReuseSetup Amd64NativeReuseFlight Amd64NativeTransfer Amd64ReusedCheck
  Amd64LocalAccess Amd64LocalAccessLayout Amd64LocalAccessGuard Amd64LocalAccessOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The instructions for a pointer

    A load reads the two words directly. A store first
    reloads the lower bound of its source, then writes that
    word and reloads the address for the payload store. *)

Definition local_mode (src : option value) := match src with None => Read | Some _ => Write end.

Definition local_word_line src area :=
  match local_mode src, area with
  | Read, LocalShadow => ins "mov" "q" [mem 0 "rdx"; reg "rcx"]
  | Read, LocalPayload => ins "mov" "q" [mem 0 "rax"; reg "rax"]
  | Write, LocalShadow => ins "mov" "q" [reg "rcx"; mem 0 "rdx"]
  | Write, LocalPayload => ins "mov" "q" [reg "rsi"; mem 0 "rax"]
  end.

Definition local_base_register area := match area with LocalPayload => RAX | LocalShadow => RDX end.

Definition local_word_address area := mkAddress (local_base_register area) 0.

Definition local_root_moves em src :=
  match src with
  | Some v => lower_load (reuse_context em) v "rcx"
  | None => []
  end.

Definition local_value_moves em src :=
  match src with
  | Some v =>
      match em with
      | ReuseAllocated rc => rload rc v L "si"
      | ReuseStack cx => load cx v L "si"
      end
  | None => []
  end.

Definition local_pointer_code em src :=
  local_root_moves em src ++ local_word_line src LocalShadow ::
  (local_value_moves em src ++ [local_word_line src LocalPayload]).

Definition local_word_offset em src area :=
  let shadow := List.length (local_root_moves em src) in
  match area with
  | LocalShadow => shadow
  | LocalPayload => S shadow + List.length (local_value_moves em src)
  end.

Lemma local_load_code em b i d off p :
  exists rest,
    local_body em b i (ALoadPointer d off local_load_effects p) =
      local_pointer_code em None ++ rest.
Proof. destruct em; eexists; reflexivity. Qed.

Lemma local_store_code em b i v off p :
  local_body em b i (AStorePointer off v p Validate.local_store_effects) =
    local_pointer_code em (Some v).
Proof.
  destruct em; cbn [local_body local_pointer_code local_root_moves local_value_moves
    local_raw_access rlocal_raw_access Validate.local_store_effects flat_map local_store_eff_lines];
    now rewrite <- !app_assoc, !app_nil_r.
Qed.

Lemma local_pointer_positions code first em src area :
  placed_at code first (local_pointer_code em src) ->
  nth_error code (first + local_word_offset em src area) = Some (local_word_line src area).
Proof.
  intro Body. apply Body. unfold local_pointer_code, local_word_offset.
  destruct area.
  - rewrite nth_error_app2 by lia.
    replace (S _ + _ - _) with (S (List.length (local_value_moves em src))) by lia.
    cbn [nth_error]. rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

(** ## The effect of one word

    Each instruction uses a zero displacement from its base
    register. An unmapped byte stops the instruction before
    it can change any byte or register. *)

Definition local_word_step src area s :=
  let p := effective_address (local_word_address area) s in
  let data := match area with LocalShadow => RCX | LocalPayload => RSI end in
  let dst := match area with LocalShadow => RCX | LocalPayload => RAX end in
  if accessible S64 p s then
    Some (Continue None,
      match local_mode src with
      | Read => set_reg S64 dst (read_at S64 (bytes s) p) s
      | Write => set_bytes (write_at S64 (bytes s) p (get_reg S64 data s)) s
      end)
  else None.

Lemma local_word_step_exact rt h src area s :
  procedure_step rt h (local_word_line src area) s = local_word_step src area s.
Proof.
  unfold local_word_step, local_word_line. destruct (local_mode src), area;
    cbn [procedure_step ins]; unfold flow_step; cbn [check_step extra_step ins mem reg].
  - change (decode_line _) with (Some (ILoad S64 (local_word_address LocalPayload) RAX)).
    cbn [step]. destruct (accessible _ _ _); reflexivity.
  - change (decode_line _) with (Some (ILoad S64 (local_word_address LocalShadow) RCX)).
    cbn [step]. destruct (accessible _ _ _); reflexivity.
  - change (decode_line _) with (Some (IStore S64 RSI (local_word_address LocalPayload))).
    cbn [step]. destruct (accessible _ _ _); reflexivity.
  - change (decode_line _) with (Some (IStore S64 RCX (local_word_address LocalShadow))).
    cbn [step]. destruct (accessible _ _ _); reflexivity.
Qed.

Local Lemma direct_word area s :
  effective_address (local_word_address area) s = get_reg S64 (local_base_register area) s.
Proof.
  unfold effective_address, local_word_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r. apply wrap_small, get_reg_range.
Qed.

Local Lemma value_path em src r :
  r <> RSI -> address_path r (local_value_moves em src) r /\ memory_path (local_value_moves em src).
Proof.
  intro Other. destruct src as [v|]; [|split; constructor].
  destruct em as [rc|cx].
  - pose proof (path_load_memory rc v L "si" RSI r [] r (or_intror eq_refl)
      eq_refl eq_refl Other (path_nil r)) as Move. now rewrite app_nil_r in Move.
  - pose proof (stack_load_path_memory cx v L "si" RSI r [] r (or_intror eq_refl)
      eq_refl eq_refl Other (path_nil r)) as Move. now rewrite app_nil_r in Move.
Qed.

Lemma arrival_local_root rt hs entry code s first em src k v :
  let moves := local_root_moves em src in
  placed_at code first moves ->
  arrives rt hs entry code s k (first + List.length moves) v ->
  exists tick w, k = tick + List.length moves /\ arrives rt hs entry code s tick first w /\
    get_reg S64 RAX v = get_reg S64 RAX w /\ get_reg S64 RDX v = get_reg S64 RDX w /\
    bytes v = bytes w /\ mapped v = mapped w /\
    forall x, src = Some x -> reuse_root (reuse_context em) x w = Some (get_reg S64 RCX v).
Proof.
  intros moves Here Seen.
  destruct src as [x|].
  - destruct (Amd64NativeReuseFlight.lower_arrival _ _ _ _ _ _ _ _ _ _ Here Seen)
      as (tick & w & Count & At & Root & A & B & M).
    exists tick,w. split; [exact Count|]. split; [exact At|]. split; [exact A|].
    split.
    + eapply Amd64NativeReuseFlight.move_register; [|exact Here|exact Seen|exact Count|exact At].
      unfold moves, local_root_moves. rewrite <- (app_nil_r (lower_load _ _ _)).
      apply (Amd64StackAtomic.stack_lower_path _ _ _ RCX); [reflexivity|discriminate|constructor].
    + split; [exact B|]. split; [exact M|]. intros y Eq. now injection Eq as <-.
  - cbn [moves local_root_moves List.length] in Seen. rewrite Nat.add_0_r in Seen.
    exists k,v. split; [now rewrite Nat.add_0_r|]. split; [exact Seen|].
    repeat split. intros x Eq. discriminate.
Qed.

(** ## The effect that precedes the payload

    The shadow access sees the original memory. When execution
    reaches the payload, a load has already read the lower word
    into [%rcx]. A store has already written its source's lower
    word to the shadow address. *)

Definition local_prior_word em src area w v :=
  let shadow := get_reg S64 RDX w in
  match area with
  | LocalShadow =>
      bytes v = bytes w /\
      forall x, src = Some x -> reuse_root (reuse_context em) x w = Some (get_reg S64 RCX v)
  | LocalPayload =>
      match src with
      | None => bytes v = bytes w /\ get_reg S64 RCX v = read_at S64 (bytes w) shadow
      | Some x => exists root,
          reuse_root (reuse_context em) x w = Some root /\
          bytes v = write_at S64 (bytes w) shadow root
      end
  end.

Local Lemma shadow_predecessor rt hs entry code s pc src k t :
  nth_error code pc = Some (local_word_line src LocalShadow) ->
  arrives rt hs entry code s k (S pc) t ->
  exists tick u,
    k = S tick /\ arrives rt hs entry code s tick pc u /\
    local_word_step src LocalShadow u = Some (Continue None,t).
Proof.
  intros Line Seen.
  destruct src as [x|].
  - destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Seen Line)
      as (tick & u & Count & At & Step).
    exists tick,u. split; [exact Count|]. split; [exact At|].
    rewrite <- (local_word_step_exact rt (hs tick pc)). exact Step.
  - destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Seen Line)
      as (tick & u & Count & At & Step).
    exists tick,u. split; [exact Count|]. split; [exact At|].
    rewrite <- (local_word_step_exact rt (hs tick pc)). exact Step.
Qed.

Lemma arrival_local_word rt hs entry code s first em src area k v :
  let offset := local_word_offset em src area in
  placed_at code first (local_pointer_code em src) ->
  arrives rt hs entry code s k (first + offset) v ->
  exists tick w,
    k = tick + offset /\ arrives rt hs entry code s tick first w /\
    effective_address (local_word_address area) v = get_reg S64 (local_base_register area) w /\
    mapped v = mapped w /\ local_prior_word em src area w v.
Proof.
  intros offset Here Seen.
  unfold local_pointer_code in Here.
  destruct (placed_split _ _ _ _ Here) as (Root & Body).
  rewrite direct_word. destruct area.
  - destruct (placed_tail _ _ _ _ Body) as (Shadow & Tail).
    destruct (placed_split _ _ _ _ Tail) as (Value & _).
    unfold offset, local_word_offset in Seen. rewrite Nat.add_assoc, Nat.add_succ_r in Seen.
    destruct (value_path em src RAX ltac:(discriminate)) as (Path & Memory).
    destruct (arrival_path_memory _ _ _ _ _ _ _ _ _ _ _ Path Memory Value Seen)
      as (after & t & Count & Prior & Address & Bytes & Map).
    pose proof (Amd64NativeReuseFlight.move_register _ _ _ _ _ _ _ _ _ _ _ _
      (proj1 (value_path em src RCX ltac:(discriminate))) Value Seen Count Prior) as Data.
    destruct (shadow_predecessor _ _ _ _ _ _ _ _ _ Shadow Prior)
      as (before & u & Next & At & Step).
    destruct (arrival_local_root _ _ _ _ _ _ _ _ _ _ Root At)
      as (tick & w & Earlier & Start & A & D & B & M & Source).
    exists tick,w. split; [unfold offset, local_word_offset; lia|]. split; [exact Start|].
    unfold local_word_step in Step. rewrite direct_word in Step.
    cbn [local_base_register] in Step. rewrite D, B in Step.
    destruct (accessible _ _ _) in Step; [|discriminate].
    cbn [local_base_register]. rewrite Address, Map.
    destruct src as [x|]; cbn [local_mode] in Step; injection Step as <-;
      split; [exact A| |exact A|]; split; [exact M| |exact M|].
    + exists (get_reg S64 RCX u). split; [exact (Source _ eq_refl)|exact Bytes].
    + split; [exact (eq_trans Bytes B)|]. rewrite Data.
      rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range.
  - destruct (arrival_local_root _ _ _ _ _ _ _ _ _ _ Root Seen)
      as (tick & w & Count & Start & A & D & B & M & Source).
    exists tick,w. split; [exact Count|]. split; [exact Start|]. split; [exact D|].
    exact (conj M (conj B Source)).
Qed.

Definition local_pointer_attempts rt hs entry code s first em src obj off n al :=
  forall area,
    let count := local_word_offset em src area in
    let pc := first + count in
    let line := local_word_line src area in
    nth_error code pc = Some line /\
    forall k v, arrives rt hs entry code s k pc v ->
      count <= k /\
      procedure_step rt (hs k pc) line v = local_word_step src area v /\
      exists w,
        arrives rt hs entry code s (k-count) first w /\
        local_prior_word em src area w v /\
        local_transfer rt (hs k pc) line (reuse_context em) obj area
          off n al Validate.XPtr (local_mode src) w v S64 (local_word_address area).

Theorem local_pointer_operands rt hs entry code s first em src obj off n r al :
  local_bounds obj (cx_size (reuse_context em)) -> local_parameters off n al ->
  covers_operand Validate.XPtr (local_mode src) n r al ->
  placed_at code first (local_pointer_code em src) ->
  local_entries rt hs entry code s first obj off n al ->
  local_pointer_attempts rt hs entry code s first em src obj off n al.
Proof.
  intros Bounds Params Covers Body Entry area count pc line.
  split; [exact (local_pointer_positions _ _ _ _ area Body)|].
  intros k v Seen. destruct (arrival_local_word _ _ _ _ _ _ _ _ area _ _ Body Seen)
    as (tick & w & Count & Start & Address & Map & Prior).
  fold count in Count. pose proof (Entry _ _ Start) as Ready.
  split; [lia|]. split; [apply local_word_step_exact|]. exists w.
  replace (k-count) with tick by lia. split; [exact Start|]. split; [exact Prior|].
  eapply local_transfer_decoded;
    [exact Bounds|exact Params|exact Covers|exact Ready| | |reflexivity| |exact Map].
  - destruct src,area; reflexivity.
  - intros Reading. unfold line, local_word_line. rewrite Reading. destruct area; reflexivity.
  - rewrite Address. destruct area; [exact (proj1 (proj2 Ready))|exact (proj2 (proj2 Ready))].
Qed.

(** ## A complete pointer transfer

    When the payload instruction also succeeds, we can read
    both words from the final registers or describe both writes
    in the final memory. The two addresses come from the same
    visit to the local check. *)

Definition local_pair_effect em src obj off w v t :=
  let shadow := local_target obj LocalShadow off w in
  let payload := local_target obj LocalPayload off w in
  match src with
  | None =>
      bytes t = bytes w /\
      get_reg S64 RCX t = read_at S64 (bytes w) shadow /\
      get_reg S64 RAX t = read_at S64 (bytes w) payload
  | Some x =>
      exists lower,
        reuse_root (reuse_context em) x w = Some lower /\
        bytes t = write_at S64 (write_at S64 (bytes w) shadow lower)
          payload (get_reg S64 RSI v)
  end.

Theorem local_words_complete rt hs entry code s first em src obj off n al k v action t :
  let count := local_word_offset em src LocalPayload in
  let pc := first + count in
  local_pointer_attempts rt hs entry code s first em src obj off n al ->
  arrives rt hs entry code s k pc v ->
  procedure_step rt (hs k pc) (local_word_line src LocalPayload) v = Some (action,t) ->
  action = Continue None /\
  exists w,
    arrives rt hs entry code s (k-count) first w /\
    local_ready obj off n al w /\ mapped t = mapped w /\
    local_pair_effect em src obj off w v t.
Proof.
  intros count pc Attempts Seen Step.
  destruct (proj2 (Attempts LocalPayload) k v Seen)
    as (_ & Exact & w & Start & Prior & Transfer).
  destruct Transfer as (_ & Address & _ & _ & Ready & Map & _ & _ & Completed).
  destruct (Completed _ _ Step) as (Accessible & Action & Effect & _).
  split; [exact Action|]. exists w. split; [exact Start|]. split; [exact Ready|].
  split; [exact (eq_trans (proj1 Effect) Map)|].
  fold count pc in Exact. rewrite Exact in Step. unfold local_word_step in Step. rewrite Accessible, Address in Step.
  unfold local_pair_effect. unfold local_prior_word in Prior.
  rewrite (proj2 (proj2 Ready)) in Prior.
  destruct src as [x|]; cbn [local_mode] in Step; injection Step as _ <-.
  - destruct Prior as (lower & Source & Bytes). exists lower.
    split; [exact Source|]. now rewrite bytes_set_bytes, Bytes.
  - destruct Prior as (Bytes & Lower). split; [exact Bytes|]. split; [exact Lower|].
    rewrite get_set_reg_same, Bytes by reflexivity. apply wrap_small, read_at_range.
Qed.

Lemma local_pair_outside em src obj off w v t :
  local_pair_effect em src obj off w v t ->
  forall a,
    (forall area,
      let p := local_target obj area off w in (a < p \/ p + 8 <= a)%Z) ->
    bytes t a = bytes w a.
Proof.
  intros Effect a Outside.
  destruct src as [x|]; [|now rewrite (proj1 Effect)].
  destruct Effect as (lower & _ & Written). rewrite Written.
  unfold write_at. rewrite write_bytes_outside by exact (Outside LocalPayload).
  apply write_bytes_outside. exact (Outside LocalShadow).
Qed.

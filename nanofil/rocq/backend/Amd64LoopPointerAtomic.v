(** The atomic pointer helpers receive an address and a
    [[lower]] bound. We follow both words from the registers
    used by the [[check]] to the argument registers of the
    actual call in the loop trace.

    The argument setup has no labels. Reaching the call means
    that all the setup instructions ran on this visit, even if
    the helper overwrote the argument registers before returning. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Layout EmitOps EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Access Amd64Guarded Amd64Gimso
  Amd64Procedure Amd64ProcedureLoop Amd64LoopTrace Amd64LoopPredecessor Amd64LoopGuard Amd64LoopOperand
  Amd64Atomic Amd64AllocatedAtomicStore Amd64PointerCas Amd64LoopPointerTransfer.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Preserving an argument

    A helper can take more than one pointer. Once the code
    copies the checked pointer, it has to load the remaining
    arguments without disturbing either word of that copy. *)


Local Lemma path_slot cx key dst g r rest :
  sized_register S64 (reg dst) = Some g -> r <> g ->
  address_path r rest r -> address_path r (slot_load cx key dst ++ rest) r.
Proof.
  intros Reg Other Path. unfold slot_load, with_slot.
  destruct (slot cx key); cbn [app todo]; eapply path_move; [|exact Path| |exact Path].
  - apply (Amd64LoopOperand.move_keeps S64 _ _ _ _ _
      (or_intror (conj eq_refl eq_refl)) Reg Other). intros. reflexivity.
  - intros. discriminate.
Qed.

Local Lemma path_lower rc v dst g r rest :
  sized_register S64 (reg dst) = Some g -> r <> g ->
  address_path r rest r -> address_path r (rlower_load rc v dst ++ rest) r.
Proof.
  intros Reg Other Path. destruct v as [n|n|n].
  - exact (path_slot _ _ _ _ _ _ Reg Other Path).
  - cbn [rlower_load lower_load app]. eapply path_move; [|exact Path].
    apply (Amd64LoopOperand.move_keeps S64 _ _ _ _ _
      (or_intror (conj eq_refl eq_refl)) Reg Other). intros. reflexivity.
  - cbn [rlower_load lower_load todo app]. eapply path_move; [|exact Path].
    intros. discriminate.
Qed.

Local Lemma stack_write src x off base r :
  sized_register S64 (reg src) = Some x ->
  forall rt h s u, procedure_step rt h (ins "mov" "q" [reg src;mem off base]) s =
    Some (Continue None,u) -> get_reg S64 r u = get_reg S64 r s.
Proof.
  intros Source rt h s u. cbn [procedure_step ins]. unfold flow_step.
  cbn [check_step extra_step ins mem reg].
  change (decode_line _) with (decode_move S64 (reg src) (mem off base)).
  unfold decode_move. change (memory_operand (reg src)) with (@None address).
  rewrite Source.
  destruct (memory_operand (mem off base)); [|destruct (sized_source _ _)]; try discriminate.
  cbn [step]. destruct (accessible _ _ _); [|discriminate].
  now injection 1 as <-.
Qed.

Local Lemma path_origin cx r rest :
  r <> RAX -> address_path r rest r ->
  address_path r (origin_store cx "c" ++ rest) r.
Proof.
  intros Other Path. cbn [origin_store app]. eapply path_move with (r' := r).
  - intros rt h s u.
    change (match symbolic_address rt (origin_label (cx_name cx) "c") "rax" s with
      | Some (target,t,[]) => Some (Continue target,t) | _ => None end =
      Some (Continue None,u) -> get_reg S64 r u = get_reg S64 r s).
    unfold symbolic_address. destruct (symbol_address _ _); [|discriminate].
    injection 1 as <-. now apply get_set_reg_other.
  - eapply path_move; [|exact Path]. apply (stack_write _ RAX). reflexivity.
Qed.

Local Lemma stack_arguments r :
  r <> RSP -> r <> RCX -> address_path r cas_stack_lines r.
Proof.
  intros Stack Flags. unfold cas_stack_lines.
  eapply path_move with (r' := r).
  - intros rt h s u Step. injection Step as <-.
    apply get_set_reg_other. exact Stack.
  - eapply path_move with (r' := r); [apply (stack_write _ RAX); reflexivity|].
    eapply path_move with (r' := r); [apply (stack_write _ RCX); reflexivity|].
    eapply path_move; [|constructor].
    intros rt h s u Step. injection Step as <-. apply get_set_reg_other. exact Flags.
Qed.

Definition argument r := r = RSI \/ r = RDX.

Local Lemma store_arguments rc v r :
  argument r ->
  address_path r (slot_load (rc_cx rc) KThread "rdi" ++
    rload rc v L "c" ++ rlower_load rc v "r8") r.
Proof.
  intros [-> | ->].
  all: apply (path_slot _ _ _ RDI); [reflexivity|discriminate|].
  all: apply (path_load _ _ _ "c" RCX); [auto|reflexivity|reflexivity|discriminate|].
  all: rewrite <- (app_nil_r (rlower_load _ _ _)).
  all: apply (path_lower _ _ _ R8); [reflexivity|discriminate|constructor].
Qed.

Local Lemma exchange_arguments rc e v r :
  argument r ->
  address_path r (origin_store (rc_cx rc) "c" ++ cas_operands rc e v ++ cas_stack_lines) r.
Proof.
  unfold cas_operands. rewrite <- !app_assoc. intros [-> | ->].
  all: apply path_origin; [discriminate|].
  all: apply (path_slot _ _ _ RDI); [reflexivity|discriminate|].
  all: apply (path_load _ _ _ "r8" R8); [auto|reflexivity|reflexivity|discriminate|].
  all: apply (path_lower _ _ _ R9); [reflexivity|discriminate|].
  all: apply (path_load _ _ _ "a" RAX); [auto|reflexivity|reflexivity|discriminate|].
  all: apply (path_lower _ _ _ RCX); [reflexivity|discriminate|].
  all: apply stack_arguments; discriminate.
Qed.

(** ## The two words of the checked pointer

    A load passes the address as its first argument. A store
    and an exchange pass the thread first, so their addresses
    start one register later. *)

Definition atomic_arguments op :=
  match op with
  | CallLoad => Some (atomic_load_symbol,RDI,RSI)
  | CallStore => Some (atomic_store_symbol,RSI,RDX)
  | CallExchange => Some (cas_symbol,RSI,RDX)
  | _ => None
  end.

Local Lemma load_paths cx :
  address_path RAX (atomic_load_setup_lines cx) RDI /\
  address_path RCX (atomic_load_setup_lines cx) RSI.
Proof.
  unfold atomic_load_setup_lines. split.
  - eapply path_move with (r' := RDI).
    + intros rt h s u Step. injection Step as <-. rewrite get_set_reg_same by reflexivity.
      apply wrap_small, get_reg_range.
    + eapply path_move with (r' := RDI).
      * intros rt h s u Step. now injection Step as <-.
      * rewrite <- (app_nil_r (origin_store cx "c")). apply path_origin; [discriminate|constructor].
  - eapply path_move with (r' := RCX).
    + intros rt h s u Step. now injection Step as <-.
    + eapply path_move with (r' := RSI).
      * intros rt h s u Step. injection Step as <-. rewrite get_set_reg_same by reflexivity.
        apply wrap_small, get_reg_range.
      * rewrite <- (app_nil_r (origin_store cx "c")). apply path_origin; [discriminate|constructor].
Qed.

Local Lemma write_paths rest :
  (forall r, argument r -> address_path r rest r) ->
  let moves := ins "mov" "q" [reg "rax"; reg "rsi"] ::
               ins "mov" "q" [reg "rcx"; reg "rdx"] :: rest in
  address_path RAX moves RSI /\ address_path RCX moves RDX.
Proof.
  intros Path moves. unfold moves. split.
  - eapply path_move with (r' := RSI).
    + intros rt h s u Step. injection Step as <-. rewrite get_set_reg_same by reflexivity.
      apply wrap_small, get_reg_range.
    + eapply path_move with (r' := RSI).
      * intros rt h s u Step. now injection Step as <-.
      * apply Path. now left.
  - eapply path_move with (r' := RCX).
    + intros rt h s u Step. now injection Step as <-.
    + eapply path_move with (r' := RDX).
      * intros rt h s u Step. injection Step as <-. rewrite get_set_reg_same by reflexivity.
        apply wrap_small, get_reg_range.
      * apply Path. now right.
Qed.

Lemma atomic_paths rc b index ac off op name addr lower :
  transfer_at rc b index ac off op ->
  atomic_arguments op = Some (name,addr,lower) ->
  exists setup rest,
    rraw_access rc b index ac = setup ++ ins0 "call" [plt name] :: rest /\
    List.length setup = off /\
    address_path RAX setup addr /\ address_path RCX setup lower.
Proof.
  intros Site Args. destruct Site; try discriminate; injection Args as <- <- <-.
  - exists (atomic_load_setup_lines (rc_cx rc)),
      (ins "mov" "q" [reg "rdx"; reg "rcx"] :: rflight_store rc d).
    split; [reflexivity|]. split; [reflexivity|apply load_paths].
  - exists (atomic_moves rc v), []. split; [apply store_call_lines|]. split; [reflexivity|].
    apply write_paths, store_arguments.
  - exists (cas_setup_lines rc e v), (cas_return_lines rc d).
    split; [apply exchange_call_lines|]. split; [reflexivity|].
    unfold cas_setup_lines, cas_moves. rewrite <- !app_assoc.
    apply write_paths, exchange_arguments.
Qed.

(** ## From a call back to its guard

    The two paths have the same length and end at the same
    call. Subtracting that length from the event number recovers
    the start of this visit without any search through the trace. *)

Theorem atomic_entry rt hs entry pre rc b index ac off op name addr lower
    post s tr n out :
  let raw := rraw_access rc b index ac in
  let code := pre ++ raw ++ post in
  let lo := List.length pre in
  let k := n - off in
  let u := at_event s tr k in
  let call := at_event s tr n in
  transfer_at rc b index ac off op ->
  atomic_arguments op = Some (name,addr,lower) ->
  loop_trace rt hs entry code s tr ->
  nth_error tr n = Some (Z.of_nat (lo + off),out) ->
  n = k + off /\ (exists first, nth_error tr k = Some (Z.of_nat lo,first)) /\
  call_helper rt name call = Some out /\
  get_reg S64 addr call = get_reg S64 RAX u /\
  get_reg S64 lower call = get_reg S64 RCX u.
Proof.
  intros raw code lo k u call Site Args Run Seen.
  destruct (atomic_paths _ _ _ _ _ _ _ _ _ Site Args)
    as (setup & rest & Body & Count & Address & Lower).
  fold raw in Body.
  assert (Split : code = pre ++ setup ++ ins0 "call" [plt name] :: (rest ++ post)).
  { unfold code. now rewrite Body, <- app_assoc. }
  subst off.
  destruct (path_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Run Address Split Seen)
    as (i & first & N & At & A).
  destruct (path_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Run Lower Split Seen)
    as (j & _ & M & _ & B).
  assert (K : k = i) by (unfold k; lia). assert (J : j = i) by lia.
  unfold u. rewrite K. rewrite J in B.
  split; [exact N|]. split; [exists first; exact At|]. split; [|exact (conj A B)].
  assert (Line : nth_error code (lo + List.length setup) = Some (ins0 "call" [plt name])).
  { unfold lo. rewrite Split, (app_assoc pre setup _), <- length_app,
      nth_error_app2 by lia. now rewrite Nat.sub_diag. }
  destruct (loop_event_step _ _ _ _ _ _ _ _ _ _ _ _ Run Seen Line) as [action Step].
  assert (Other : name <> "filc_optimized_access_check_fail")
    by (destruct op; try discriminate; injection Args as <- _ _; discriminate).
  fold (ins0 "call" [plt name]) in Step. rewrite procedure_helper in Step by exact Other.
  unfold call, at_event. destruct (call_helper _ _ _) in Step |- *; [|discriminate].
  now injection Step as _ <-.
Qed.

(** We now have the permission for exactly the address passed
    to the helper. The guard can cover a larger span than this
    one pointer. No contract about the helper's return registers
    is needed. *)
Theorem atomic_authorized rt hs entry pre rc b index ac off op name addr lower
    side size rights al post s tr n out :
  let cx := rc_cx rc in
  let raw := rraw_access rc b index ac in
  let prefix := guard_lines cx side size rights al in
  let code := pre ++ prefix ++ raw ++ post in
  let lo := List.length pre + List.length prefix in
  let x := transfer_type op in
  let need := transfer_rights op in
  let k := n - off in
  let j := guard_start k prefix in
  let u := at_event s tr j in
  let call := at_event s tr n in
  transfer_at rc b index ac off op ->
  atomic_arguments op = Some (name,addr,lower) ->
  loop_trace rt hs entry code s tr ->
  nth_error tr n = Some (Z.of_nat (lo + off),out) ->
  n = k + off /\ (exists first, nth_error tr k = Some (Z.of_nat lo,first)) /\
  call_helper rt name call = Some out /\
  forall failure m a base c,
    guarded rt (flags_from hs j (List.length pre)) u prefix raw failure
      m a base c size rights al x need ->
    List.length prefix <= k /\
    (exists start, nth_error tr j = Some (Z.of_nat (List.length pre),start)) /\
    get_reg S64 addr call = a /\ get_reg S64 lower call = base /\
    access_res m a c size rights al = Some ok /\
    access_res m (get_reg S64 addr call) c 8 need 8 = Some ok.
Proof.
  intros cx raw prefix code lo x need k j u call Site Args Run Seen.
  assert (Body : loop_trace rt hs entry ((pre ++ prefix) ++ raw ++ post) s tr) by (now rewrite <- app_assoc).
  unfold lo in Seen. rewrite <- length_app in Seen.
  destruct (atomic_entry rt hs entry (pre ++ prefix) rc b index ac off op name
    addr lower post s tr n out Site Args Body Seen)
    as (Count & [first At] & Helper & A & B).
  rewrite length_app in At.
  split; [exact Count|]. split; [exists first; exact At|]. split; [exact Helper|].
  intros failure m a base c Guard.
  destruct (visit_authorized rt hs entry pre cx side size rights al raw post
    s tr k first failure m a base c x need Run At Guard)
    as (Earlier & Start & Pass & H & L & _ & Permission).
  split; [exact Earlier|]. split; [exact Start|].
  fold k call in A, B. rewrite A, B. split; [exact H|]. split; [exact L|].
  split; [exact Pass|]. unfold x in Permission. destruct op; exact Permission.
Qed.

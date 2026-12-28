(** In an AMD64 loop the machine may execute a [[raw-access|raw
    access]] many times. A load reads the object immediately.
    A store can first load its source, and a [[cas|compare-and-exchange]]
    saves the address before loading two operands.

    We start at one visit to the instruction that touches the
    object. We find the corresponding entry into the raw sequence
    and show that the memory operand uses the address in [%rax]
    at that entry. A failed operand load cannot lead to such a
    visit, so the proof needs no assumption about the frame. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Text Asm Plan Layout EmitOps EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopTrace Amd64LoopPredecessor Amd64RawLoad Amd64RawStore Amd64CmpXchg
  Amd64CmpXchgAllocated.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The memory operand

    Integer loads and stores use the address in [%rax].
    The locked comparison uses [%rdx] because its expected
    value has to occupy [%rax]. We count the preceding moves
    to find the instruction in the emitted lines. *)

Definition integer_payload ac :=
  match ac with
  | ALoad _ k t _ _ => integer_load t k
  | AStore w _ _ _ => integer_store_size w
  | ACas _ k t _ _ _ _ => integer_cas t k
  | _ => None
  end.

Definition payload_offset rc ac :=
  match ac with
  | AStore w _ v _ => Nat.pred (List.length (rraw_store rc w v))
  | ACas _ k _ _ _ e n => List.length (cas_setup rc k e n)
  | _ => 0
  end.

Definition payload_register ac :=
  match ac with ACas _ _ _ _ _ _ _ => RDX | _ => RAX end.

(** ## Following the address through moves

    A path consists entirely of instructions. A label could let
    a jump skip part of a path. Without one, the preceding line
    must have executed on the very same visit to this instruction. *)

Inductive address_path : gpr -> list line -> gpr -> Prop :=
| path_nil r : address_path r [] r
| path_move r r' last op suffix args rest :
    (forall rt h s u, procedure_step rt h (Ins op suffix args) s = Some (Continue None,u) ->
       get_reg S64 r' u = get_reg S64 r s) ->
    address_path r' rest last ->
    address_path r (Ins op suffix args :: rest) last.

Lemma path_entry rt hs entry code s trace r moves last pre rest n out :
  loop_trace rt hs entry code s trace ->
  address_path r moves last -> code = pre ++ moves ++ rest ->
  nth_error trace n = Some (Z.of_nat (List.length pre + List.length moves),out) ->
  exists k first, n = k + List.length moves /\
    nth_error trace k = Some (Z.of_nat (List.length pre),first) /\
    get_reg S64 last (state_after s (firstn n trace)) =
    get_reg S64 r (state_after s (firstn k trace)).
Proof.
  intros Run Path. revert pre n out.
  induction Path as [r|r mid last op suffix args moves Step Tail IH]; intros pre n out Code Visit.
  - cbn [List.length] in Visit |- *. rewrite Nat.add_0_r in Visit.
    exists n, out. rewrite Nat.add_0_r. auto.
  - set (l := Ins op suffix args).
    assert (Split : code = (pre ++ [l]) ++ moves ++ rest).
    { rewrite <- app_assoc. exact Code. }
    assert (Next : List.length (pre ++ [l]) = S (List.length pre)).
    { rewrite List.length_app. cbn. lia. }
    specialize (IH _ n out Split). rewrite Next in IH. cbn [List.length] in Visit.
    rewrite Nat.add_succ_r in Visit.
    destruct (IH Visit) as [j [v [At [Prev Address]]]].
    assert (Line : nth_error code (List.length pre) = Some l).
    { rewrite Code, nth_error_app2 by lia. now rewrite Nat.sub_diag. }
    destruct (loop_predecessor _ _ _ _ _ _ _ _ _ _ _ _ Run Prev Line)
      as [k [first [-> [Event Go]]]].
    exists k, first. split; [cbn; lia|]. split; [exact Event|].
    rewrite Address, (state_after_event _ _ _ _ _ Event). exact (Step _ _ _ _ Go).
Qed.

(** An integer store can load a spilled value, and a locked
    exchange can load two. The machine leaves all bytes and
    their mappings intact through those moves. We keep this
    condition separate because a call can pass arguments on
    the stack and still preserve an address in a register. *)
Definition preserves_memory l :=
  forall rt h s u, procedure_step rt h l s = Some (Continue None,u) ->
    bytes u = bytes s /\ mapped u = mapped s.

Definition memory_path := Forall preserves_memory.

(** A move into a register can read another register, a
    constant, a spill or a linked word. A successful move
    preserves every other register and all memory. *)
Local Lemma move_keeps z suffix src dst g r :
  (z = S32 /\ suffix = "l" \/ z = S64 /\ suffix = "q") ->
  sized_register z (reg dst) = Some g -> r <> g ->
  (forall rt h s, extra_step rt h (ins "mov" suffix [src; reg dst]) s = None) ->
  forall rt h s u, procedure_step rt h (ins "mov" suffix [src; reg dst]) s =
    Some (Continue None,u) -> get_reg S64 r u = get_reg S64 r s /\
    bytes u = bytes s /\ mapped u = mapped s.
Proof.
  intros Kind R Other Extra rt h s u.
  assert (Case : shared_line (ins "mov" suffix [src; reg dst]) \/
    exists e, src = ORip e /\ suffix = "q" /\ z = S64).
  { destruct Kind as [[-> ->]|[-> ->]]; destruct src;
      first [left; intros rt' h' s'; reflexivity | right; eexists; now repeat split]. }
  destruct Case as [Shared|(e & -> & -> & ->)].
  2: { cbn [procedure_step ins reg]. rewrite R.
       destruct (rip_word _ _); [|discriminate].
       destruct (accessible _ _ _); [|discriminate]. intro Step. injection Step as <-.
       split; [now apply get_set_reg_other|now split]. }
  assert (Move : check_step h (ins "mov" suffix [src; reg dst]) s =
    match decode_move z src (reg dst) with
    | Some i =>
        match step h i s with Next v => Some (None,v) | Fault _ => None end
    | None => None
    end).
  { destruct Kind as [[-> ->]|[-> ->]]; reflexivity. }
  rewrite Shared. unfold flow_step. rewrite Move, Extra. unfold decode_move. rewrite R. cbn [memory_operand reg].
  destruct (memory_operand src) as [a|].
  - cbn [step]. destruct (accessible _ _ _); [|discriminate].
    intros H. injection H as <-. split; [now apply get_set_reg_other|now split].
  - destruct (sized_source z src); [|discriminate].
    intros H. injection H as <-. split; [now apply get_set_reg_other|now split].
Qed.

(** Wide constants use a separate mnemonic. Loading a symbol
    instead asks the linker for its address. Both forms preserve
    the register carrying the object's address. *)
Local Lemma wide_keeps n dst g r :
  sized_register S64 (reg dst) = Some g -> r <> g ->
  forall rt h s u, procedure_step rt h (ins "movabs" "q" [imm n; reg dst]) s =
    Some (Continue None,u) -> get_reg S64 r u = get_reg S64 r s /\
    bytes u = bytes s /\ mapped u = mapped s.
Proof.
  intros R Other rt h s u.
  assert (D : decode_line (ins "movabs" "q" [imm n; reg dst]) =
    if wide_immediate_fits n then Some (IMov S64 (SImm n) g) else None).
  { transitivity (decode_wide_move S64 (imm n) (reg dst)); [reflexivity|].
    unfold decode_wide_move, imm. now rewrite R. }
  cbn [procedure_step ins]. unfold flow_step. cbn [check_step ins]. rewrite D.
  destruct (wide_immediate_fits n); [|discriminate].
  intros H. injection H as <-. split; [now apply get_set_reg_other|now split].
Qed.

Local Lemma memory_move_path r rest last op suffix args :
  (forall rt h s u, procedure_step rt h (Ins op suffix args) s =
    Some (Continue None,u) ->
    get_reg S64 r u = get_reg S64 r s /\ bytes u = bytes s /\ mapped u = mapped s) ->
  address_path r rest last ->
  address_path r (Ins op suffix args :: rest) last /\ memory_path [Ins op suffix args].
Proof.
  intros Move Path. split.
  - eapply path_move; [|exact Path]. intros rt h s u Run. exact (proj1 (Move _ _ _ _ Run)).
  - constructor; [|constructor]. intros rt h s u Run. exact (proj2 (Move _ _ _ _ Run)).
Qed.

Lemma path_load_memory rc v k dst g r rest last :
  (k = W \/ k = L) ->
  sized_register S32 (reg (reg32 dst)) = Some g ->
  sized_register S64 (reg (reg64 dst)) = Some g -> r <> g ->
  address_path r rest last -> address_path r (rload rc v k dst ++ rest) last /\
  memory_path (rload rc v k dst).
Proof.
  intros K R32 R64 Other Path. destruct v as [n|n|n].
  3: { cbn [rload app]. eapply memory_move_path; [|exact Path].
       intros rt h s u. cbn [procedure_step ins]. unfold flow_step.
       change (match symbolic_address rt (name_text n) (reg64 dst) s with
         | Some (target,t,[]) => Some (Continue target,t) | _ => None end =
         Some (Continue None,u) -> get_reg S64 r u = get_reg S64 r s /\
         bytes u = bytes s /\ mapped u = mapped s).
       unfold symbolic_address. rewrite R64. destruct (symbol_address rt (name_text n));
         [|discriminate]. intros H. injection H as <-. split; [now apply get_set_reg_other|now split]. }
  all: destruct K as [-> | ->]; cbn [rload class_half class_suffix reg_name load_const_reg].
  all: unfold with_slot; repeat match goal with
       | |- context [match nm_find ?x ?m with _ => _ end] => destruct (nm_find x m)
       | |- context [match slot ?cx ?k with _ => _ end] => destruct (slot cx k)
       | |- context [if ?c then _ else _] => destruct c
       end; cbn [app todo].
  all: eapply memory_move_path; [|exact Path].
  all: first [apply (move_keeps S32 _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) R32 Other);
                intros; reflexivity
             |apply (move_keeps S64 _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) R64 Other);
                intros; reflexivity
             |eapply wide_keeps; [exact R64|exact Other]
             |intros; discriminate].
Qed.

Lemma path_load rc v k dst g r rest last :
  (k = W \/ k = L) ->
  sized_register S32 (reg (reg32 dst)) = Some g ->
  sized_register S64 (reg (reg64 dst)) = Some g -> r <> g ->
  address_path r rest last -> address_path r (rload rc v k dst ++ rest) last.
Proof.
  intros K R32 R64 Other Path.
  exact (proj1 (path_load_memory rc v k dst g r rest last K R32 R64 Other Path)).
Qed.

(** The address moves from [%rax] to [%rdx] before the expected
    value can overwrite the accumulator. The two operand loads
    leave [%rdx] untouched. *)
Lemma cas_path_memory rc k e n :
  (k = W \/ k = L) -> address_path RAX (cas_setup rc k e n) RDX /\
    memory_path (cas_setup rc k e n).
Proof.
  intro K. unfold cas_setup. cbn [app].
  destruct (path_load_memory rc n k "c" RCX RDX [] RDX K eq_refl eq_refl
    ltac:(discriminate) (path_nil RDX)) as [LoadC KeepC].
  rewrite app_nil_r in LoadC.
  destruct (path_load_memory rc e k "a" RAX RDX _ RDX K eq_refl eq_refl
    ltac:(discriminate) LoadC) as [LoadA KeepA].
  split.
  - eapply path_move; [|exact LoadA].
    intros rt h s u H. injection H as <-. rewrite get_set_reg_same by lia.
    apply wrap_small, get_reg_range.
  - constructor.
    + intros rt h s u H. injection H as <-. now split.
    + apply Forall_app. auto.
Qed.

Lemma cas_path rc k e n :
  (k = W \/ k = L) -> address_path RAX (cas_setup rc k e n) RDX.
Proof. intro K. exact (proj1 (cas_path_memory rc k e n K)). Qed.

(** ## Decoding the payload line

    We recover the width and the memory operand from the emitted
    instruction itself. An extending load reads its source width.
    Immediate stores and locked exchanges use the extra operand
    forms of the procedure runner. *)

Definition decoded_payload l : option (size * address) :=
  match decode_line l with
  | Some (ILoad z a _) | Some (ILoadExt _ z _ a _) | Some (IStore z _ a) => Some (z,a)
  | None =>
      match l with
      | Ins op (Some suffix) [OImm (ELit (LInt _)); OMem d b] =>
          if String.eqb op "mov" then
            match suffix_size suffix, memory_operand (OMem d b) with
            | Some z, Some a => Some (z,a)
            | _, _ => None
            end
          else None
      | Ins op (Some suffix) [OReg r; OMem d b] =>
          if String.eqb op "lock cmpxchg" then
            match suffix_size suffix, memory_operand (OMem d b) with
            | Some z, Some a =>
                match sized_register z (reg r) with Some _ => Some (z,a) | None => None end
            | _, _ => None
            end
          else None
      | _ => None
      end
  | _ => None
  end.

Definition payload_route_memory z offset base lines :=
  exists moves op suffix args rest,
    lines = moves ++ Ins op suffix args :: rest /\
    List.length moves = offset /\ address_path RAX moves base /\ memory_path moves /\
    decoded_payload (Ins op suffix args) = Some (z,mkAddress base 0).

Local Lemma load_route rc t k d z :
  integer_load t k = Some z -> payload_route_memory z 0 RAX (rraw_load rc t k d).
Proof.
  intro Width. unfold payload_route_memory, rraw_load. exists [].
  destruct t as [| | | |[]], k; cbn [integer_load] in Width;
    try discriminate; injection Width as <-;
    destruct (nm_find d (rc_reg rc)) as [[]|];
    eexists _, _, _, _; repeat split; try constructor.
Qed.

Local Lemma direct_store_route op suffix args z :
  decoded_payload (Ins op suffix args) = Some (z,mkAddress RAX 0) ->
  payload_route_memory z 0 RAX [Ins op suffix args].
Proof.
  intro Decoded. exists [], op, suffix, args, []. repeat split; [constructor|constructor|exact Decoded].
Qed.

Lemma staged_store_route rc w k v z :
  integer_store_size w = Some z -> (k = W \/ k = L) ->
  let lines := rload rc v k "d" ++ store_insn w "d" in
  payload_route_memory z (Nat.pred (List.length lines)) RAX lines.
Proof.
  intros Width K lines.
  destruct (path_load_memory rc v k "d" RDX RAX [] RAX K eq_refl eq_refl
    ltac:(discriminate) (path_nil RAX)) as [Path Keep].
  rewrite app_nil_r in Path.
  unfold lines, payload_route_memory. exists (rload rc v k "d"). rewrite List.length_app.
  destruct w; try discriminate Width; injection Width as <-;
    eexists _, _, _, _; repeat split; try exact Path; try exact Keep; try reflexivity;
    change (List.length (rload rc v k "d") = Nat.pred (List.length (rload rc v k "d") + 1)); lia.
Qed.

Local Lemma store_route rc w v z :
  integer_store_size w = Some z ->
  let lines := rraw_store rc w v in
  payload_route_memory z (Nat.pred (List.length lines)) RAX lines.
Proof.
  intro Width. destruct v as [n|i|g], w; try discriminate Width;
    injection Width as <-; cbn [rraw_store width_value_class width_suffix].
  all: repeat match goal with
       | |- context [match nm_find ?x ?m with _ => _ end] => destruct (nm_find x m) as [[]|]
       | |- context [match integer_immediate ?b ?n with _ => _ end] => destruct (integer_immediate b n)
       end.
  all: first [apply direct_store_route; reflexivity
             |apply staged_store_route; [reflexivity|auto]].
Qed.

Local Lemma exchange_route rc t k d e n z :
  integer_cas t k = Some z ->
  payload_route_memory z (List.length (cas_setup rc k e n)) RDX (rraw_cas rc t k d e n).
Proof.
  intro Width. assert (K : k = W \/ k = L).
  { destruct t as [| |[]], k; try discriminate Width; auto. }
  destruct (cas_path_memory rc k e n K) as [Path Keep].
  exists (cas_setup rc k e n).
  unfold rraw_cas, cas_setup.
  destruct t as [| |[]], k; cbn [integer_cas integer_load] in Width;
    try discriminate; injection Width as <-;
    eexists _, _, _, _; split.
  all: first [rewrite <- !app_assoc; reflexivity | repeat split; first [reflexivity|exact Path|exact Keep]].
Qed.

Lemma payload_layout_memory rc b index ac z :
  integer_payload ac = Some z ->
  payload_route_memory z (payload_offset rc ac) (payload_register ac) (rraw_access rc b index ac).
Proof.
  destruct ac; try discriminate.
  - apply load_route.
  - apply store_route.
  - apply exchange_route.
Qed.

Definition payload_route z offset base lines :=
  exists moves op suffix args rest,
    lines = moves ++ Ins op suffix args :: rest /\
    List.length moves = offset /\ address_path RAX moves base /\
    decoded_payload (Ins op suffix args) = Some (z,mkAddress base 0).

Lemma payload_layout rc b index ac z :
  integer_payload ac = Some z ->
  payload_route z (payload_offset rc ac) (payload_register ac) (rraw_access rc b index ac).
Proof.
  intro Width. destruct (payload_layout_memory rc b index ac z Width)
    as (moves & op & suffix & args & rest & Body & Count & Path & _ & Decoded).
  exists moves,op,suffix,args,rest. auto.
Qed.

(** The two indices count instructions in the trace and lines
    in the code respectively. Their difference stays fixed from
    the first raw instruction through the access. This selects
    the correct entry even if a loop returns to the same lines. *)
Theorem loop_operand rt hs entry code s trace rc b index ac z pre post n out :
  integer_payload ac = Some z ->
  code = pre ++ rraw_access rc b index ac ++ post ->
  loop_trace rt hs entry code s trace ->
  nth_error trace n = Some (Z.of_nat (List.length pre + payload_offset rc ac),out) ->
  exists k first, n = k + payload_offset rc ac /\
    nth_error trace k = Some (Z.of_nat (List.length pre),first) /\
    get_reg S64 (payload_register ac) (state_after s (firstn n trace)) =
    get_reg S64 RAX (state_after s (firstn k trace)).
Proof.
  intros Width Code Run Visit.
  destruct (payload_layout rc b index ac z Width)
    as (moves & op & suffix & args & rest & Lines & Count & Path & _).
  rewrite Lines, <- app_assoc in Code. rewrite <- Count in Visit |- *.
  exact (path_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Run Path Code Visit).
Qed.

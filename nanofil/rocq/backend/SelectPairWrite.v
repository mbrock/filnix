(** Storing a pointer changes two places in memory. The processor
    first records the start of the target object in the collector's
    [[aux]] array. It then writes the address into the field that
    the program checked. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64File Amd64NativeHeap Amd64Checks
  Amd64PointerCheck Amd64Published Located LocatedAllocation SelectRep SelectFile SelectFootprint
  SelectRetained SelectScalar SelectTerms SelectMoves SelectShadow Gimso.
From Backend Require Amd64IntegerPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Pair.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma lower_write u aux delta :
  let slot := aux + delta in
  get_reg S64 RDX u = aux -> get_reg S64 R8 u = wrap S64 delta ->
  0 <= slot < size_modulus S64 -> accessible S64 slot u = true ->
  FileCall.owned c (lc_mem l) u slot 8 Write ->
  moves a c lo l u [ins "mov" "q" [reg "rsi";mem_index 0 "rdx" "r8"]]
    (set_bytes (write_at S64 (bytes u) slot (get_reg S64 RSI u)) u).
Proof.
  intros slot D I Range Access Own.
  assert (At : indexed_target (mkAddress RDX 0) R8 u = slot).
  { unfold indexed_target,effective_address. cbn [address_base address_displacement].
    now rewrite Z.add_0_r,D,I,wrap_add_l,wrap_add_r,wrap_small by assumption. }
  eexists _,_,_. split; [reflexivity|]. split.
  - exists (Basic (IndexedStore (mkAddress RDX 0) R8 RSI)). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch. cbn [attempted touches] in Touch.
    rewrite At in Touch. injection Touch as <- <- <-. now left.
  - intros h pc. unfold file_step. cbn [local_call extra_decode helper_form is_ret].
    assert (Decode : audit_decode (Ins "mov" (Some "q") [reg "rsi";mem_index 0 "rdx" "r8"]) =
      Some (IndexedStore (mkAddress RDX 0) R8 RSI)) by reflexivity.
    rewrite (audit_decode_sound rt h _ _ u Decode). cbn [audit_step]. now rewrite At,Access.
Qed.

Lemma address_write u :
  let x := get_reg S64 RAX u in let lf := lc_frame l in
  accessible S64 x u = true ->
  access_through (view (lo_place lo (lf_fn lf)) (lf_store lf)) (lc_mem l) (next_uses (lf_at lf)) x 8 Write ->
  moves a c lo l u [ins "mov" "q" [reg "r9";mem 0 "rax"]]
    (set_bytes (write_at S64 (bytes u) x (get_reg S64 R9 u)) u).
Proof.
  intros x lf Access Through.
  assert (At : effective_address (mkAddress RAX 0) u = x).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r. apply wrap_small,get_reg_range. }
  eexists _,_,_. split; [reflexivity|]. split.
  - exists (Basic (Ordinary (IStore S64 R9 (mkAddress RAX 0)))). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch.
    change (Some (effective_address (mkAddress RAX 0) u,8,Write) = Some (p,n,r)) in Touch.
    rewrite At in Touch. injection Touch as <- <- <-. right. right.
    split; [reflexivity|]. split; [reflexivity|now left].
  - intros h pc. unfold file_step. cbn [local_call extra_decode helper_form is_ret].
    assert (Decode : audit_decode (Ins "mov" (Some "q") [reg "r9";mem 0 "rax"]) =
      Some (Ordinary (IStore S64 R9 (mkAddress RAX 0)))) by reflexivity.
    rewrite (audit_decode_sound rt h _ _ u Decode). cbn [audit_step Amd64Step.step]. now rewrite At,Access.
Qed.

(** The address write needs no information from the shadow word that
    the first move just replaced. It uses the original pointer and the
    mapping, which the first move leaves intact. *)
Theorem pair_write w md v K ro arrays base cap u p raw :
  let x := get_reg S64 RAX u in let lf := lc_frame l in
  let slot := arrays base + (x-addr base) in
  let mid := set_bytes (write_at S64 (bytes u) slot (get_reg S64 RSI u)) u in
  retained_on w md c l v K ro arrays -> lower_on K (lc_mem l) ro v (addr base) cap ->
  cap = object_cap base (ro base) ->
  access_res (lc_mem l) x cap 8 Write 8 = Some ok -> arrays base <> 0 ->
  bytes u = bytes v -> mapped u = mapped v -> get_reg S64 RDX u = arrays base ->
  get_reg S64 R8 u = wrap S64 (x-addr base) -> In p (next_uses (lf_at lf)) ->
  lookup p (view (lo_place lo (lf_fn lf)) (lf_store lf)) = Some (WPtr (mkPtr raw cap)) ->
  moves a c lo l u [ins "mov" "q" [reg "rsi";mem_index 0 "rdx" "r8"]] mid /\
  moves a c lo l mid [ins "mov" "q" [reg "r9";mem 0 "rax"]]
    (set_bytes (write_at S64 (bytes mid) x (get_reg S64 R9 u)) mid).
Proof.
  intros x lf slot mid State Root Identity Pass NZ Bytes Map Aux Index Use Input.
  pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  destruct (retained_range _ _ _ _ _ _ _ _ 8 _ _ Heap Root ltac:(lia) Pass)
    as (id & obj & Same & Keep & Found & Low & High & Cap).
  assert (id = base) by exact (cap_identity _ _ _ _ (eq_trans (eq_sym Cap) Identity)). subst id.
  assert (Pos : pointer_position (addr base) obj x) by (split; [exact Low|split; [exact High|exact (access_aligned _ _ _ _ _ _ Pass)]]).
  pose proof (shadows_on _ _ _ _ _ Heap _ _ Keep Found x Pos) as Shadow.
  unfold shadow_on in Shadow. destruct (Z.eqb_spec (arrays base) 0); [contradiction|].
  destruct Shadow as (Lo & Hi & M & _). split.
  - apply (lower_write u (arrays base) (x-addr base) Aux Index); [unfold slot; lia|unfold accessible; now rewrite Map|].
    exact (shadow_owned _ _ _ _ _ _ _ _ _ _ _ 8 _ _ u State Root Identity (Z.le_refl _) Pass NZ Bytes Map).
  - apply (address_write mid).
    + change (accessible S64 x u = true). unfold accessible. rewrite Map.
      exact (proj1 (retained_load _ _ _ _ _ _ _ _ _ _ _ S64 Heap Root (Z.le_refl _) Pass)).
    + exists p,raw,cap. split; [exact Use|]. split; [exact Input|].
      eapply retained_grants; [exact Heap|exact Root|lia|].
      exact (Amd64IntegerPair.integer_access_ok _ _ _ _ Write _ 8 Write (Z.le_refl _) eq_refl Pass).
Qed.
End Pair.

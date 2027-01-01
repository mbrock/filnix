(** The caller may load any pointer, including a pointer to freed
    storage. Its retained [[lower]] tells us which header the processor
    may read. The IR checks the original capability even when the
    collector has redirected the lower to the free singleton. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64AuditDecode Amd64AuditEffect Amd64File Amd64Checks Amd64Aux Amd64NativeHeap
  Located LocatedAllocation Gimso SelectRep SelectFile SelectFootprint SelectRetained SelectScalar
  SelectCompare SelectNotFunction SelectTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma failed_check ge lo f st locals cs b rest j m fuel q p addr cap :
  lookup p (view (lo_place lo f) st) = Some (WPtr (mkPtr addr cap)) ->
  function_check_res ge (mkPtr addr cap) = Some (RTrap NotAFunction) ->
  lfinal ge lo (cursor f st locals cs b (Let q F CheckFunction [Tmp p] :: rest) j m fuel)
    (Semantics.Trap NotAFunction).
Proof.
  intros Value Bad. exists st. split; [apply loses_same|].
  unfold final,Semantics.step. cbn -[lookup view function_check_res]. rewrite Value.
  cbn -[function_check_res]. now rewrite Bad.
Qed.

Lemma data_header K m ro arrays v lw cap : heap_on K m ro arrays v ->
  lower_on K m ro v lw cap -> data_cap cap -> lw <> 0 ->
  exists obj flag, header_at (set_reg S64 RCX lw v) lw obj flag.
Proof.
  intros Heap [[[Root Live]|(b & obj & Found & _ & _ & Eq & Cases)]|[(n & Eq & _)|[(d & Eq & _)|(k & i & Eq & _)]]] [Data [Outside Handles]] NZ.
  - destruct Root as [|b obj Found]; [contradiction|]. destruct Live as [Eq|Keep]; [destruct (ro b); discriminate|].
    destruct Keep as (i & E & Keep). assert (i = b) by (unfold object_cap in E; destruct (ro i),(ro b); congruence). subst i.
    exists obj,(ro b). now apply (headers_on _ _ _ _ _ Heap).
  - destruct Cases as [[-> H]|[_ [H _]]]; do 2 eexists; exact H.
  - exact (False_rect _ (Data n Eq)).
  - exact (False_rect _ (Outside d Eq)).
  - exact (False_rect _ (Handles k i Eq)).
Qed.

(** A live function pointer already has a row in the runtime's table,
    even if it arrived as an argument. Neither a data object nor the
    marker for freed storage can supply a function capability. *)
Lemma pinned_function w K m ro v lw n : SelectRuntime.home_lower w K m ro v lw (Fn n) ->
  SelectRuntime.function_lower w n = Some lw.
Proof.
  intros [[(Root & _)|(b & obj & _ & _ & _ & Eq & _)]|[(g & Eq & Pin & _)|[(d & Eq & _)|(k & i & Eq & _)]]].
  - inversion Root as [|b]; subst. destruct (ro b); discriminate.
  - destruct (ro b); discriminate.
  - now injection Eq as ->.
  - discriminate.
  - discriminate.
Qed.

(** An address with a function capability still fails if it points
    past the start of the function object. The link must associate
    the capability's name with the same address in both machines. *)
Section Guard.
Variable own : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop.
Hypothesis grant_header : forall c m u a n, header_read m u a n -> own c m u a n Read.
Theorem rejected_operand_with {rt code} (a : addresses rt code) w md c ge lo l v K ro arrays u cap
    (NotOpaque : forall b, cap <> OpaqueFn b) :
  let lw := get_reg S64 RCX u in let addr := get_reg S64 RAX u in
  retained_on w md c l v K ro arrays -> lower_on K (lc_mem l) ro v lw cap ->
  linked_lower rt ro lw cap -> guard_operand lo l lw cap -> bytes u = bytes v -> mapped u = mapped v ->
  (forall n, cap = Fn n -> function_pointer ge n = Some (mkPtr lw (Fn n))) ->
  function_check_res ge (mkPtr addr cap) = Some (RTrap NotAFunction) -> rejected_with a c lo l own u.
Proof.
  intros lw addr Held Root Link Current Bytes Map Global Bad. unfold rejected_with. fold lw addr. intro NZ.
  pose proof (retained_heap _ _ _ _ _ _ _ _ Held) as Heap.
  assert (Low : 8 <= lw) by (destruct (lower_range_on _ _ _ _ _ _ _ Heap Root) as [[E _]|[E _]]; lia).
  split; [exact Low|].
  assert (Addr : forall h, effective_address (mkAddress RCX (-8)) (set_flags h (binary_flags BTest S64 lw lw) u) = lw-8).
  { intro h. change (wrap S64 (lw + -8) = lw-8). pose proof (get_reg_range S64 RCX u). fold lw in H.
    rewrite wrap_small; [ring|lia]. }
  destruct (lower_kind _ _ _ _ _ _ Root) as [Data|[(n & -> & Range & _ & _ & _ & Access & Word)|[(Eq & _)|(k & i & Eq & Lower & Handle)]]].
  3: { exact (False_rect _ (NotOpaque _ Eq)). }
  3: { destruct (special_headers _ _ _ _ _ Heap k i Handle) as ((_ & _ & _ & Access) & _ & _ & Tag).
       split; [unfold accessible; rewrite Map,Lower; exact Access|]. split.
       - intro h. exists (Basic (Ordinary (ILoad S64 (mkAddress RCX (-8)) RDX))). split; [reflexivity|].
         intros p z r Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-. rewrite Addr.
         destruct (checked_read rt lo l lw cap (lw-8) 8 Current ltac:(now exists k,i) ltac:(auto)) as [Named|Operand].
         + right. left. right. right. now right.
         + right. right. split; [reflexivity|]. split; [reflexivity|]. right. right. now right.
       - left. rewrite Bytes,Lower,Tag. destruct k; discriminate. }
  - destruct (data_header _ _ _ _ _ _ _ Heap Root Data NZ) as (obj & flag & Header).
    split; [unfold accessible; rewrite Map; exact (aux_mapped _ _ _ _ Header)|]. split.
    + intro h. exists (Basic (Ordinary (ILoad S64 (mkAddress RCX (-8)) RDX))). split; [reflexivity|].
      intros p z r Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-. rewrite Addr.
      destruct (header_owned_with own grant_header rt w md c l v K ro arrays lw cap (set_flags h (binary_flags BTest S64 lw lw) u)
        (lw-8) 8 Held Root Link Data NZ Bytes Map ltac:(lia) ltac:(lia) ltac:(lia)) as [Own|Singleton].
      * now left.
      * right. left. right. now left.
    + left. pose proof (data_tag _ _ _ _ Header) as Tag. rewrite bytes_set_reg in Tag.
      rewrite Bytes,Tag. discriminate.
  - split; [unfold accessible; rewrite Map; exact Access|]. split.
    + intro h. exists (Basic (Ordinary (ILoad S64 (mkAddress RCX (-8)) RDX))). split; [reflexivity|].
      intros p z r Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-. rewrite Addr.
      right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|]. exists n,(lw-16).
      split; [exact (proj2 Link n eq_refl)|]. right. left. cbn [access_address]. lia.
    + right. rewrite Bytes,Word,aux_mask,Z.mod_add,Z.mod_small by lia.
      intro E. unfold function_check_res in Bad. cbn [ptr_cap] in Bad. rewrite (Global n eq_refl) in Bad.
      cbn [ptr_addr] in Bad. rewrite E,Z.eqb_refl in Bad. discriminate.
Qed.
End Guard.
Definition rejected_operand {rt code} (a : addresses rt code) := rejected_operand_with FileCall.owned file_header a.

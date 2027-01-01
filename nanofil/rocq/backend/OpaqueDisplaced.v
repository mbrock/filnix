(** An unnamed function has a readable header. If pointer arithmetic
    changes its address, the last comparison fails before the caller
    reads the signature. The [[lower]] still names the original header. *)
From Backend Require Import SelectNotFunction SelectScalar SelectRejected SelectRetained SelectFragment SelectCompare SelectDriver Regs Emit SelectFastWindow SelectFastSetup SelectPacket SelectReturn SelectLayout Amd64Labels.
From Backend Require SelectRuntime SelectDynamicForm.
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64File Amd64Checks Amd64Aux Located Gimso SelectRep SelectFile SelectSpill
  SelectALU SelectFootprint SelectTerms SelectMoves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Guard.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Variable own : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop.

Lemma displaced u b :
  get_reg S64 RCX u = b -> function_header u b -> guard_operand lo l b (OpaqueFn b) ->
  (rejected_with a c lo l own u <-> get_reg S64 RAX u <> b).
Proof.
  intros Lower (Range & _ & _ & _ & Access & Word) Current.
  unfold rejected_with. rewrite Lower. cbn zeta. rewrite Word,aux_mask,Z.mod_add,Z.mod_small by lia.
  rewrite (Z.mul_comm 131),(type_bits b 131 ltac:(lia)).
  split.
  - intro Reject. destruct (Reject ltac:(lia)) as (_ & _ & _ & [Tag|Diff]); [now elim Tag|exact Diff].
  - intros Diff _. split; [lia|]. split; [exact Access|]. split; [|now right].
    intro h. exists (Basic (Ordinary (ILoad S64 (mkAddress RCX (-8)) RDX))). split; [reflexivity|].
    intros p n r Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
    assert (Addr : effective_address (mkAddress RCX (-8)) (set_flags h (binary_flags BTest S64 b b) u) = b-8).
    { change (wrap S64 (get_reg S64 RCX u + -8) = b-8). rewrite Lower,wrap_small; [ring|change (0 <= b + -8 < 2^64); lia]. }
    right. right. split; [reflexivity|]. split; [reflexivity|]. right. right. right.
    destruct (Current (or_intror eq_refl)) as (q & x & Check & Value).
    split; [reflexivity|]. exists q,x,(OpaqueFn b),b. split; [exact Check|]. split; [exact Value|].
    split; [now right|]. left. split; [reflexivity|right; exact Addr].
Qed.

Theorem reject_displaced {result : FileCall.exit_contract} ge fail dst pc u b :
  label_pc code fail = Some dst -> get_reg S64 RCX u = b -> function_header u b ->
  guard_operand lo l b (OpaqueFn b) -> get_reg S64 RAX u <> b ->
  function_check_res ge (mkPtr (get_reg S64 RAX u) (OpaqueFn b)) = Some (RTrap NotAFunction) /\
  fragment_with own result a c ge lo (guard_exit l fail u) (function_check fail) pc l u.
Proof.
  intros Target Lower Header Current Diff. split.
  - unfold function_check_res. cbn [ptr_cap ptr_addr]. rewrite (proj2 (Z.eqb_neq _ _) (not_eq_sym Diff)). reflexivity.
  - exact (reject_with a c ge lo l fail dst Target own u pc (proj2 (displaced u b Lower Header Current) Diff)).
Qed.
End Guard.

Lemma registered_equal ge b : In b (ge_opaque ge) ->
  function_check_res ge (mkPtr b (OpaqueFn b)) = Some ok.
Proof.
  intro InTable. unfold function_check_res. cbn [ptr_cap ptr_addr]. rewrite Z.eqb_refl.
  assert (Hit : existsb (Z.eqb b) (ge_opaque ge) = true) by (apply existsb_exists; exists b; now rewrite Z.eqb_refl).
  now rewrite Hit.
Qed.

(** The emitter places the check immediately after the two loads. Its
    failure target precedes any need for a signature or entry address. *)
Lemma emitted_guard x ord eb off op idx d p sig args size cells need results :
  SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) ->
  exists rest, emitted x = rflight_load (context x) (Tmp p) ++
    function_check (special_label (rc_cx (context x)) "notfn") ++ rest.
Proof.
  intros Act Dec. destruct (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (-> & Fast & _).
  destruct (emitted_fast _ _ _ _ _ _ _ _ _ _ _ _ _ Act Fast) as [middle Code].
  rewrite Code. unfold SelectFastWindow.invoke,SelectFastWindow.prefix,guard_lines. rewrite <- !app_assoc. eexists; reflexivity.
Qed.

Theorem loaded {rt code} (a : addresses rt code) (c : function_call) ge lo l w K m ro v addr lw b fail dst pc
    (result : FileCall.exit_contract) :
  let u := set_reg S64 RCX lw (set_reg S64 RAX addr v) in
  SelectRuntime.home_lower w K m ro v lw (OpaqueFn b) -> guard_operand lo l lw (OpaqueFn b) ->
  wrap S64 addr = addr -> addr <> b -> label_pc code fail = Some dst ->
  function_check_res ge (mkPtr addr (OpaqueFn b)) = Some (RTrap NotAFunction) /\
  (forall own, fragment_with own result a c ge lo (guard_exit l fail u) (function_check fail) pc l u).
Proof.
  intros u Root Current Small Diff Target.
  destruct Root as [[[Native _]|(obj & r & _ & _ & _ & Eq & _)]|[(n & Eq & _)|[(i & Eq & -> & _ & Header)|(k & i & Eq & _)]]]; try discriminate.
  - inversion Native as [|key]; subst; destruct (ro key); discriminate.
  - destruct (ro obj); discriminate.
  - injection Eq as <-. assert (Address : get_reg S64 RAX u = addr).
    { unfold u. rewrite get_set_reg_other by discriminate. now rewrite get_set_reg_same by reflexivity. }
    assert (Lower : get_reg S64 RCX u = b).
    { unfold u. rewrite get_set_reg_same by reflexivity. apply wrap_small. change (0 <= b < 2^64). pose proof (proj1 Header). lia. }
    assert (Hold : function_header u b) by exact Header.
    assert (Run := fun own => reject_displaced a c lo l own (result:=result) ge fail dst pc u b Target Lower Hold Current ltac:(now rewrite Address)).
    split; [rewrite <- Address; exact (proj1 (Run FileCall.owned))|intro own; exact (proj2 (Run own))].
Qed.

(** The two calling conventions use different stack permissions. Both
    callers can use the checked operand for an opaque header and the
    retained heap for an ordinary data header. *)
Theorem checked (own : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
    (Grant : forall c m u a n, header_read m u a n -> own c m u a n Read)
    {rt code} (a : addresses rt code) w md c ge lo next u K ro arrays addr lw cap :
  let z := set_reg S64 RCX lw (set_reg S64 RAX addr u) in
  cap <> OpaqueFn addr -> wrap S64 addr = addr -> wrap S64 lw = lw -> SelectRuntime.honest w rt ->
  retained_on w md c next u K ro arrays -> SelectRuntime.home_lower w K (lc_mem next) ro u lw cap ->
  guard_operand lo next lw cap ->
  (forall n, cap = Fn n -> function_pointer ge n = Some (mkPtr lw (Fn n))) ->
  function_check_res ge (mkPtr addr cap) = Some (RTrap NotAFunction) -> rejected_with a c lo next own z.
Proof.
  intros z Clear Small Fits Honest Heap Root Current Global Bad.
  assert (Address : get_reg S64 RAX z = addr).
  { unfold z. rewrite get_set_reg_other by discriminate. now rewrite get_set_reg_same by reflexivity. }
  assert (Lower : get_reg S64 RCX z = lw) by (unfold z; now rewrite get_set_reg_same by reflexivity).
  destruct (home_evidence _ _ _ _ _ _ _ Root) as [Live Named].
  assert (Cases : (cap = OpaqueFn lw /\ function_header u lw) \/ (forall b, cap <> OpaqueFn b)).
  { destruct (lower_kind _ _ _ _ _ _ Live) as [Data|[(n & -> & _)|[Opaque|(k & i & -> & _)]]].
    - right. exact (proj1 (proj2 Data)).
    - right. intros; discriminate.
    - now left.
    - right. intros; discriminate. }
  destruct Cases as [[-> Header]|NotOpaque].
  - apply (proj2 (displaced a c lo next own z lw Lower Header Current)). congruence.
  - pose proof (rejected_operand_with own Grant a w md c ge lo next u K ro arrays z cap NotOpaque) as Fail.
    cbn zeta in Fail. rewrite Lower,Address in Fail.
    apply Fail; try assumption; try reflexivity. split.
    + intros b E Ne. rewrite (Named b E Ne). exact (SelectRuntime.linked_singleton _ _ Honest).
    + intros n E. subst cap. exact (proj1 (SelectRuntime.linked_functions _ _ Honest _ _ (pinned_function _ _ _ _ _ _ _ Root))).
Qed.

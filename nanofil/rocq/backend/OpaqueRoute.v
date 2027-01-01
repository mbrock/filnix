(** The signature test and indirect call read separate words. A service
    must resolve the entry selected by the actual tag, even when several
    objects share the same generic adapter. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Text Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Asm Amd64AuditDecode Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectSpill SelectFastGuard SelectFastSetup SelectFastWindow SelectFastCall SelectFootprint
  SelectTerms SelectReturn SelectDriver SelectMoves OpaqueMachine.
From Backend Require SelectImport SelectDynamicForm SelectAdapterCall SelectIndirectSetup SelectALU.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition offset tag sig : Z := if tag =? sig then 0 else 8.
Definition call_line tag sig := if tag =? sig then indirect_line else SelectAdapterCall.generic_line.
Definition slot_read b tag sig p n r := p = b + offset tag sig /\ n = 8 /\ r = Read.
Definition tagged v b tag := accessible S64 (b+16) v = true /\ read_at S64 (bytes v) (b+16) = tag.
Definition service {rt code} (a:addresses rt code) v b tag sig key :=
  let q := b + offset tag sig in
  accessible S64 q v = true /\ SelectImport.outside_entry a (read_at S64 (bytes v) q) key.

Lemma emitted x ord eb off op idx d p sig args size cells need results :
  SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) ->
  sig <> Abi.never_signature /\ exists rest,
    SelectDriver.emitted x = prefix (context x) (eb_label eb) idx p sig ++ rest.
Proof.
  intros Act Dec. destruct (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (-> & Fast & _).
  split; [now apply Z.eqb_neq|]. destruct (emitted_fast _ _ _ _ _ _ _ _ _ _ _ _ _ Act Fast) as [mid E].
  rewrite E. unfold invoke. rewrite <- app_assoc. eexists; reflexivity.
Qed.

Section Run.
Context {rt code} (a:addresses rt code) (c:function_call) (ge:genv) (lo:layout) (l:lconfig)
  (result:FileCall.exit_contract) (post:option target -> lconfig -> machine -> Prop).

Lemma before b ls tail pc u mid : trace a c lo l ls u mid ->
  (forall v, mid v -> fragment_with (fun f m z p n r => FileCall.owned f m z p n r \/ tag_access b p n r)
    result a c ge lo post tail (pc + List.length ls)%nat l v) ->
  fragment_with (fun f m z p n r => FileCall.owned f m z p n r \/ tag_access b p n r)
    result a c ge lo post (ls ++ tail) pc l u.
Proof.
  revert pc u. induction ls as [|[| |op suf args|] rest IH]; intros pc u Run Next; try contradiction.
  - rewrite Nat.add_0_r in Next. now apply Next.
  - destruct Run as [(o & D & Safe) Step]. split.
    + exists o. split; [exact D|]. intros p n r T. destruct (Safe p n r T); [left; now left|now right].
    + intro h. destruct (Step h pc) as (v & E & More). rewrite E. exists l. split; [apply rt_refl|].
      left. split; [reflexivity|]. apply IH; [exact More|]. rewrite Nat.add_succ_l, <- Nat.add_succ_r. exact Next.
Qed.

(** This prefix needs only the tag beyond the existing permissions.
    The tag must survive the store to the caller's auxiliary slot. *)
Theorem run rc u p b d label idx sig tag dst pc next :
  let s := call_machine c in let generic := local_label (rc_cx rc) label (decimal idx) "generic" in
  exit_area rc s u -> get_reg S64 RBP u = stack s - 8 -> pair_input rc s u (Tmp p) b b ->
  function_header u b -> guard_operand lo l b (OpaqueFn b) ->
  slot (rc_cx rc) KAux = Some d -> slot_ok rc s u d ->
  0 <= sig < size_modulus S64 -> (tag <> sig -> label_pc code generic = Some dst) ->
  lreachable ge lo l next ->
  (forall v, SelectALU.unchanged u v RAX -> get_reg S64 RCX v = b ->
    let t := set_bytes (write_at S64 (bytes v) (at_slot s d) b) v in
    tagged t b tag /\ forall z, SelectALU.unchanged t z RAX ->
      post (if tag =? sig then None else Some (Named generic)) next z) ->
  fragment_with (fun f m z q n r => FileCall.owned f m z q n r \/ tag_access b q n r)
    result a c ge lo post (prefix rc label idx p sig) pc l u.
Proof.
  intros s generic Area BP Pair Header Current Slot Safe Fits Branch Steps End.
  unfold prefix. eapply before; [exact (OpaqueMachine.guard a c lo l rc u p b d Area BP Pair Header Current Slot Safe)|].
  intros t (v & Same & C & ->). set (t := set_bytes (write_at S64 (bytes v) (at_slot s d) b) v).
  destruct (End v Same C) as [[Map Word] Finish].
  set (own := fun f m z q n r => FileCall.owned f m z q n r \/ tag_access b q n r).
  pose proof (OpaqueMachine.signature_flags a c lo l own t b sig tag (fun _ _ _ _ E => or_intror E)
    (proj1 Header) C Map Word Fits) as Test.
  set (j := (pc + List.length (guard_lines rc p))%nat).
  cbn [compare_lines signature_test app fragment_with]. fold t j generic.
  split; [destruct (Test (fun _ => false) j) as (z & Ok & _); exact Ok|].
  intro h. destruct (Test h j) as (z & _ & E & Ok & More). unfold t,s in E. rewrite E.
  exists l. split; [apply rt_refl|]. left. split; [reflexivity|]. split; [exact Ok|].
  intro h'. destruct (More h' (S j)) as (y & E' & Flags & Keep). rewrite E'.
  exists l. split; [apply rt_refl|]. left. split; [reflexivity|]. split.
  - exists (Basic (Jump (Some CondNE) generic)). split; [reflexivity|].
    intros q n r T. rewrite file_attempted_basic in T. discriminate.
  - intro h''. specialize (Finish y Keep).
    assert (Step : file_step a h'' (S (S j)) (ins0 "jne" [sym generic]) y =
      Some (Go (if tag =? sig then S (S (S j)) else dst),y)).
    { change (option_map (fun k => (Go k,y)) (resume_pc code (S (S (S j)))
        (if negb (flags y ZF) then Some generic else None)) = Some (Go (if tag =? sig then S (S (S j)) else dst),y)).
      rewrite Flags. destruct (Z.eqb_spec tag sig); [reflexivity|]. cbn [negb resume_pc]. now rewrite Branch. }
    rewrite Step. exists next. split; [exact Steps|]. destruct (Z.eqb_spec tag sig) as [Eq|Diff].
    + left. now split.
    + right. exists (Named generic). split; [now apply Branch|exact Finish].
Qed.
End Run.

(** The call reads one selected word and attempts a return-address push.
    The outside key names a machine helper. It need not name an IR function. *)
Theorem transfer {rt code} (a:addresses rt code) u b tag sig key :
  16 <= b < 2^48 -> get_reg S64 RSI u = b -> service a u b tag sig key ->
  exists op, file_decode code (call_line tag sig) = Some op /\
  (forall p n r, file_attempted a op u p n r <-> slot_read b tag sig p n r \/ push_access u = Some (p,n,r)) /\
  forall h pc, file_step a h pc (call_line tag sig) u = helper_result rt pc key u.
Proof.
  intros Range Base (Map & Local & Key & Ordinary & Check).
  set (q := mkAddress RSI (offset tag sig)).
  assert (D : file_decode code (call_line tag sig) = Some (Extra (Indirect q)))
    by (unfold call_line,q,offset; destruct (tag =? sig); reflexivity).
  assert (Addr : effective_address q u = b + offset tag sig).
  { change (wrap S64 (get_reg S64 RSI u + offset tag sig) = b + offset tag sig). rewrite Base,wrap_small; [reflexivity|].
    change (0 <= b + offset tag sig < 2^64). unfold offset. destruct (tag =? sig); lia. }
  exists (Extra (Indirect q)). split; [exact D|]. split.
  - intros p n r. cbn [file_attempted attempted]. rewrite Addr,Map. unfold slot_read.
    split; intros [H|H]; [injection H; intuition congruence|tauto|destruct H as (-> & -> & ->); now left|tauto].
  - intros h pc. rewrite (extra_decoded a h pc _ _ u D). cbn [extra_step]. rewrite Addr,Map,Local,Key,Ordinary.
    now rewrite (proj2 (String.eqb_neq _ _) Check).
Qed.

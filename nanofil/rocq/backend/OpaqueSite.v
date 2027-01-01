(** We grant one read to the function check and another to the raw call.
    The first reads the tag. The second reads the entry selected by that
    tag and the signature of the actual call. Neither grant follows from
    registry membership alone. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Text Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectFastWindow SelectFootprint SelectTerms SelectReturn SelectDriver SelectMoves
  OpaqueMachine OpaqueRoute OpaquePayload.
From Backend Require OpaqueService ServiceRequest SelectALU SelectRuntime.
Module E := OpaqueService.
Module Q := ServiceRequest.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition checking ge ir x p := let fr := c_frame ir in
  fr_doomed fr = None /\
  fr_at fr = Exec (E.label x) (Let (E.operand x) F CheckFunction [Tmp p] :: E.code x :: E.rest x) (E.branch x) /\
  lookup p (fr_env fr) = Some (WPtr (E.pointer (E.base x))) /\ In (E.base x) (ge_opaque ge).
Definition tag_read ge ir x p q n r := checking ge ir x p /\
  (exists sig, Abi.call_signature (E.dest x) (E.args x) = Some sig /\ sig <> Abi.never_signature) /\ tag_access (E.base x) q n r.
Definition early lo l ir := let lf := lc_frame l in exists st,
  loses (lost_before lo (lf_fn lf) (lf_at lf)) (lf_store lf) st /\
  ir = config_of lo (mkLConfig (with_store lf st) (lc_callers l) (lc_mem l) (lc_fuel l)).
Definition request_read ge lo l ir q v p n r := early lo l ir /\ Q.at_lower ge ir q /\
  exists sig tag, Abi.call_signature (Q.dest q) (Q.args q) = Some sig /\ sig <> Abi.never_signature /\
    tagged v (Q.base q) tag /\ slot_read (Q.base q) tag sig p n r.
Definition input x := Q.Ask (E.base x) (E.operand x) (E.label x) (E.dest x)
  (E.args x) (E.rest x) (E.branch x) (E.actual x).
Definition entry_read ge lo l ir x := request_read ge lo l ir (input x).

(** The caller cannot justify the other entry by choosing different
    witnesses for the signature or the tag in the same machine. *)
Lemma unselected ge lo l ir q v tag sig :
  Abi.call_signature (Q.dest q) (Q.args q) = Some sig -> tagged v (Q.base q) tag ->
  ~ request_read ge lo l ir q v (Q.base q + (if tag =? sig then 8 else 0)) 8 Read.
Proof.
  intros Sig [_ Tag] (_ & _ & s & t & S & _ & [_ T] & Addr & _).
  assert (s = sig) by congruence. subst s. rewrite <- T, Tag in Addr.
  unfold offset in Addr. destruct (tag =? sig); lia.
Qed.

Lemma event_at extra outside svc ge lo l x next : E.lstep_with extra outside svc ge lo (Some x) l next ->
  exists ir e, early lo l ir /\ c_mem ir = lc_mem l /\ E.returns extra svc ge ir x e.
Proof.
  intros (st & _ & _ & e & Loss & Reply & _). eexists _,e. split; [exists st; split; [exact Loss|reflexivity]|].
  exact (conj eq_refl Reply).
Qed.

Lemma header_operand ge lo l x p : checking ge (config_of lo l) x p ->
  guard_operand lo l (E.base x) (OpaqueFn (E.base x)).
Proof.
  intros (_ & At & V & _) _. exists p,(E.base x). split; [|exact V].
  cbn [config_of frame_of c_frame fr_at] in At. now rewrite At.
Qed.

(** The grant lasts for this prefix only. Its witness is the frame at
    the check, before the caller overwrites any temporary. *)
Section Prefix.
Context {rt code} (a:addresses rt code) (c:function_call) (ge:genv) (lo:layout)
  (result:FileCall.exit_contract) (post:option target -> lconfig -> machine -> Prop).

Lemma narrow ir x p sig ls pc l u : checking ge ir x p ->
  Abi.call_signature (E.dest x) (E.args x) = Some sig -> sig <> Abi.never_signature ->
  fragment_with (fun f m z q n r => FileCall.owned f m z q n r \/ tag_access (E.base x) q n r)
    result a c ge lo post ls pc l u ->
  fragment_with (fun f m z q n r => FileCall.owned f m z q n r \/ tag_read ge ir x p q n r)
    result a c ge lo post ls pc l u.
Proof.
  intros Current Sig Fast. revert pc l u. induction ls as [|line rest IH]; intros pc l u Run; [exact Run|].
  destruct line as [[|name]| |op suf args|]; try contradiction; [now apply IH|].
  destruct Run as [(o & D & Allow) Step]. split.
  - exists o. split; [exact D|]. intros q n r T. destruct (Allow q n r T) as [[Loan|Tag]|Other].
    + left; now left.
    + left. right. split; [exact Current|]. split; [exists sig; now split|exact Tag].
    + now right.
  - intro h. specialize (Step h).
    destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|]; [|exact Step|contradiction].
    destruct Step as (l' & Reach & [[-> More]|Exit]); exists l'; split; try assumption.
    + left. split; [reflexivity|now apply IH].
    + now right.
Qed.

Theorem prefix_at l rc u p x d label idx sig tag dst pc next :
  let s := call_machine c in let b := E.base x in let generic := local_label (rc_cx rc) label (decimal idx) "generic" in
  checking ge (config_of lo l) x p -> Abi.call_signature (E.dest x) (E.args x) = Some sig -> sig <> Abi.never_signature ->
  exit_area rc s u -> get_reg S64 RBP u = stack s - 8 -> pair_input rc s u (Tmp p) b b ->
  function_header u b -> apart s b -> tagged u b tag ->
  slot (rc_cx rc) KAux = Some d -> slot_ok rc s u d ->
  0 <= sig < size_modulus S64 -> (tag <> sig -> label_pc code generic = Some dst) -> lreachable ge lo l next ->
  (forall v, SelectALU.unchanged u v RAX -> get_reg S64 RCX v = b ->
    let t := set_bytes (write_at S64 (bytes v) (at_slot s d) b) v in
    forall z, SelectALU.unchanged t z RAX -> intact b u z -> contents s z d = b ->
      post (if tag =? sig then None else Some (Named generic)) next z) ->
  fragment_with (fun f m z q n r => FileCall.owned f m z q n r \/ tag_read ge (config_of lo l) x p q n r)
    result a c ge lo post (prefix rc label idx p sig) pc l u.
Proof.
  intros s b generic Current Sig Fast Area BP Pair Header Clear Tag Slot Safe Fits Branch Steps End.
  apply (narrow _ _ _ sig); [exact Current|exact Sig|exact Fast|].
  refine (OpaqueRoute.run a c ge lo l result post rc u p b d label idx sig tag dst pc next Area BP Pair Header
    (header_operand _ _ _ _ _ Current) Slot Safe Fits Branch Steps _).
  intros v Same C t. pose proof (save rc s u d b v Safe Clear Same) as Saved. split.
  - destruct (carry b u t (b+16) Saved ltac:(lia)) as [M T]. unfold tagged. rewrite M,T. exact Tag.
  - intros z After. apply (End v Same C z After (after_test b u t z Saved After)).
    unfold contents. rewrite (proj1 After). unfold t. cbn [bytes set_bytes]. rewrite read_write_at_same.
    apply wrap_small. change (0 <= b < 2^64). pose proof (proj1 Header). lia.
Qed.
End Prefix.

(** The runtime supplies a fresh payload and link at each live call.
    It can satisfy this obligation by preserving a table across calls.
    The initial loader check alone cannot establish it. *)
Definition runtime {rt code} (a:addresses rt code) w initial :=
  forall b, SelectRuntime.outside_function w b ->
    forall u m, SelectRuntime.represents_memory w u m ->
    forall tag sig key, tagged initial b tag -> service a initial b tag sig key ->
      tagged u b tag /\ service a u b tag sig key.

(** The machine attempts the entry read and the stack push before the
    helper can return or refuse the request. *)
Theorem selected_request {rt code} (a:addresses rt code) ge ir q c lo l v sig tag key :
  let b := Q.base q in
  early lo l ir -> Q.at_lower ge ir q -> Abi.call_signature (Q.dest q) (Q.args q) = Some sig -> sig <> Abi.never_signature ->
  16 <= b < 2^48 -> tagged v b tag -> service a v b tag sig key -> get_reg S64 RSI v = b ->
  8 <= stack v <= stack (call_machine c) -> limit (call_machine c) - stack_slack <= stack v - 8 ->
  permitted (fun f m z p n r => FileCall.owned f m z p n r \/ request_read ge lo l ir q z p n r)
    a lo c l v (call_line tag sig) /\
  forall h pc, file_step a h pc (call_line tag sig) v = helper_result rt pc key v.
Proof.
  intros b Early Current Sig Fast Bounds Now Entry Base Range Low.
  destruct (transfer a v b tag sig key Bounds Base Entry) as (o & D & Access & Step).
  split; [|exact Step]. exists o. split; [exact D|]. intros p n r T. left.
  destruct (proj1 (Access p n r) T) as [ReadSlot|WriteStack].
  - right. split; [exact Early|]. split; [exact Current|]. exists sig,tag. auto.
  - left. change (Some (wrap S64 (stack v - 8),8,Syntax.Write) = Some (p,n,r)) in WriteStack.
    rewrite wrap_small in WriteStack by (pose proof (get_reg_range S64 RSP v); unfold stack in *; lia).
    injection WriteStack as <- <- <-. left. intuition lia.
Qed.

Theorem selected {rt code} (a:addresses rt code) ge ir x c lo l u v sig tag key :
  let b := E.base x in
  early lo l ir -> E.at_lower ge ir x -> Abi.call_signature (E.dest x) (E.args x) = Some sig -> sig <> Abi.never_signature ->
  function_header u b -> tagged u b tag -> service a u b tag sig key ->
  intact b u v -> get_reg S64 RSI v = b ->
  8 <= stack v <= stack (call_machine c) -> limit (call_machine c) - stack_slack <= stack v - 8 ->
  permitted (fun f m z p n r => FileCall.owned f m z p n r \/ entry_read ge lo l ir x z p n r)
    a lo c l v (call_line tag sig) /\
  forall h pc, file_step a h pc (call_line tag sig) v = helper_result rt pc key v.
Proof.
  intros b Early Current Sig Fast Header Tag Link Preserved Base Range Low.
  destruct (keep a b tag sig key u v Preserved Tag Link) as [Now Entry].
  exact (selected_request a ge ir (input x) c lo l v sig tag key Early Current Sig Fast
    (proj1 Header) Now Entry Base Range Low).
Qed.

(** The replay proof supplies the located event. We retain its input
    memory and return relation when we identify the machine helper.
    The helper still owes the behavior specified by that event. *)
Theorem at_event {rt code} (a:addresses rt code) extra outside svc ge x c lo l next w initial u v sig tag key :
  let b := E.base x in
  E.lstep_with extra outside svc ge lo (Some x) l next ->
  Abi.call_signature (E.dest x) (E.args x) = Some sig -> sig <> Abi.never_signature ->
  runtime a w initial -> SelectRuntime.outside_function w b -> SelectRuntime.represents_memory w u (lc_mem l) ->
  function_header u b -> tagged initial b tag -> service a initial b tag sig key ->
  intact b u v -> get_reg S64 RSI v = b ->
  8 <= stack v <= stack (call_machine c) -> limit (call_machine c) - stack_slack <= stack v - 8 ->
  exists ir e, early lo l ir /\ c_mem ir = lc_mem l /\ E.returns extra svc ge ir x e /\
    permitted (fun f m z p n r => FileCall.owned f m z p n r \/ entry_read ge lo l ir x z p n r)
      a lo c l v (call_line tag sig) /\
    forall h pc, file_step a h pc (call_line tag sig) v = helper_result rt pc key v.
Proof.
  intros b Step Sig Fast Stable Registered Hist Header Tag Link Kept Base Range Low.
  destruct (event_at _ _ _ _ _ _ _ _ Step) as (ir & e & Early & M & Return).
  destruct (Stable b Registered u _ Hist tag sig key Tag Link) as [Now Entry].
  exists ir,e. split; [exact Early|]. split; [exact M|]. split; [exact Return|].
  exact (selected a ge ir x c lo l u v sig tag key Early (proj1 Return) Sig Fast Header Now Entry Kept Base Range Low).
Qed.

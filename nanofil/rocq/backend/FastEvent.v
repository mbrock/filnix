(** A function pointer can pass the signature test even when the caller
    sends a wider integer than the callee expects. The callee starts
    with the converted words. The caller keeps the original words and
    observes the result at its own width when the callee returns. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEdge FunctionImage.
From Backend Require LinkedIR LinkedExact LinkedPacket SelectPacket ImageViews BufferedOrigin Abi Amd64LoopGuard SelectReservation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A receipt ties the machine return and the caller's linked effect
    to the same final memory. *)
Definition fast_receives_roots extra L A B w D' F c k site xs m v := exists raw t,
  delivered_open_with (LinkedIR.E_link_roots extra L) F (rebind w D') (env B) c k v raw t /\
  LinkedIR.accepted (LinkedIR.E_link_roots extra L) (env A) site xs m (LinkedIR.observed (site_result site) raw) t.
Definition fast_receives := fast_receives_roots [].

Lemma fixed_frame f xs ys : variadic_func f = false -> packet_frame f (ys,xs) = call_frame f ys.
Proof. unfold packet_frame,call_frame. intros H. now rewrite H. Qed.

Lemma exact_receive L A B w D' F b k site xs ys m u v tag :
  fn_ret (callee b) = Abi.result_ret (site_result site) ->
  map fst (fn_params (callee b)) = map SelectPacket.arg_class (site_args site) ->
  Abi.call_signature (site_result site) (site_args site) = Some tag ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params (callee b)) xs ->
  indirect_call_conv (callee b) (site_result site) (site_args site) xs = Some (Converted ys None) ->
  ys = xs /\ (fast_receives L A B w D' F (invoke b ys m u k) k site xs m v <->
    receives L A B w D' F (invoke b xs m u k) k site xs m v).
Proof.
  intros Sig Params Code Typed Conv.
  rewrite (LinkedExact.exact_conv _ _ _ tag Sig Params Code Typed) in Conv.
  injection Conv as <-. split; [reflexivity|].
  assert (Id : forall raw t, delivered_open_with (LinkedIR.E_link L) F (rebind w D') (env B)
    (invoke b xs m u k) k v raw t -> LinkedIR.observed (site_result site) raw = raw).
  { intros raw t (fr & fuel & ir & K & ro & arr & Start & _ & Path & End & Final & _).
    pose proof (LinkedExact.same_delivery _ _ _ _ _ _ _ _ _ _ Sig Start Path End Final) as Same.
    destruct (site_result site) as [|d ty|]; try reflexivity. destruct ty; try reflexivity.
    destruct raw as [[n| |]| | | | | | | |]; try reflexivity. cbn [LinkedIR.observed]. now injection Same as ->. }
  split; intros (raw & t & R & Acc); exists raw,t; split; [exact R|rewrite (Id _ _ R) in Acc; exact Acc|exact R|now rewrite (Id _ _ R)].
Qed.

(** The caller releases exactly the stack space it reserved for arguments
    before it tests the result flag. This check describes the instructions.
    The caller still has to justify the stack slots it lent to the callee. *)
Definition result_guard code pc args :=
  Amd64LoopGuard.placed_at code (S pc)
    (SelectReservation.release (SelectReservation.reservation (Abi.fast_args args)) ++
     [ins "test" "b" [imm 1;reg "al"]]).

(** Neither the release nor the test can be a jump back into a thunk. *)
Lemma guard_no_jump code pc args : result_guard code pc args ->
  forall out, nth_error code (S pc) <> Some (ins0 "jmp" [sym out]).
Proof.
  unfold result_guard,SelectReservation.release. intros G out.
  destruct (_ >? _); specialize (G 0%nat _ eq_refl); rewrite Nat.add_0_r in G; rewrite G; discriminate.
Qed.

(** When all arguments fit in registers, the test immediately follows the call. *)
Lemma guard_zero code pc args : SelectReservation.reservation (Abi.fast_args args) = 0 ->
  (result_guard code pc args <-> nth_error code (S pc) = Some (ins "test" "b" [imm 1;reg "al"])).
Proof.
  intros E. unfold result_guard,SelectReservation.release. rewrite E. split.
  - intros T. specialize (T 0%nat _ eq_refl). now rewrite Nat.add_0_r in T.
  - intros T [|[|i]] l H;try discriminate. injection H as <-. now rewrite Nat.add_0_r.
Qed.

(** A [[thunk]] jumps after the call. A pointer call tests the result
    flag instead. The caller must also identify the function object,
    the entry address and the arguments that the callee receives. *)
Definition fast_ask_roots extra L w A B origin how site b xs ys m p u F thread D' q :=
  let n := site_name site in let k := address_of (addr A) (S p) in let c := invoke b ys m u k in
  LinkedPacket.matched site (callee b) = true /\ fn_name (callee b) = n /\ is_free_name n = false /\
  (exists cfg, BufferedOrigin.reaches_from how (LinkedIR.E_link_roots extra L) (env A) origin cfg /\ c_mem cfg = m /\
    indirect_site (env A) cfg site /\ map_option (arg_x (env A) (fr_env (c_frame cfg))) (site_args site) = Some xs) /\
  table A n = Some b /\ find_fn (env B) n = Some (Semantics.Defined (callee b)) /\
  direct_route L A B site b q /\
  (exists tag, Abi.call_signature (site_result site) (site_args site) = Some tag /\
    symbol_name b = impl_symbol tag (name_text n) /\
    function_lower w n = Some (get_reg S64 RSI u) /\ fast_object w n = Some (tag,address_of (addr B) q) /\
    word_at u (get_reg S64 RSI u + function_object_signature) = tag) /\
  accessible S64 (get_reg S64 RSI u) u = true /\ word_at u (get_reg S64 RSI u) = address_of (addr B) q /\
  indirect_call_conv (callee b) (site_result site) (site_args site) xs = Some (Converted ys None) /\
  (continuation F = k /\ (S p < List.length (code A))%nat /\ valid_context w F c /\
    BufferedOrigin.fast w (program A) origin how F c /\ nth_error (code A) p = Some fast_line /\
    wire F = args_of (call_function c) /\ entered F w c) /\
  result_guard (code A) p (site_args site) /\
  registered_at w thread c F D' /\ (forall ds, site_result site <> CTuple ds).
Definition fast_ask := fast_ask_roots [].

(** When both signatures agree exactly, conversion preserves typed arguments.
    The next instruction still distinguishes the call from a [[thunk]]. *)
Lemma exact_request L w A B origin how site b xs ys m p u F thread D' q tag :
  fn_ret (callee b) = Abi.result_ret (site_result site) ->
  map fst (fn_params (callee b)) = map SelectPacket.arg_class (site_args site) ->
  Abi.call_signature (site_result site) (site_args site) = Some tag ->
  Forall2 (fun a x => word_at_class (fst a) x = Some x) (fn_params (callee b)) xs ->
  (fast_ask L w A B origin how site b xs ys m p u F thread D' q <->
    ys = xs /\ fast_ask L w A B origin how site b xs xs m p u F thread D' q).
Proof.
  intros Sig Args Code Typed. split; [intro R|now intros [-> R]].
  pose proof R as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Conv & _).
  rewrite (LinkedExact.exact_conv _ _ _ tag Sig Args Code Typed) in Conv. injection Conv as <-. now split.
Qed.

Lemma not_thunk L w A B origin how site b xs ys m p u F thread D' q :
  fast_ask L w A B origin how site b xs ys m p u F thread D' q ->
  forall w' origin' s b' zs m' G th D, ~ ask w' A origin' s b' zs m' p u G th D.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & No & _) w' origin' s b' zs m' G th D
    [[_ [_ [[out Line] _]]] _]. exact (guard_no_jump _ _ _ No out Line).
Qed.

(** When the child returns, its execution supplies the linked effect.
    The call itself makes no promise that the child will return. *)
Lemma same_exit_effect {extra} L w A B origin how site b xs ys m p u F thread D' q v raw t :
  fast_ask_roots extra L w A B origin how site b xs ys m p u F thread D' q ->
  let k := address_of (addr A) (S p) in
  delivered_open_with (LinkedIR.E_link_roots extra L) F (rebind w D') (env B) (invoke b ys m u k) k v raw t ->
  (exists zs, OpenIR.result_packet (site_result site) (LinkedIR.observed (site_result site) raw) zs) ->
  LinkedIR.E_link_roots extra L (env A) site xs m (LinkedIR.observed (site_result site) raw) t.
Proof.
  intros (Hit & Name & _ & _ & _ & Found & [Route _] & _ & _ & _ & Conv & _) k
    (fr & fuel & ir & K & ro & arr & Start & Neg & Path & End & Last & _ & Clean & _) [zs Packet].
  assert (Fixed : variadic_func (callee b) = false).
  { destruct (variadic_func (callee b)) eqn:E; [rewrite (LinkedPacket.variadic_unmatched _ _ E) in Hit; discriminate|reflexivity]. }
  refine (LinkedIR.compiled_return_roots extra _ _ _ _ _ _ _ _ _ Route Name Found _).
  exists ys,None,fr,fuel,ir,raw. split; [exact Conv|]. rewrite fixed_frame by exact Fixed.
  split; [exact Start|]. split; [exact Neg|]. split; [exact Path|]. split; [exact End|].
  split; [exact Last|]. split; [exact Clean|].
  destruct raw; try reflexivity; destruct (site_result site) as [|d ty|]; try destruct ty; contradiction.
Qed.

Section Call.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Local Abbreviation active := (ImageViews.active_world V).

Section Roots.
Context {extra : list Values.ptr}.
Inductive fast_roots : id -> nat -> machine -> id -> nat -> footprint -> function_call -> BufferedOrigin.binding ->
  footprint -> function_call -> (machine -> Prop) -> Prop :=
| fast_push i D origin how p u j q site b xs ys m F thread D' :
    let A := files i in let B := files j in let w := active i D in
    let k := address_of (addr A) (S p) in let c := invoke b ys m u k in
    foreign files locate relocate i fast_line u = Some (j,q) ->
    fast_ask_roots extra L w A B origin how site b xs ys m p u F thread D' q ->
    fast_roots i p u j q D origin how D' c (fast_receives_roots extra L A B w D' F c k site xs m).
End Roots.
Definition fast := @fast_roots [].

(** The machine push fixes the child's return address. The route fixes
    its entry label and function, and the caller supplies its memory. *)
Theorem grounded {extra} i p u j q D o how D' c r : fast_roots (extra:=extra) i p u j q D o how D' c r ->
  call_machine c = push_address u (address_of (addr (files i)) (S p)) /\
  label_pc (code (files j)) (call_label c) = Some q /\
  (exists n, L (env (files i)) n = Some (env (files j), call_function c)) /\
  represents_memory (active i D) (call_machine c) (call_memory c).
Proof.
  intros X. destruct X as [i D origin how p u j q s b xs ys m F thread D' A B w k c Route Ask].
  destruct Ask as (_ & _ & _ & _ & _ & _ & (Link & _ & Label) & _ & _ & _ & _ & Off & _).
  destruct Off as (_ & _ & _ & _ & _ & _ & Enter).
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & Ret & _). destruct Ret as [Hist].
  split; [reflexivity|]. split; [exact Label|]. split; [eexists; exact Link|exact Hist].
Qed.
End Call.

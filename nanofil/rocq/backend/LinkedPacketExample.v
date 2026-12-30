(** The signature check sends a caller that expects three results to
    the generic entry. A caller that expects two results can still
    match the fast entry and need a narrower integer inside a tuple. *)
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine IRNotation.
From Backend Require Import OpenIR LinkedIR LinkedPacket.
From Backend Require Abi SelectPacket.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** This function accepts one float and returns nothing. *)
Definition sink := ir_fn{ "export" "sink"(Single %"x") -> RVoid {
  @"start": => ret void } }.

(** The signature bound keeps three integer results from changing the
    argument digit, so this call cannot match the tag of [sink]. The
    generic entry lets the caller detect the missing results. *)
Example float_tag :
  let r := CTuple [(TAtom "u",L);(TAtom "v",L);(TAtom "w",L)] in
  let args := [Arg L (Tmp (TAtom "arg"))] in
  let s := mkCallSite (TAtom "a") r (fn_name sink) args [] JRetVoid in
  matched s sink = false /\ Abi.call_signature r args = Some Abi.never_signature /\
  indirect_call_conv sink r args [WInt 7] = Some (Converted [WInt 7] (Some ([L;L;L],[]))) /\
  delivery r (Some ([L;L;L],[])) RetVoid = None /\
  same_words (map fst (fn_params sink)) (map SelectPacket.arg_class args) = false.
Proof. vm_compute. repeat split. Qed.

(** The first result needs more than 32 bits. *)
Definition wide_pair := ir_fn{ "export" "pair"() -> (RTuple [L;L]) {
  @"start": => (JRets [Const 4294967304; Const 2]) } }.

(** Binding the tuple narrows the first word to eight. The packet
    itself still contains the wide value and fails the boundary check. *)
Example tuple_w E m :
  let r := CTuple [(TAtom "u",W);(TAtom "v",L)] in
  let s := mkCallSite (TAtom "a") r (fn_name wide_pair) [] [] JRetVoid in
  let ge := mkGenv [IFunc wide_pair] [] (fun _ _ => None) in
  let raw := Rets [WInt 4294967304; WInt 2] in
  matched s wide_pair = true /\ crossing E ge wide_pair s [] m raw m /\
  returned_env r raw [] = Some [(TAtom "v",WInt 2);(TAtom "u",WInt 8)] /\
  forall ys, ~ result_packet r raw ys.
Proof.
  intros r s ge raw. split; [reflexivity|]. split.
  - exists [],None. eexists. exists (-1). eexists. exists raw.
    split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    split; [apply rt_step,open_core,step_next; reflexivity|]. repeat split; reflexivity.
  - split; [reflexivity|]. intros ys [_ Bad]. inversion Bad as [|? ? ? ? [Canon _] _]; subst. cbn in Canon. lia.
Qed.

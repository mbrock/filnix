(** The IR executes an indirect free in the caller's frame. We use
    the adapter's reply to identify the new heap and construct the
    caller's next environment, including any zero result. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectContext SelectGenericSend SelectIndirectLink
  SelectImport SelectFramedSafety OpenIR SelectCrossEdge FunctionImage ImageViews OutsideRow.
From Backend Require Provider SelectLibrary SelectFreeLink BufferedOrigin SelectVariadicDepth LinkedIR FreeBridge.
Import ListNotations.
Local Open Scope Z_scope.
Section Free.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world) (abort : string -> machine -> Provider.refusal -> Prop).
Let A := files i.
Let a := addr A.
Let ge := env A.
Let key := SelectFreeLink.adapter.
Let g := free_signature free_name.
Theorem free_raw E E' base generic sig origin how cfg s xs p u F thread D v :
  row E files locate i w abort free_name base g generic key Adapter sig (site_result s) (site_args s) ->
  site_name s = free_name -> ge_free ge = free_res -> indirect_site ge cfg s -> FreeBridge.scalar (site_result s) ->
  map_option (arg_x ge (fr_env (c_frame cfg))) (site_args s) = Some xs ->
  get_reg S64 RSI u = base -> represents_memory w u (c_mem cfg) ->
  let k := address_of a (S p) in let c := invoke (Binding key g ge) xs (c_mem cfg) u k in
  nth_error (code A) p = Some generic_line ->
  nth_error (code A) (S p) = Some (ins "test" "b" [imm 1;reg "al"]) ->
  limit u <= stack (call_machine c) - 24 + SelectVariadicDepth.promotion_depth (site_args s) ->
  continuation F = k -> valid_context w F c ->
  BufferedOrigin.generic w (program A) origin how F c (buffer_args (site_args s)) ->
  entered_generic F w c (buffer_args (site_args s)) -> registered_generic w thread c F D ->
  call_helper (rt A) key u = Some v ->
  exists o t e, SelectLibrary.library_delivery F (rebind w D) c k v s o t /\
    LinkedIR.accepted (effect E) ge s xs (c_mem cfg) o t /\
    returned_env (site_result s) o (fr_env (c_frame cfg)) = Some e /\
    open_step E' ge cfg (resume_external cfg s e t).
Proof.
  intros (_ & _ & _ & Ext & _ & _ & _ & _ & _ & _ & Service & Header)
    Site Free (Live & q & b & Here & Value & _ & Check & Absent) Shape Args Base Mem k c Line Test Space Cont Valid Source Enter Registered Call.
  assert (Dest : SelectLibrary.target u = generic).
  { unfold SelectLibrary.target. rewrite Base. destruct (fast_object w free_name) as [[actual entry]|].
    - destruct Header as (_ & _ & _ & _ & _ & Words). exact (proj1 (proj2 (proj2 (proj2 (Words u _ Mem))))).
    - destruct Header as (_ & (_ & Words) & _). exact (proj2 (proj2 (proj2 (Words u _ Mem)))). }
  destruct Service as [Packet].
  specialize (Packet origin how s xs (c_mem cfg) p u F thread D Site eq_refl eq_refl Base Mem Dest
    Line Test Space Cont Valid Source Enter Registered).
  unfold A in Call. cbn zeta in Packet. rewrite Call in Packet. unfold SelectLibrary.library_answer in Packet.
  cbn [symbol_name] in Packet. rewrite Call in Packet.
  destruct Packet as (o & t & Delivery & Effect & Boundary).
  pose proof Delivery as (K & ro & arrays & _ & _ & _ & _ & (body & _ & Cell) & _).
  assert (Bind : exists e, returned_env (site_result s) o (fr_env (c_frame cfg)) = Some e).
  { destruct Cell as (x & lw & cap & _ & _ & _ & Result).
    destruct (site_result s) as [|d kind|]; try contradiction; [subst o; eexists; reflexivity|].
    subst o. destruct kind; try contradiction; eexists; reflexivity. }
  destruct Bind as [e Return]. exists o,t,e. split; [exact Delivery|]. split; [now split|]. split; [exact Return|].
  apply open_core. exact (free_step E ge cfg s q b xs o t e (rebind w D) K ro c v body Live Here Value Check Absent
    ltac:(now rewrite Site) ltac:(now rewrite Site) Args Free eq_refl Shape Cell Effect Return).
Qed.
End Free.

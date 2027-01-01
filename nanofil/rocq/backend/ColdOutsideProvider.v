(** A library adapter can return a new heap. Its ordinary delivery does
    not say which atomic addresses changed. We ask the provider for the
    helper step that produced that same heap and machine result. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectTerms Layout Amd64Word Amd64Machine Amd64Flow Amd64File Located SelectRep
  SelectRuntime SelectContext SelectIndirectLink SelectImport SelectFramedSafety OpenIR SelectCrossEdge
  OutsideRow SelectDriver SelectRouting Amd64AuditCompiler.
From Backend Require ColdOutsideInvoke ColdProduce ProviderPacket ProviderReply BufferedOrigin SelectLibrary SelectVariadicDepth ProviderHistory Provider.
Import ListNotations.
Local Open Scope Z_scope.

(** The packet provider still has the store witness before it builds
    the caller’s receipt. We keep that witness with the delivery. *)
Definition reply extra w ge site b xs m u k F D v :=
  exists o t J ro, SelectLibrary.library_delivery F (rebind w D) (invoke b xs m u k) k v site o t /\
    ProviderReply.helper (outer F) J ro m u t v /\ E_roots extra ge site xs m o t.

Lemma packet extra w ge site b xs m u k F D v o t thread args payload :
  let c := invoke b xs m u k in
  continuation F = k -> valid_context w F c -> entered_generic F w c args -> registered_generic w thread c F D ->
  ProviderPacket.reply w F D c u v t payload ->
  (forall J flag, payload J flag -> exists body, library_payload (rebind w D) J t flag c v (site_result site) body o) ->
  E_roots extra ge site xs m o t -> reply extra w ge site b xs m u k F D v.
Proof.
  intros c Cont Valid Enter Reg Reply Decode Effect.
  pose proof Reply as (P & flag & arr & _ & _ & _ & _ & _ & _ & Step & _).
  exists o,t,(ProviderHistory.promote (kept F) P),flag. split; [|exact (conj Step Effect)].
  exact (ProviderPacket.deliver w F D b xs m u k v t site o thread args Cont Valid Enter Reg payload Reply Decode).
Qed.

Section Adapter.
Context {extra : list Values.ptr} {count:nat} (files : Fin.t count -> file) (i : Fin.t count) (w : world).
Let A := files i.
Let ge := env A.
Let md := program A.
Context (n:name) (base:Z) (g:func) (generic:Z) (key:string) (d:call_result) (args:list arg).

(** A provider owes a witness only for a successful non-free call.
    The existing row continues to handle free and stopped helpers. *)
Definition supply :=
  let b := Binding key g ge in
  forall origin how s xs m p u F thread D,
  let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
  site_name s = n -> site_result s = d -> site_args s = args ->
  get_reg S64 RSI u = base -> represents_memory w u m -> SelectLibrary.target u = generic ->
  nth_error (code A) p = Some generic_line ->
  nth_error (code A) (S p) = Some (ins "test" "b" [imm 1;reg "al"]) ->
  limit u <= stack (call_machine c) - 24 + SelectVariadicDepth.promotion_depth args ->
  continuation F = k -> valid_context w F c ->
  BufferedOrigin.generic w md origin how F c (buffer_args args) ->
  entered_generic F w c (buffer_args args) -> registered_generic w thread c F D ->
  is_free_name n = false -> forall v, call_helper (rt A) key u = Some v ->
  reply extra w ge s b xs m u k F D v.

Theorem success : supply -> ColdOutsideInvoke.success (extra:=extra) files i w n base g generic key d args.
Proof.
  intros Give. unfold ColdOutsideInvoke.success. cbv zeta. intros origin how s xs m p u F thread D Name Result Args Base Mem Dest Line Test Space Cont Valid Source Enter Reg Ordinary v Go.
  destruct (Give origin how s xs m p u F thread D Name Result Args Base Mem Dest Line Test Space Cont Valid Source Enter Reg Ordinary v Go)
    as (o & t & J & ro & Delivery & Step & Safe).
  exact (ColdProduce.answer extra w (addr A) ge s (Binding key g ge) xs m p u F D v o t (outer F) J ro Go Delivery Step Safe).
Qed.

(** The stronger packet contract adds exactly the successful reply.
    The free adapter takes a core step and a refusal returns no heap. *)
Theorem split_packet abort :
  OutsideRow.packet (ColdProduce.leaf extra) files i w abort n base g generic key d args <->
  OutsideRow.packet (E_roots extra) files i w abort n base g generic key d args /\
  ColdOutsideInvoke.success (extra:=extra) files i w n base g generic key d args.
Proof.
  unfold OutsideRow.packet,ColdOutsideInvoke.success. cbv zeta. split.
  - intro Grant. split;
      intros origin how s xs m p u F thread D Name Result Args Base Mem Dest Line Test Space Cont Valid Source Enter Reg;
      specialize (Grant origin how s xs m p u F thread D Name Result Args Base Mem Dest Line Test Space Cont Valid Source Enter Reg).
    + destruct (call_helper (rt (files i)) key u) eqn:Go; [|exact Grant].
      unfold SelectLibrary.library_answer in *. cbn [symbol_name] in *. rewrite Go in Grant |- *.
      destruct Grant as (o & t & Delivery & Effect & Boundary). exists o,t. split; [exact Delivery|].
      split; [|exact Boundary]. unfold OutsideRow.effect in *. destruct (is_free_name (site_name s)); [exact Effect|exact (proj1 Effect)].
    + intros Ordinary v Go. rewrite Go in Grant. unfold SelectLibrary.library_answer in *. cbn [symbol_name] in *.
      rewrite Go in Grant |- *. destruct Grant as (o & t & Delivery & Effect & Boundary).
      unfold OutsideRow.effect in Effect. rewrite Name,Ordinary in Effect. exists o,t. exact (conj Delivery (conj Effect Boundary)).
  - intros [Row Grant] origin how s xs m p u F thread D Name Result Args Base Mem Dest Line Test Space Cont Valid Source Enter Reg.
    specialize (Row origin how s xs m p u F thread D Name Result Args Base Mem Dest Line Test Space Cont Valid Source Enter Reg).
    destruct (call_helper (rt (files i)) key u) as [v|] eqn:Go; [|exact Row].
    specialize (Grant origin how s xs m p u F thread D Name Result Args Base Mem Dest Line Test Space Cont Valid Source Enter Reg).
    unfold SelectLibrary.library_answer in *. cbn [symbol_name] in *. rewrite Go in Row,Grant |- *.
    destruct (is_free_name n) eqn:Free.
    + destruct Row as (o & t & Delivery & Effect & Boundary). exists o,t. split; [exact Delivery|]. split; [|exact Boundary].
      unfold OutsideRow.effect in *. now rewrite Name,Free in Effect |- *.
    + destruct (Grant eq_refl v eq_refl) as (o & t & Delivery & Effect & Boundary).
      exists o,t. split; [exact Delivery|]. split; [|exact Boundary]. unfold OutsideRow.effect. now rewrite Name,Free.
Qed.

(** The loader can provide one framed row. The dispatch proof can use
    its ordinary projection without changing the object or its tag. *)
Theorem split_row locate abort sig :
  row (ColdProduce.leaf extra) files locate i w abort n base g generic key Adapter sig d args <->
  row (E_roots extra) files locate i w abort n base g generic key Adapter sig d args /\
  ColdOutsideInvoke.success (extra:=extra) files i w n base g generic key d args.
Proof.
  split.
  - intros (Low & Name & Find & Ext & Symbol & Max & Pin & Away & Entry & Kind & [Packet] & Header).
    apply split_packet in Packet as [Old Grant]. split; [|exact Grant].
    do 10 (split; [assumption|]). split; [now constructor|exact Header].
  - intros [(Low & Name & Find & Ext & Symbol & Max & Pin & Away & Entry & Kind & [Packet] & Header) Grant].
    do 10 (split; [assumption|]). split; [|exact Header]. constructor. apply split_packet. now split.
Qed.
End Adapter.

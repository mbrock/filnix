(** The same library reply serves callers in all three entry modes.
    On success the caller needs the delivered packet and the IR step.
    On failure it needs a terminal explanation for the current frame. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectTerms Layout Amd64Word Amd64Machine Amd64Flow Amd64File Located SelectRep
  SelectFile SelectRuntime SelectContext SelectIndirectLink SelectImport SelectFramedSafety OpenIR
  SelectCrossEdge OutsideRow SelectDriver.
From Backend Require BufferedOrigin SelectLibrary SelectVariadicDepth SelectFreeLocated SelectFreeLink
  Provider LinkedIR.
Import ListNotations.
Local Open Scope Z_scope.
Section Answer.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world) (abort : string -> machine -> Provider.refusal -> Prop).
Let A := files i.
Let a := addr A.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Context (n : name) (base : Z) (g : func) (generic : Z) (key : string) (sig:Z)
  (l:lconfig) (s:call_site) (xs:list Values.word).
Let cfg := config_of lo l.
Let m := lc_mem l.
Hypothesis Site : site_name s = n.
Hypothesis At : indirect_site ge cfg s.
Hypothesis Args : map_option (arg_x ge (fr_env (c_frame cfg))) (site_args s) = Some xs.
Hypothesis Free : ge_free ge = free_res.

Lemma stopped result c u why : external_target ge n = true ->
  (if is_free_name n then n = free_name /\ g = free_signature n /\ key = SelectFreeLink.adapter else True) ->
  free_stop n (site_result s) (site_args s) xs m u why ->
  finished result ge lo c l (RuntimeStop key why) u.
Proof.
  intros Ext Pin (Name & p & words & Conv & [Data Aux] & [->|(reason & Freed & How)]).
  - left. exact I.
  - subst n. rewrite Name in Pin. destruct Pin as (_ & _ & ->).
    rewrite <- Name in Conv. right. exists l,reason. split; [apply rt_refl|]. split.
    + exact (SelectFreeLocated.failed md ge l s xs p words At Args ltac:(now rewrite Name) Ext Conv
        ltac:(now rewrite Free) reason Freed).
    + destruct How as [->|[-> Global]].
      * left. exists (fun _ => false),CNone. now left.
      * right. right. split; [reflexivity|]. split; [reflexivity|].
        change (word_at u (tls u + thread_cc_inline_buffer) = ptr_addr p) in Data.
        change (free_global m u (word_at u (tls u + thread_cc_inline_aux_buffer))
          (word_at u (tls u + thread_cc_inline_buffer)) reason). now rewrite Data.
Qed.

Definition reply E F D inner k v := exists o t,
  SelectLibrary.library_delivery F (rebind w D) inner k v s o t /\
  (if is_free_name (site_name s) then SelectFreeLocated.success ge l s xs t /\ fn_ret (call_function inner) = RVoid
   else LinkedIR.accepted E ge s xs m o t) /\
  forall e, returned_env (site_result s) o (fr_env (c_frame cfg)) = Some e ->
    open_step E ge cfg (resume_external cfg s e t).

Lemma answer {extra} (L:LinkedIR.links) origin how p u F thread D result c :
  row (E_roots extra) files locate i w abort n base g generic key Adapter sig (site_result s) (site_args s) ->
  L ge n = None -> (match site_result s with CVoid | CResult _ (P | W | L | Double) => True | _ => False end) ->
  get_reg S64 RSI u = base -> represents_memory w u m ->
  let k := address_of a (S p) in let inner := invoke (Binding key g ge) xs m u k in
  nth_error (code A) p = Some generic_line ->
  nth_error (code A) (S p) = Some (ins "test" "b" [imm 1;reg "al"]) ->
  limit u <= stack (call_machine inner) - 24 + SelectVariadicDepth.promotion_depth (site_args s) ->
  continuation F = k -> valid_context w F inner ->
  BufferedOrigin.generic w md origin how F inner (buffer_args (site_args s)) ->
  entered_generic F w inner (buffer_args (site_args s)) -> registered_generic w thread inner F D ->
  match call_helper (rt A) key u with
  | Some v => reply (LinkedIR.E_link_roots extra L) F D inner k v
  | None => exists why, helper_stop (rt A) key u = Some why /\ finished result ge lo c l (RuntimeStop key why) u
  end.
Proof.
  intros Row Link Shape Base Mem k inner Line Test Space Cont Valid Source Enter Registered.
  pose proof Row as (_ & _ & _ & Ext & _ & _ & Pin & _ & _ & _ & Service & Header).
  assert (Dest : SelectLibrary.target u = generic).
  { unfold SelectLibrary.target. rewrite Base. destruct (fast_object w n) as [[actual entry]|].
    - destruct Header as (_ & _ & _ & _ & _ & Words). destruct (Words u _ Mem) as (_ & _ & _ & Word & _). exact Word.
    - destruct Header as (_ & (_ & Words) & _). exact (proj2 (proj2 (proj2 (Words u _ Mem)))). }
  destruct Service as [Packet].
  specialize (Packet origin how s xs m p u F thread D Site eq_refl eq_refl Base Mem Dest
    Line Test Space Cont Valid Source Enter Registered).
  cbn zeta in Packet. fold A in Packet. destruct (call_helper (rt A) key u) as [v|] eqn:Call.
  2: { destruct Packet as (why & Stop & Reason). exists why. split; [exact Stop|].
    destruct Reason as [Allowed|Failed]; [left; eapply Provider.excused; exact Allowed|now apply stopped]. }
  unfold reply. rewrite Site. destruct (is_free_name n) eqn:IsFree.
  2: { unfold SelectLibrary.library_answer in Packet. cbn [symbol_name] in Packet. fold A in Packet. rewrite Call in Packet.
       destruct Packet as (o & t & Delivery & Effect & Boundary).
       unfold effect in Effect. rewrite Site,IsFree in Effect.
       assert (E : LinkedIR.E_link_roots extra L ge s xs m o t).
       { exists O. split; [now rewrite Site|exact Effect]. }
       exists o,t. split; [exact Delivery|]. split; [exact (conj E Boundary)|].
       intros e Return. eapply open_return; [right; apply ordinary_site; split; [exact At|now rewrite Site]|exact Args|exact E|exact Return]. }
  unfold SelectLibrary.library_answer in Packet. cbn [symbol_name] in Packet. fold A in Packet. rewrite Call in Packet.
  destruct Packet as (o & t & Delivery & Effect & Boundary). exists o,t. split; [exact Delivery|].
  destruct Pin as (_ & Decl & _). assert (Void : fn_ret (call_function inner) = RVoid).
  { change (fn_ret g = RVoid). now rewrite Decl. }
  split.
  - split; [|exact Void]. unfold SelectFreeLocated.success. rewrite Site.
    split; [exact IsFree|]. split; [exact Ext|]. split.
    + unfold effect in Effect. rewrite Site, IsFree in Effect. destruct Effect as (ptr & words & Conv & Release).
      exists ptr,words. fold A ge in Release. rewrite Free in Release |- *. auto.
    + refine (LinkedIR.region_bounds _ _ _ _ (Boundary _)).
      destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit & Empty & _). now split.
  - intros e Return. apply open_core. destruct At as (Live & q & b & Here & Value & _ & Check & Absent).
    destruct Delivery as (K & ro & arrays & _ & _ & _ & _ & (body & _ & Cell) & _).
    exact (free_step (E_roots extra) ge cfg s q b xs o t e (rebind w D) K ro inner v body Live Here Value Check Absent
      ltac:(now rewrite Site) ltac:(now rewrite Site) Args Free Void Shape Cell Effect Return).
Qed.
End Answer.

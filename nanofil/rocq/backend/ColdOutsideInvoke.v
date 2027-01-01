(** A library call must account for both the machine transfer and the source step. The adapter row supplies
    the relation between the two results. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectTerms Layout Amd64Word Amd64Machine Amd64Flow Amd64File Located SelectRep
  SelectRuntime SelectContext SelectIndirectLink SelectImport SelectFramedSafety OpenIR SelectCrossEdge
  OutsideRow SelectDriver SelectRouting Amd64AuditCompiler.
From Backend Require Provider ImagePolicy SelectRun LinkedIR BufferedOrigin SelectVariadicDepth OutsideRun
  ColdLinked ColdProduce Answer SelectFreeLocated SelectLibrary.
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {extra : list Values.ptr}.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world) (abort : string -> machine -> Provider.refusal -> Prop).
Let A := files i.
Let ge := env A.
Let md := program A.
(** Only a successful ordinary import needs a framed grant. The original
    row still justifies a refusal or a call to the free adapter. *)
Definition success (n:name) (base:Z) (g:func) (generic:Z) (key:string) d args :=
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
  SelectLibrary.library_answer w (addr A) ge (ColdProduce.leaf extra) s b xs m p u F D.
Let lo := layout_of md.
Context (relocate:Fin.t count -> string -> option Z)
  (owned : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
  (result : FileCall.exit_contract) (L:LinkedIR.links) (cut:nat -> bool)
  (inv:function_call -> lconfig -> nat -> machine -> Prop) (c:function_call) (l:lconfig).
Let E := ColdLinked.framed extra L.
Theorem invoke_at base g generic key sig site xs p u origin how F thread D :
  let n := site_name site in let m := lc_mem l in let b := Binding key g ge in
  row (E_roots extra) files locate i w abort n base g generic key Adapter sig (site_result site) (site_args site) ->
  success n base g generic key (site_result site) (site_args site) ->
  L ge n = None -> (match site_result site with CVoid | CResult _ (P | W | Syntax.L | Double) => True | _ => False end) ->
  indirect_site ge (config_of lo l) site ->
  map_option (arg_x ge (fr_env (c_frame (config_of lo l)))) (site_args site) = Some xs -> ge_free ge = free_res ->
  get_reg S64 RSI u = base -> represents_memory w u m ->
  8 <= stack u -> owned c m u (stack u-8) 8 Write ->
  forall os (a:addresses (rt A) (output_lines os)) (route:routing a),
  A = File md (output_lines os) (rt A) a ge (table A) ->
  (forall x v, SelectRun.leaves (policy_of route) x v = ImagePolicy.leaves files locate relocate i x v) ->
  let k := address_of a (S p) in let inner := invoke b xs m u k in
  nth_error (output_lines os) p = Some generic_line ->
  nth_error (output_lines os) (S p) = Some (ins "test" "b" [imm 1;reg "al"]) ->
  limit u <= stack (call_machine inner) - 24 + SelectVariadicDepth.promotion_depth (site_args site) ->
  continuation F = k -> valid_context w F inner ->
  BufferedOrigin.generic w md origin how F inner (buffer_args (site_args site)) ->
  entered_generic F w inner (buffer_args (site_args site)) -> registered_generic w thread inner F D ->
  (forall v o t, SelectLibrary.library_delivery F (rebind w D) inner k v site o t ->
    (if is_free_name n then SelectFreeLocated.success ge l site xs t /\ fn_ret (call_function inner) = RVoid
     else LinkedIR.accepted E ge site xs m o t) ->
    run_by route (OutsideStep:=E) owned result ge lo cut inv c (cut (S p)) l (S p) v) ->
  run_by route (OutsideStep:=E) owned result ge lo cut inv c false l p u.
Proof.
  intros n m b Row Grant Link Shape Site Args Free Base Mem Low Stack os a route Listing Policy k inner Line Test Room Cont Context Source Enter Reg End.
  pose proof (Answer.answer files locate i w abort n base g generic key sig l site xs eq_refl Site Args Free L origin how p u F thread D result c
    Row Link Shape Base Mem) as Reply.
  pose proof (fun (r:routing (addr A)) accept => OutsideRun.step files locate i w abort r relocate owned result E cut inv c l
    (E_roots extra) n base g generic key sig _ _ p u accept Row Base Mem) as Step.
  assert (Dest : SelectLibrary.target u = generic).
  { destruct Row as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Header).
    unfold SelectLibrary.target. rewrite Base. destruct (fast_object w n) as [[actual entry]|].
    - destruct Header as (_ & _ & _ & _ & _ & Words). destruct (Words u _ Mem) as (_ & _ & _ & Word & _). exact Word.
    - destruct Header as (_ & (_ & Words) & _). exact (proj2 (proj2 (proj2 (Words u _ Mem)))). }
  specialize (Grant origin how site xs m p u F thread D eq_refl eq_refl eq_refl Base Mem Dest).
  fold A in Reply,Step,Grant. rewrite Listing in Reply,Step,Grant.
  specialize (Reply Line Test Room Cont Context Source Enter Reg).
  refine (Step route _ Line Policy Low Stack Reply _).
  intros v Go (o & t & Delivery & Safe & _). fold n in Safe.
  destruct (is_free_name n) eqn:Kind.
  - exact (End v o t Delivery Safe).
  - pose proof (Grant Line Test Room Cont Context Source Enter Reg eq_refl v Go) as Given.
    destruct (ColdProduce.success extra L w a ge site b xs m p u F D v Link Given Go) as (out & last & Delivered & Accepted & _).
    exact (End v out last Delivered Accepted).
Qed.
End Run.

(** A direct call saves a return address but skips the [[thunk]] that
    would normally load the function object. We record which arguments
    the caller sent and which result lets it resume at that address. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEntry SelectCrossEdge FunctionImage FileCuts ImageViews.
From Backend Require DirectProvider LinkedIR LinkedRows ImagePolicy ImageAdmission ImageRoutes ImageCore SelectRun SelectRouting
  UniqueCheck StructureCheck ImageOpcode SelectFileExit SelectReturn PacketRoot ReturnCut.
From Backend Require Located OpenLocated OpenReplay OpenIR SelectInv SelectBank SelectDriver.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Offer.
Import Located OpenLocated OpenReplay OpenIR SelectInv SelectBank.

(** A compiled callee starts with the memory the caller reached in the IR.
    That memory must still have room for the caller's reserved local objects. *)
Definition at_offer w L ge c m :=
  (exists d, open_ir_reaches (LinkedIR.E_link L) ge c d /\ c_mem d = m) /\
  preserves w (call_memory c) m.

(** A reachable memory alone does not tell us where the argument
    pointers came from. Keep the read at the selected instruction so
    the caller can justify each pointer in the callee's packet. *)
Definition picked w L A c site xs m :=
  let ge := env A in let md := program A in let lo := SelectDriver.layout_of md in
  at_offer w L ge c m /\ exists l, open_reached (LinkedIR.E_link L) md ge c l /\
    lc_mem l = m /\ open_site ge (config_of lo l) site /\
    map_option (arg_x ge (fr_env (c_frame (config_of lo l)))) (site_args site) = Some xs.

(** No active frame holds local objects at this call, so the caller can
    recover its entire reservation before passing control to the callee. *)
Lemma selected w L md ge c l : program_ok md ge -> ready w md c ->
  open_reached (LinkedIR.E_link L) md ge c l ->
  lf_locals (lc_frame l) = [] ->
  Forall (fun p => local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) (lc_callers l) ->
  balance w true c (lc_frame l) (lc_callers l) (lc_mem l) -> at_offer w L ge c (lc_mem l).
Proof.
  intros (Valid & Plain & Reads & Env) Ready Reach Nil Empty Bank. split.
  - destruct (open_reached_live _ _ _ _ _ _ Valid Plain Reads Env Ready Reach) as (d & Inv & _ & Path).
    exists d. split; [exact Path|now destruct Inv].
  - assert (E : flat_map (fun p => lf_locals (fst p)) (lc_callers l) = []).
    { clear - Empty. induction Empty as [|p ps [_ Eq] _ IH]; [reflexivity|]. cbn. now rewrite Eq. }
    unfold balance in Bank. rewrite Nil,E in Bank.
    refine (refund w c [] (lc_mem l) (lc_mem l) _ eq_refl).
    intros H T n N R. apply (Bank H T _ n (Z.le_refl _) N). now destruct (local_space w).
Qed.
End Offer.

Section Request.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Let k p := address_of (addr A) (S p).
Definition answer c j D' b xs m u p v := SelectCrossProtect.slots_at c v /\ exists o last,
  ReturnCut.result (extra:=nil) L (active_world V j D') (environment b) (invoke b xs m u (k p)) (Returned (k p)) v o last.
Definition visiting c p n j q u receive := let line := ins0 "call" [plt (DirectProvider.sym_of n)] in
  DirectProvider.check files locate relocate V i n = true /\
  (value_only_import (program A) n \/ outside_name (program A) n) /\
  foreign files locate relocate i line u = Some (j,q) /\ getter_route files locate i j q n /\
  pushable files i p u /\ stack u mod 16 = 0 /\ limit u = limit (call_machine c) /\
  limit u - stack_slack <= stack u - 8 /\ stack u <= stack (call_machine c) /\
  (exists m, represents_memory w u m) /\ DirectProvider.contract files locate relocate V i D c /\
  getter_request files w c i j n line u receive.
Inductive request (c:function_call) (p:nat) : line -> machine -> (machine -> Prop) -> Prop :=
| public name j q site b xs m F thread D' u :
  overrides files units i name j q -> pushable files i p u ->
  direct_ask w A c site b xs m p u F thread D' name ->
  picked w L A c site xs m ->
  request c p (ins0 "call" [sym name]) u (answer c j D' b xs m u p)
| getter n j q u receive : visiting c p n j q u receive ->
  request c p (ins0 "call" [plt (DirectProvider.sym_of n)]) u receive.
Definition policy := SelectRun.Policy (ImagePolicy.prefix files locate relocate i)
  (ImagePolicy.leaves files locate relocate i) request (fun _ _ => True).
Lemma extends : SelectRun.extends_here (addr A) policy.
Proof. exact (ImagePolicy.extend files locate units relocate w L i). Qed.
Hypothesis Linked : image_linked files locate units relocate.
Definition mode (S : services_at files locate V i) := SelectRouting.ImageRun (addr A) policy
  (fun x => locate x = None) extends (ImageOpcode.ordinary files locate relocate i)
  (ImageRoutes.runtime files locate units relocate V i Linked S).
Hypothesis Good : built A.
Definition rows_for W n := forall f block d args sig dst,
  outside_name (program A) n -> In (IFunc f) (program A) -> In block (fn_blocks f) ->
  In (Call d (Global n) args) (b_insts block) -> fast_object W n = Some (sig,dst) ->
  exists b, table A n = Some b /\ find_fn (env A) n = None /\ external_target (env A) n = true /\
    is_free_name n = false /\ fn_name (callee b) = n /\ fn_ret (callee b) = Abi.result_ret d /\
    map fst (fn_params (callee b)) = map SelectPacket.arg_class args /\ symbol_name b = impl_symbol sig (name_text n).
Definition fast_rows W := forall n, rows_for W n.

(** Only a call that crosses into a compiled file needs a destination
    in the image. A library call stays with the caller's [[thunk]]. *)
Definition routes (B:footprint) (origin:function_call) := forall site b xs m p u F thread D' name j q,
  let T := files j in
  direct_ask (active_world V i B) A origin site b xs m p u F thread D' name -> overrides files units i name j q ->
  direct_route L A T site b q /\ find_fn (env T) (site_name site) = Some (Semantics.Defined (callee b)).

(** A program can contain calls that it never makes. We check where
    every call would go, but require space for the callee only when
    the machine actually calls it. *)
Definition links (B:footprint) (origin:function_call) := let W := active_world V i B in
  fast_rows W /\
  PacketRoot.stack_space W origin /\ routes B origin.
Hypothesis Place : placed files locate units relocate.
Lemma admit (sites : world -> id -> function_call -> Prop) c site b xs m p u F thread D' name j q :
  let inner := invoke b xs m u (k p) in
  ImageAdmission.entry_with files sites w i c -> overrides files units i name j q ->
  direct_ask w A c site b xs m p u F thread D' name ->
  direct_route L A (files j) site b q -> cross_file_entry (active_world V j D) (program (files j)) c inner ->
  honest (active_world V j D') (rt (files j)) -> sites (active_world V j D') j inner ->
  foreign files locate relocate i (ins0 "call" [sym name]) u = Some (j,q) /\
  unique_line files locate i (S p) /\ direct_route L A (files j) site b q /\
  ImageAdmission.entry_with files sites (active_world V j D') j inner /\
  ready (active_world V j D') (program (files j)) inner /\
  stack (call_machine inner) < stack (call_machine c) /\ SelectReturn.caller_pc (call_machine inner) = k p.
Proof.
  intros inner Entry Over Ask Route Cross Runtime Sites.
  pose proof (ImageRoutes.redirect files locate units relocate i Linked (ins0 "call" [sym name]) u name j q eq_refl Over) as Away.
  pose proof Ask as (_ & _ & _ & _ & _ & _ & At & Bound & _ & Cont & Wire & _ & Context & Enter & Source & Reg).
  assert (Unique:unique_line files locate i (S p)).
  { apply (UniqueCheck.unshared files locate units relocate i _ Place).
    - eapply Amd64File.returns_to; eassumption.
    - intros t r Share. pose proof (UniqueCheck.direct_spelling files locate units relocate i p _ name t r
        (StructureCheck.structure files i) Good Share At eq_refl). discriminate. }
  pose proof (ImageAdmission.child files locate V i D c sites j p F thread D' inner (proj1 Over) Unique
    (proj1 Entry) Cont Wire Context Enter Source Reg Cross Runtime Sites) as Child.
  destruct Source as (Valid & Ready & Base & Loan & Less & Links & Rows & Map & Args).
  split; [exact Away|]. split; [exact Unique|]. split; [exact Route|]. split; [exact Child|].
  split; [|exact (conj Less (eq_trans (proj1 Enter) Cont))].
  destruct (proj1 (proj2 Child)) as [Fixed|Generic]; [exact Fixed|].
  destruct (PacketRoot.Generic.initial_call _ _ _ Generic) as (_ & Adapter & _).
  destruct Cross as (_ & _ & _ & _ & _ & _ & _ & Nonvar & _).
  unfold PacketRoot.adapter in Adapter. fold inner in Nonvar. rewrite Nonvar in Adapter. discriminate.
Qed.
End Request.

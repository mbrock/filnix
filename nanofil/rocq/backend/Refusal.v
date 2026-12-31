(** A short packet reaches the adapter, but never its body. Keep the
    caller's IR state until the argument-size reporter stops the machine. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Memory Amd64ProcedureLoop Amd64File
  Gimso SelectRep SelectTerms SelectRuntime SelectContext SelectImport SelectIndirectLink SelectCrossEdge FunctionImage ImageViews.
From Backend Require LinkedIR BufferEntry.
From Backend Require GenericMiss BufferedOrigin AdapterLabel.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma only_short f r args xs why : indirect_call_conv f r args xs = Some (ConvTrap why) <->
  (List.length args < List.length (fn_params f))%nat /\ why = ArgumentSize.
Proof.
  unfold indirect_call_conv. rewrite length_map. destruct (Nat.ltb_spec (List.length args) (List.length (fn_params f))).
  - split; [intros [= <-];auto|intros [_ ->]; reflexivity].
  - destruct (map2_option _ _ _); split; discriminate || lia.
Qed.

(** We put the provider first in a synthetic environment to exhibit
    the IR trap. The linked semantics has no step at all for this
    conversion, so the caller cannot receive a result. *)
Definition resolve ge f := mkEnvironment (IFunc f :: ge_module ge) (ge_globals ge) (ge_free ge)
  (ge_registry ge) (ge_opaque ge).
Lemma resolved_trap ge cfg site f xs why : indirect_site ge cfg site -> fn_name f = site_name site ->
  map_option (arg_x ge (fr_env (c_frame cfg))) (site_args site) = Some xs ->
  indirect_call_conv f (site_result site) (site_args site) xs = Some (ConvTrap why) ->
  Semantics.step (resolve ge f) cfg = Done (Semantics.Trap why).
Proof.
  intros (Safe & q & b & At & Value & Global & Check & _) Name Args Conv.
  assert (Same : forall a, arg_x (resolve ge f) (fr_env (c_frame cfg)) a = arg_x ge (fr_env (c_frame cfg)) a)
    by (intros [k [n|n|n]];reflexivity).
  assert (Eval : map_option (arg_x (resolve ge f) (fr_env (c_frame cfg))) (site_args site) = Some xs).
  { rewrite <- Args. generalize (site_args site). induction l; [reflexivity|]. cbn [map_option]. now rewrite Same,IHl. }
  change (value_x (resolve ge f) (fr_env (c_frame cfg)) F (Tmp q) = Some (WPtr (mkPtr b (Fn (site_name site))))) in Value.
  change (function_check_res (resolve ge f) (mkPtr b (Fn (site_name site))) = Some ok) in Check.
  unfold Semantics.step. cbn zeta. rewrite At,Safe. cbn -[value_x arg_x map_option function_check_res find_fn indirect_call_conv doomed_result].
  rewrite Value,Eval,Check. cbn -[find_fn indirect_call_conv doomed_result].
  unfold find_fn. cbn [resolve ge_module find_direct]. rewrite Name. unfold name_eqb. rewrite term_eqb_refl.
  cbn -[indirect_call_conv doomed_result]. rewrite Conv. cbn [doomed_result]. rewrite Safe. reflexivity.
Qed.

Lemma no_effect L ge dst f s xs m o t why : L ge (site_name s) = Some (dst,f) ->
  indirect_call_conv f (site_result s) (site_args s) xs = Some (ConvTrap why) ->
  ~ LinkedIR.accepted (LinkedIR.E_link L) ge s xs m o t.
Proof.
  intros Route Trap [[[|n] Run] _].
  - destruct Run as [Bad _]. congruence.
  - change (LinkedIR.extend L (LinkedIR.E_n L n) ge s xs m o t) in Run.
    unfold LinkedIR.extend,LinkedIR.extend_roots in Run. rewrite Route in Run.
    destruct Run as (_ & _ & ys & words & fr & fuel & ir & raw & Converted & _). congruence.
Qed.

Section Stopped.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable j : id.
Let B := files j.
Definition reporter := ins0 "call" [plt "filc_cc_args_check_failure"].
Lemma halt pc h v : foreign files locate relocate j reporter v = None ->
  routed_line files locate relocate j reporter = reporter ->
  label_pc (code B) "filc_cc_args_check_failure" = None ->
  FunctionImage.step files locate relocate j pc h reporter v =
    Some (done (Reporter (Semantics.Trap ArgumentSize)),v).
Proof.
  intros Local Same NoLabel. unfold FunctionImage.step. rewrite Local,Same.
  assert (D : file_decode (code B) reporter = Some (Extra (Report (Semantics.Trap ArgumentSize)))).
  { unfold reporter,file_decode. cbn [local_call helper_form ins0 plt]. now rewrite NoLabel. }
  cbn zeta. fold B. rewrite (reporter_stop (addr B) h pc _ _ v D). reflexivity.
Qed.

(** Each instruction must stay in this file with an unchanged log.
    The only memory accesses allowed here are stack writes, within
    the original caller's reserved area. This is the first case of
    the same ownership predicate that a getter uses. *)
Definition stack_writes (origin : function_call) pc v := forall a, amd64_attempts (addr B) pc v a ->
  let s := call_machine origin in access_rights a = Write /\
  limit s - stack_slack <= access_address a /\ access_address a + access_size a <= stack s.
Lemma owned origin pc v ir : stack_writes origin pc v -> forall a, amd64_attempts (addr B) pc v a ->
  owns BufferEntry.owned (rt B) (code B) origin ir v a.
Proof. intros H a Touch. destruct (H a Touch) as (_ & Low & High). left. left. intuition lia. Qed.

Inductive reaches_reporter (origin : function_call) : nat -> machine -> Prop :=
| report pc v : nth_error (code B) pc = Some reporter -> stack_writes origin pc v ->
    foreign files locate relocate j reporter v = None -> routed_line files locate relocate j reporter = reporter ->
    label_pc (code B) "filc_cc_args_check_failure" = None -> reaches_reporter origin pc v
| silent pc v op suf args : nth_error (code B) pc = Some (Ins op suf args) -> stack_writes origin pc v ->
    (forall h, exists q t, FunctionImage.step files locate relocate j pc h (Ins op suf args) v =
      Some (next j q None,t) /\ reaches_reporter origin q t) -> reaches_reporter origin pc v.

Lemma terminal origin pc v : reaches_reporter origin pc v -> forall op suf args h,
  nth_error (code B) pc = Some (Ins op suf args) ->
  FunctionImage.step files locate relocate j pc h (Ins op suf args) v = Some (done (Reporter (Semantics.Trap ArgumentSize)),v) \/
  exists q t, FunctionImage.step files locate relocate j pc h (Ins op suf args) v = Some (next j q None,t) /\ reaches_reporter origin q t.
Proof.
  intros X op suf args h Line. destruct X as [pc v At W A R N|pc v op' suf' args' At W S]; rewrite At in Line;
    injection Line as <- <- <-; [left;exact (halt _ _ _ A R N)|right;apply S].
Qed.

End Stopped.

Section Refused.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.

Definition refused_roots extra i p u j q D origin how (receive : machine -> Prop) := exists D' raw site cfg F,
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D origin how D' raw site cfg F /\
  indirect_call_conv (call_function raw) (site_result site) (site_args site) (call_arguments raw) = Some (ConvTrap ArgumentSize) /\
  reaches_reporter files locate relocate j origin q (call_machine raw) /\ receive = (fun _ => False).
Definition refused := refused_roots [].
Theorem tied i p u j q D origin how receive : refused i p u j q D origin how receive ->
  let A := files i in let B := files j in let ge := env A in
  (forall v, ~ receive v) /\ reaches_reporter files locate relocate j origin q (push_address u (address_of (addr A) (S p))) /\
  exists cfg site f xs, BufferedOrigin.reaches_from how (LinkedIR.E_link L) ge origin cfg /\ indirect_site ge cfg site /\
    L ge (site_name site) = Some (env B,f) /\
    Semantics.map_option (arg_x ge (fr_env (c_frame cfg))) (site_args site) = Some xs /\
    (List.length (site_args site) < List.length (fn_params f))%nat /\
    Semantics.step (resolve ge f) cfg = Done (Semantics.Trap ArgumentSize) /\
    forall o t, ~ LinkedIR.accepted (LinkedIR.E_link L) ge site xs (c_mem cfg) o t.
Proof.
  intros X A B ge.
  destruct X as (d & raw & site & cfg & F & P & Trap & Stop & ->). split; [tauto|].
  destruct P as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & Path & Site & _ & _ & Args & _ & _ & _ & _ & _ & _ & _ &
    Route & _ & Name & _ & _ & _ & -> & _).
  cbn [call_function call_arguments] in Trap. split; [exact Stop|].
  exists cfg,site,f,xs. split; [exact Path|]. split; [exact Site|]. split; [exact Route|]. split; [exact Args|].
  split; [exact (proj1 (proj1 (only_short _ _ _ _ _) Trap))|].
  split; [exact (resolved_trap _ _ _ _ _ _ Site Name Args Trap)|].
  intros o t. exact (no_effect _ _ _ _ _ _ _ _ _ _ Route Trap).
Qed.

(** The processor fixes the packet size in RDX. The entry label
    identifies the callee even if two accounts give different IR names.
    Its fixed prefix cannot be both short and long enough. *)
Theorem separate {extra} i p u j q D o how D' c bound r E a from reply : built (files j) ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D o how D' c bound r ->
  refused_roots extra i p u j q E a from reply -> False.
Proof.
  intros Good (raw1 & site1 & cfg1 & F1 & ys & words & fr & First & Ok & _)
    (d & raw2 & site2 & cfg2 & F2 & Second & Trap & _).
  destruct First as (_ & _ & _ & _ & _ & xs1 & f1 & sy1 & sg1 & th1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & Find1 & _ & _ & Label1 & Pc1 & -> & _ & _ & _ & Enter1 & _).
  destruct Second as (_ & _ & _ & _ & _ & xs2 & f2 & sy2 & sg2 & th2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & Find2 & _ & _ & Label2 & Pc2 & -> & _ & _ & _ & Enter2 & _).
  pose proof (AdapterLabel.same _ _ _ _ _ _ _ _ Good Find1 Find2 Label1 Label2 Pc1 Pc2) as Eq.
  subst f1. cbn [call_function call_arguments] in Ok,Trap.
  destruct Enter1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rdx1 & _).
  destruct Enter2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rdx2 & _).
  cbn [call_machine] in Rdx1,Rdx2. rewrite Rdx1 in Rdx2. unfold buffer_args in Rdx2. rewrite !length_map in Rdx2.
  apply only_short in Trap as [Short _].
  assert (Long : ~ (List.length (site_args site1) < List.length (fn_params f2))%nat).
  { intro Bad. pose proof (proj2 (only_short f2 (site_result site1) (site_args site1) xs1 ArgumentSize) (conj Bad eq_refl)). congruence. }
  lia.
Qed.
End Refused.

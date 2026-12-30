(** Replacing the answers for compiled getters must preserve the
    contracts for library calls. The file grants helper permissions
    only at names where the original library still answers. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Step Amd64Checks
  Amd64AuditTransfer Amd64AuditRegisters Amd64Procedure Gimso SelectFootprint SelectRep ImageViews SelectRuntime.
From Backend Require Import ImageEnvironment ImageRows Service ImageGraft.
Import ListNotations.
Local Open Scope Z_scope.

(* Every field of honest except the listed data arm and external_get reads the helper map only at valid calls. *)
Lemma extend w sy ch ch' hs : (forall s v, valid_call w s v -> ch' s v = ch s v) ->
  honest w (mkLinkage sy ch hs) ->
  (forall n g ro, imported_data w n = Some (g,ro) -> linked_data_getter (mkLinkage sy ch' hs) n (payload_base g) ro) ->
  (forall n b v m, imported w n = true -> function_lower w n = Some b ->
    represents_memory w v m -> stack v mod 16 = 0 -> 8 <= stack v -> accessible S64 (stack v-8) v = true -> exists t,
      ch' (getter_symbol (name_text n)) v = Some t /\ mapped t = mapped v /\
      (forall x, ~ (limit v - stack_slack <= x < stack v) -> bytes t x = bytes v x) /\
      kept_regs v t caller_saved /\ reg64_at t RAX = b /\ reg64_at t RDX = b) ->
  honest w (mkLinkage sy ch' hs).
Proof.
  intros Agree Old Data Get.
  assert (Back : forall name v t, valid_call w name v -> ch' name v = Some t -> ch name v = Some t)
    by (intros name v t V C; now rewrite <- (Agree name v V)).
  assert (Checked : forall name v t, checked_input w name v -> ch' name v = Some t -> ch name v = Some t)
    by (intros name v t V C; exact (Back name v t (checked_valid w name v V) C)).
  assert (Links : data_links w (mkLinkage sy ch' hs)).
  { intros n g ro Row. pose proof (linked_data _ _ Old n g ro Row) as Link. cbv zeta in *.
    destruct (existsb _ _) eqn:Listed; [|exact Link].
    destruct Link as (A & B & C & _). split; [exact A|]. split; [exact B|]. split; [exact C|].
    apply Data. unfold imported_data. now rewrite Listed. }
  destruct Old. constructor; unfold contract in *; cbn [call_helper helper_stop symbol_address] in *; eauto.
  all: try (intros; eauto using checked_valid; fail).
  - intros name v C NR E. rewrite (Agree _ _ (checked_valid _ _ _ C)) in E. eauto.
  - intros name v why C E. rewrite (Agree _ _ (checked_valid _ _ _ C)) in E. eauto.
  - unfold atomic_update in *. cbn [call_helper helper_stop] in *. intros c v K m ro arrays b p Input.
    rewrite (Agree _ _ (checked_valid _ _ _ Input)). now apply atomic_store_ok.
  - unfold atomic_update in *. cbn [call_helper helper_stop] in *. intros c v K m ro arrays b p Input.
    rewrite (Agree _ _ (checked_valid _ _ _ Input)). now apply atomic_cas_ok.
  - intros c v K m ro arrays V. rewrite (Agree _ _ V). now apply atomic_read_ok.
Qed.


Lemma named_function T n r : named (functions T) n = Some r ->
  In r (inventory T) /\ key r = n /\ exists b, value r = Function b.
Proof.
  intro N. destruct (named_spec _ _ _ N) as (_ & Mem & Key). unfold functions in Mem. apply filter_In in Mem as [Mem Kind].
  split; [exact Mem|]. split; [exact Key|]. destruct (value r); [discriminate|eauto].
Qed.

(* The listed data rows of a view are read rows of the table. *)
Lemma listed_row T i n g ro w : imported_data (view_of T i w) n = Some (g,ro) ->
  exists r, In r (inventory T) /\ In i (readers r) /\ key r = n /\ value r = Data g ro.
Proof.
  unfold imported_data. cbn [imported_data_names view_of data_cache]. destruct (existsb _ _) eqn:Listed; [|discriminate].
  apply existsb_exists in Listed as (k & Mem & Eq). apply term_eqb_eq in Eq. subst k.
  unfold imports in Mem. apply in_map_iff in Mem as (r & Key & Mem). apply filter_In in Mem as [Mem Test].
  apply andb_true_iff in Test as [Reads Kind]. destruct (value r) as [h so|] eqn:V; [|discriminate].
  unfold cache_at. destruct (filter _ _) as [|[k q] [|x xs]] eqn:E; try discriminate. cbn. intros [= ->].
  assert (Here : In (n,(h,so)) (filter (fun p => name_eqb n (fst p)) (caches T i))).
  { apply filter_In. split; [|cbn; apply term_eqb_refl]. unfold caches. apply in_flat_map. exists r. split; [exact Mem|].
    unfold data,cache_name,visible. rewrite V,Reads,orb_true_r,Key. now left. }
  rewrite E in Here. destruct Here as [Here|[]]. injection Here as -> <- <-.
  exists r. split; [exact Mem|]. split; [|now split].
  unfold reads in Reads. apply existsb_exists in Reads as (j & J & Eq). apply Nat.eqb_eq in Eq. now subst j.
Qed.

Lemma forced w rt n g ro : honest w rt -> imported_data w n = Some (g,ro) ->
  linked_data_getter rt n (payload_base g) ro.
Proof.
  intros H Row. unfold imported_data in Row. destruct (existsb _ _) eqn:Listed; [|discriminate].
  pose proof (linked_data _ _ H _ _ _ Row) as Link. cbv zeta in Link. rewrite Listed in Link. tauto.
Qed.

Lemma off T H s v : compiled T s = false -> answer (graft T H) s v = answer H s v.
Proof. unfold compiled,graft. cbn [answer]. destruct (route T s) as [r|]; [|reflexivity]. destruct (provider r); [discriminate|reflexivity]. Qed.

Lemma on T r : coherent T = true -> In r (inventory T) -> required r = true -> compiled T (getter r) = true -> exists j, provider r = Some j.
Proof. intros Ok R Req. unfold compiled. rewrite (routed T r Ok R Req). destruct (provider r); [eauto|discriminate]. Qed.

Theorem extended : extension_claim.
Proof.
  intros T H i md ge rt w Cand (Services & Sound & Headers).
  assert (Ok : coherent T = true).
  { unfold candidate in Cand. destruct (_ && _)%bool eqn:Checks in Cand; [|discriminate].
    rewrite !andb_true_iff in Checks. tauto. }
  split; [|exact (claim _ _ _ _ _ _ (graft_sound T H Ok Sound) Cand)].
  unfold candidate in Cand. destruct (_ && _)%bool in Cand; [|discriminate]. injection Cand as _ <-.
  apply Services.
  - intros s v. apply off.
  - reflexivity.
  - intros n g ro Comp Row. destruct (listed_row _ _ _ _ _ _ Row) as (r & R & I & <- & V).
    assert (Req : required r = true) by (unfold required; rewrite V; destruct (readers r); [contradiction|reflexivity]).
    destruct (on T r Ok R Req Comp) as [j P]. pose proof (routed T r Ok R Req) as Route.
    pose proof (based T r Ok R) as B. unfold pointer in B. rewrite V in B. cbn in B. destruct B as [Range Even].
    exists (witness (payload_base g) ro),(witness (payload_base g) ro),(mkRegion (global_id (payload_base g)) 0 GlobalData Live).
    split. { change (answer (graft T H) (getter r) (witness (payload_base g) ro) = Some (witness (payload_base g) ro)).
      unfold graft. cbn [answer]. rewrite Route,P. unfold fake. now rewrite V. }
    assert (Regs := pair_regs (payload_base g) (mkMachine (fun _ => 0) (fun _ => false)
      (fun x => if x =? payload_base g-2 then if ro then 2 else 0 else 0) (fun _ => true)) ltac:(lia)).
    split; [exact (proj1 Regs)|]. split; [exact (proj2 Regs)|]. split; [now apply witness_header|easy].
  - intros n b v m Comp Import Row History. cbn [imported function_lower view_of] in Import,Row.
    pose proof (Headers n b v m Comp Row History) as Head.
    unfold foreign_function in Import. unfold lower in Row. destruct (named (functions T) n) as [r|] eqn:N; [|discriminate].
    destruct (named_function _ _ _ N) as (R & <- & lw & V). cbn in Row. unfold pointer in Row. rewrite V in Row. injection Row as <-.
    assert (Req : required r = true) by (unfold required; now rewrite V).
    destruct (on T r Ok R Req Comp) as [j P]. pose proof (routed T r Ok R Req) as Route.
    unfold graft. cbn [answer]. unfold getter in Route. rewrite Route,P. unfold fake. rewrite V.
    destruct Head as (_ & _ & _ & _ & _ & Word). unfold word_at. rewrite Word, Z.eqb_refl. reflexivity.
Qed.

(* An honest raw service gives the assumption, so main's witnesses satisfy it. *)
Lemma services_from T i w H : (forall s v, compiled T s = true -> ~ valid_call w s v) ->
  honest w (runtime T H i) -> services T i w H.
Proof.
  intros Quiet Old K Same Stops Data Get. unfold runtime in *. destruct K as [ak sk]. cbn [answer stop] in *. subst sk.
  apply (extend _ _ (answer H)); [|exact Old| |].
  - intros s v Valid. destruct (compiled T s) eqn:C; [contradiction (Quiet s v C Valid)|now apply Same].
  - intros n g ro Row. destruct (compiled T (getter_symbol (name_text n))) eqn:C; [now apply Data|].
    destruct (forced _ _ _ _ _ Old Row) as (u & t & obj & Call & Rest). exists u,t,obj. split; [|exact Rest].
    cbn [call_helper] in *. now rewrite Same.
  - intros n b v m Import Row History Align Space Access.
    destruct (compiled T (getter_symbol (name_text n))) eqn:C.
    + pose proof (proj2 (linked_functions _ _ Old n b Row) v m History) as (Range & _).
      exists (pair_result b v). split; [exact (Get n b v m C Import Row History)|]. split; [reflexivity|]. split; [reflexivity|].
      split; [|apply pair_regs; lia]. intros x Other. unfold pair_result.
      rewrite !get_set_reg_other; [reflexivity| |]; intros ->; apply Other; cbn; tauto.
    + destruct (external_get _ _ Old n b v m Import Row History Align Space Access) as (t & Call & Rest).
      exists t. split; [|exact Rest]. cbn [call_helper] in Call. now rewrite Same.
Qed.
Theorem preserved : preserves_claim.
Proof.
  intros T H i w Ok Quiet Old. unfold runtime in *.
  apply (extend _ _ (answer H)); [|exact Old| |].
  - intros s v Valid. unfold graft. cbn [answer]. destruct (route T s) as [r|] eqn:Route; [|reflexivity].
    destruct (provider r) eqn:P; [|reflexivity]. exfalso. apply (Quiet s v); [|exact Valid].
    unfold compiled. now rewrite Route,P.
  - intros n g ro Row. destruct (listed_row _ _ _ _ _ _ Row) as (r & R & I & <- & V).
    assert (Req : required r = true) by (unfold required; rewrite V; destruct (readers r); [contradiction|reflexivity]).
    pose proof (routed T r Ok R Req) as Route. destruct (provider r) as [j|] eqn:P.
    + pose proof (based T r Ok R) as B. unfold pointer in B. rewrite V in B. cbn in B. destruct B as [Range Even].
      exists (witness (payload_base g) ro),(witness (payload_base g) ro),(mkRegion (global_id (payload_base g)) 0 GlobalData Live).
      split. { change (answer (graft T H) (getter r) (witness (payload_base g) ro) = Some (witness (payload_base g) ro)).
        unfold graft. cbn [answer]. rewrite Route,P. unfold fake. now rewrite V. }
      assert (Regs := pair_regs (payload_base g) (mkMachine (fun _ => 0) (fun _ => false)
        (fun x => if x =? payload_base g-2 then if ro then 2 else 0 else 0) (fun _ => true)) ltac:(lia)).
      split; [exact (proj1 Regs)|]. split; [exact (proj2 Regs)|]. split; [now apply witness_header|easy].
    + destruct (forced _ _ _ _ _ Old Row) as (u & t & obj & Call & Rest). exists u,t,obj. split; [|exact Rest].
      change (answer (graft T H) (getter r) u = Some t). change (answer H (getter r) u = Some t) in Call.
      unfold graft. cbn [answer]. now rewrite Route,P.
  - intros n b v m Import Row History Align Space Access.
    pose proof (proj2 (linked_functions _ _ Old n b Row) v m History) as Head.
    destruct (external_get _ _ Old n b v m Import Row History Align Space Access) as (t & Call & Rest).
    cbn [imported function_lower view_of] in Import,Row.
    unfold foreign_function in Import. unfold lower in Row. destruct (named (functions T) n) as [r|] eqn:N; [|discriminate].
    destruct (named_function _ _ _ N) as (R & <- & lw & V). cbn in Row. unfold pointer in Row. rewrite V in Row. injection Row as <-.
    assert (Req : required r = true) by (unfold required; now rewrite V).
    pose proof (routed T r Ok R Req) as Route. unfold graft. cbn [answer]. unfold getter in Route. rewrite Route.
    destruct (provider r) eqn:P; [|exists t; split; [exact Call|exact Rest]].
    unfold fake. rewrite V. destruct Head as (Range & _ & _ & _ & _ & Word). unfold word_at. rewrite Word, Z.eqb_refl.
    exists (pair_result lw v). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|apply pair_regs; lia]. intros x Other. unfold pair_result.
    rewrite !get_set_reg_other; [reflexivity| |]; intros ->; apply Other; cbn; tauto.
Qed.

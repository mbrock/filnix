(** A file may ask for a [[getter]] witness even when the image calls
    another file directly. We construct that witness for compiled data
    and use the header tag to rule out a function posing as data. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Step Amd64Checks
  Amd64AuditTransfer Amd64AuditRegisters Gimso SelectFootprint ImageViews SelectRuntime.
From Backend Require EmitInst.
From Backend Require Import ImageEnvironment ImageRows.
Import ListNotations.
Local Open Scope Z_scope.

Lemma witness_header b ro : 16 <= b < 2^48 -> Z.even b = true ->
  header_at (set_reg S64 RCX b (witness b ro)) b (mkRegion (global_id b) 0 GlobalData Live) ro.
Proof.
  intros Range Even.
  assert (Byte : read_at S8 (bytes (set_reg S64 RCX b (witness b ro))) (b-2) = if ro then 2 else 0).
  { cbn. rewrite Z.eqb_refl. destruct ro; reflexivity. }
  constructor; cbn [r_end r_life live_bit negb].
  - rewrite get_set_reg_same by (cbn; lia). apply wrap_small. cbn. lia.
  - exact Range.
  - reflexivity.
  - cbn. repeat match goal with |- context [?x =? ?y] => destruct (Z.eqb_spec x y); [lia|] end. reflexivity.
  - reflexivity.
  - rewrite Byte. destruct ro; reflexivity.
  - rewrite Byte. destruct ro; reflexivity.
  - discriminate.
  - apply Zeven_bool_iff in Even. apply Zeven_ex in Even as [k ->]. now rewrite Z.mul_comm, Z.mod_mul.
  - reflexivity.
  - cbn. repeat match goal with |- context [?x =? ?y] => destruct (Z.eqb_spec x y); try lia end; destruct ro; reflexivity.
Qed.

Lemma unique_prefix {A} (f : A -> string) p xs : unique (map f xs) = true -> unique (map (fun r => (p ++ f r)%string) xs) = true.
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. cbn. rewrite !andb_true_iff, !negb_true_iff. intros [No Rest]. split; [|now apply IH].
  destruct (existsb _ (map (fun r => (p ++ f r)%string) xs)) eqn:E; [|reflexivity].
  apply existsb_exists in E as (s & Mem & Eq). apply in_map_iff in Mem as (y & <- & Y). apply String.eqb_eq in Eq.
  assert (f x = f y). { clear -Eq. induction p; cbn in Eq; [exact Eq|injection Eq; auto]. }
  rewrite <- No. symmetry. apply existsb_exists. exists (f y). split; [now apply in_map|now apply String.eqb_eq].
Qed.

Lemma routed T r : coherent T = true -> In r (inventory T) -> required r = true -> route T (getter r) = Some r.
Proof.
  intros Ok R Req. apply andb_true_iff in Ok as [U _]. unfold route.
  rewrite (single getter (shared T) r); [reflexivity| |apply filter_In; now split].
  exact (unique_prefix (fun r => name_text (key r)) "pizlonated_" _ U).
Qed.

Lemma based T r : coherent T = true -> In r (inventory T) -> let b := ptr_addr (pointer r) in
  16 <= b < 2^48 /\ Z.even b = true.
Proof.
  intros Ok R. apply andb_true_iff in Ok as [_ B]. apply andb_true_iff in B as [B _].
  rewrite forallb_forall in B. specialize (B r R).
  unfold valid_base in B. rewrite !andb_true_iff in B. destruct B as [[[Lo Hi] E] _]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi. auto.
Qed.

Lemma pair_regs b v : 0 <= b < 2^64 -> reg64_at (pair_result b v) RAX = b /\ reg64_at (pair_result b v) RDX = b.
Proof.
  intro R. unfold reg64_at,pair_result. rewrite get_set_reg_same by (cbn; lia).
  rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by (cbn; lia). split; apply wrap_small; cbn; lia.
Qed.

Lemma function_tag b v obj ro : 16 <= b < 2^48 -> word_at v (b-8) = b + 131 * 2^48 ->
  ~ header_at (set_reg S64 RCX b (pair_result b v)) b obj ro.
Proof.
  intros Range Word Header. pose proof (data_tag _ _ _ _ Header) as Tag.
  change (bytes (set_reg S64 RCX b (pair_result b v))) with (bytes v) in Tag. unfold word_at in Word.
  rewrite Word, Z.mul_comm, type_bits in Tag by lia. discriminate.
Qed.

Lemma graft_exists T H : coherent T = true -> library_getters T H -> getter_exists T (graft T H).
Proof.
  intros Ok Lib r i g ro R I V.
    assert (Req : required r = true) by (unfold required; rewrite V; destruct (readers r); [contradiction|reflexivity]).
    pose proof (routed T r Ok R Req) as Route. destruct (provider r) as [j|] eqn:P.
    + pose proof (based T r Ok R) as B. unfold pointer in B. rewrite V in B. cbn in B. destruct B as [Range Even].
      exists (witness (payload_base g) ro),(witness (payload_base g) ro),(mkRegion (global_id (payload_base g)) 0 GlobalData Live).
      split. { change (answer (graft T H) (getter r) (witness (payload_base g) ro) = Some (witness (payload_base g) ro)).
        unfold graft. cbn [answer]. rewrite Route,P. unfold fake. now rewrite V. }
      assert (Regs := pair_regs (payload_base g) (mkMachine (fun _ => 0) (fun _ => false)
        (fun x => if x =? payload_base g-2 then if ro then 2 else 0 else 0) (fun _ => true)) ltac:(lia)).
      split; [exact (proj1 Regs)|]. split; [exact (proj2 Regs)|].
      split; [now apply witness_header|easy].
    + destruct (Lib r i g ro R I P V) as (u & t & obj & Call & Rest). exists u,t,obj. split; [|exact Rest].
      change (answer (graft T H) (getter r) u = Some t). change (answer H (getter r) u = Some t) in Call.
      unfold graft. cbn [answer]. now rewrite Route,P.
Qed.

Lemma graft_sound T H : coherent T = true -> library_sound T H -> getter_sound T (graft T H).
Proof.
  intros Ok Sound r i b flag R I (u & t & obj & Call & AX & DX & Header & Kind & Life).
    assert (Req : required r = true) by (unfold required; destruct (value r); destruct (readers r); try reflexivity; contradiction).
    pose proof (routed T r Ok R Req) as Route. change (answer (graft T H) (getter r) u = Some t) in Call.
    unfold graft in Call. cbn [answer] in Call. rewrite Route in Call.
    destruct (provider r) as [j|] eqn:P.
    + clear DX. pose proof (based T r Ok R) as B. unfold pointer in B. unfold fake in Call. destruct (value r) as [g ro|lower] eqn:V; cbn in B.
      * injection Call as <-. destruct (pair_regs (payload_base g) (mkMachine (fun _ => 0) (fun _ => false)
          (fun x => if x =? payload_base g-2 then if ro then 2 else 0 else 0) (fun _ => true)) ltac:(lia)) as [A _].
        change (reg64_at (witness (payload_base g) ro) RAX = payload_base g) in A. unfold reg64_at in A. rewrite A in AX. subst b.
        split; [reflexivity|]. rewrite <- (readonly_flag _ _ _ _ Header). cbn. rewrite Z.eqb_refl. destruct ro; reflexivity.
      * destruct (_ =? _) eqn:Word in Call; [|discriminate]. injection Call as <-. apply Z.eqb_eq in Word.
        destruct (pair_regs lower u ltac:(lia)) as [A _]. unfold reg64_at in A. rewrite A in AX. subst b.
        exact (function_tag lower u obj flag (proj1 B) Word Header).
    + apply (Sound r i b flag R I P). exists u,t,obj. split; [exact Call|]. tauto.
Qed.

Theorem grafted : graft_claim.
Proof. intros T H Ok Lib Sound. split; [now apply graft_exists|now apply graft_sound]. Qed.

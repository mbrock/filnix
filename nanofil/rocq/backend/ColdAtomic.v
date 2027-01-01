(** An import can change the atomic map without changing a byte or a
    [[capability]]. We ask the runtime to preserve aligned entries in
    live globals when the call cannot obtain permission to write the
    owner. The caller need not know the name of the global. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Machine Validate
  Identity ExternalCalls ExternalMachine.
From Backend Require Import LocatedMemory OpenIR SelectLocalFrame ColdContents ColdPermission.
From Backend Require Marked ColdAddress.
Import ListNotations.
Local Open Scope Z_scope.

Definition frame extra ge xs m t := forall p,
  ~ supplied xs (extra ++ map snd (ge_globals ge)) m (Obj (global_id p)) ->
  forall x, cell m p x -> x mod 8 = 0 -> atomic_address t x = atomic_address m x.

(** The permission argument uses only the state before the call. It
    applies even if the external service has its own return contract. *)
Lemma hidden p extra ge c site xs : valid (ge_module ge) = Some true ->
  state p extra ge c -> open_site ge c site ->
  map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs ->
  ~ supplied xs (extra ++ map snd (ge_globals ge)) (c_mem c) (Obj (global_id p)).
Proof.
  intros V (_ & Form & [Safe _] & Roots) Site Args Offered.
  pose proof (Marked.site_sources _ _ _ _ _ _ V Form Safe Site Args) as Good.
  exact (denied _ _ _ _ (offered _ _ _ _ _ _ Good Roots Offered) eq_refl).
Qed.

(** The prefix condition covers every return that can connect these
    endpoints under [E_roots]. Framing one particular execution does
    not constrain other executions with the same endpoints. *)
Definition returns extra ge first last := forall c site xs o t e,
  open_reachable (E_roots extra) ge first c ->
  open_reachable (E_roots extra) ge (resume_external c site e t) last ->
  open_site ge c site -> map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs ->
  E_roots extra ge site xs (c_mem c) o t -> returned_env (site_result site) o (fr_env (c_frame c)) = Some e ->
  frame extra ge xs (c_mem c) t.

Theorem atomic p extra ge first last : exposed ge p -> valid (ge_module ge) = Some true ->
  ge_free ge = free_res -> canonical_environment ge -> state p extra ge first ->
  returns extra ge first last -> ColdPermission.atomic p extra ge first last.
Proof.
  intros E V Free Env Start R c site xs o t e Before After Site Args Effect Bind.
  apply (R _ _ _ _ _ _ Before After Site Args Effect Bind p).
  exact (hidden _ _ _ _ _ _ V (run _ _ _ _ _ E V Free Env Before Start) Site Args).
Qed.

(** Both calls below return without writing a single byte. The first
    changes the atomic entry at the start of the read-only global.
    The second changes the first aligned entry past its end. *)
Definition env := mkGenv [] [(TInt 1,mkPtr 4096 (Ro (global_id 4096)))] free_res.
Definition site := mkCallSite (TInt 2) CVoid (TInt 3) [] [] JRetVoid.
Definition changed a := mkMem (m_bytes ColdAddress.m) (m_regions ColdAddress.m)
  (m_aux ColdAddress.m) (fun x => if Z.eqb x a then Some 0 else None).

Lemma allowed a : E_safe env site [] ColdAddress.m RetVoid (changed a).
Proof.
  exists [],ColdAddress.m,[],[],[],[]. split; [constructor|]. split; [contradiction|].
  split; [contradiction|]. split; [exact (local_effect_refl [] [] [] [] ColdAddress.m)|].
  split; [intro x; cbn; lia|]. split; [reflexivity|constructor].
Qed.

Example independent : E_safe env site [] ColdAddress.m RetVoid (changed 4096) /\
  ~ frame [] env [] ColdAddress.m (changed 4096).
Proof.
  split; [apply allowed|]. intro F.
  assert (No : ~ supplied [] ([] ++ map snd (ge_globals env)) ColdAddress.m (Obj (global_id 4096))).
  { intro H. inversion H; simpl in *; try contradiction; try discriminate.
    destruct H1 as [<-|[]]. discriminate. }
  assert (C : cell ColdAddress.m 4096 4096).
  { pose (r := mkRegion (global_id 4096) 4112 GlobalData Live).
    split.
    - split.
      + exists (global_id 4096),r. split; [reflexivity|cbn; lia].
      + intros d u At _. cbn [ColdAddress.m m_regions object_region r_id] in At.
        destruct (oid_eqb (global_id 4096) d) eqn:B; [symmetry; now apply oid_eqb_eq|discriminate].
    - exists r. repeat split; try reflexivity; cbn; lia. }
  discriminate (F 4096 No 4096 C eq_refl).
Qed.

Example unrelated : E_safe env site [] ColdAddress.m RetVoid (changed 4112) /\
  atomic_address (changed 4112) 4112 <> atomic_address ColdAddress.m 4112 /\
  frame [] env [] ColdAddress.m (changed 4112).
Proof.
  split; [apply allowed|]. split; [discriminate|].
  intros p _ x [_ (r & [At _] & Range)] _.
  cbn [ColdAddress.m m_regions object_region r_id] in At.
  destruct (oid_eqb (global_id 4096) (global_id p)); [|discriminate].
  injection At as <-. cbn [r_end] in Range. cbn [changed atomic_address].
  destruct (x =? 4112) eqn:B; [apply Z.eqb_eq in B; lia|reflexivity].
Qed.

(** A private root with write permission removes the restriction on
    the same slot. The read-only global remains in the environment. *)
Example writable : frame [mkPtr 4096 (Obj (global_id 4096))] env [] ColdAddress.m (changed 4096).
Proof.
  intros p No x [_ (r & [At _] & _)] _.
  cbn [ColdAddress.m m_regions object_region r_id] in At.
  destruct (oid_eqb (global_id 4096) (global_id p)) eqn:B; [|discriminate].
  apply oid_eqb_eq in B. exfalso. apply No. rewrite <- B.
  apply (global_cap _ _ _ (mkPtr 4096 (Obj (global_id 4096)))). now left.
Qed.

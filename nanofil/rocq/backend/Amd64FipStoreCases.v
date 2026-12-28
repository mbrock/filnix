(** The compiled setter writes an immediate through its
    argument. We check the contract at the actual return
    rows. We also try other constants, another address
    and a different callee that reads the word. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Abi Layout Emit Regs IrText Checks Compile Amd64Compiled
  Amd64AuditInterface Amd64AuditOptimized Amd64FipCompiler Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditState Amd64AuditAccess Amd64AuditSafety
  Amd64FipStack Amd64FipCheck Amd64FipModel Amd64FipProfiles Amd64FipPairs Amd64FipPositions
  Amd64FipNested Amd64FipDirectory Amd64FipChecked Amd64FipEndpoint Amd64FipStoreExit
  Amd64FipStoreCall Amd64FipStoreRead Amd64FipStoreResult Amd64FipStoreTrace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition setter_name := "pizlonatedFIP1065_set_value".
Definition peek_name := "pizlonatedFIP1066_peek".

Definition setter_test text name offset value :=
  match compile_pair text with
  | Some (_,_,file) =>
      match select_profile file name with
      | Some p => Some (check_store_exit 4 file p offset value)
      | None => None
      end
  | None => None
  end.

Example setter_results :
  setter_test read_after_ir setter_name 0 1234 = Some true /\
  setter_test read_after_ir setter_name 0 1235 = Some false /\
  setter_test read_after_ir setter_name 1 1234 = Some false /\
  setter_test relay_ir peek_name 0 1234 = Some false.
Proof. vm_compute. repeat split. Qed.

(** ## The caller's paths

    The region excludes the exception handler between
    lines 184 and 191. The setter returns a clear status,
    so the caller takes no branch to that handler. The
    proof checks this claim against the whole control table. *)

Definition read_region pc := ((pc <? 184) || (191 <? pc))%nat.

Definition read_certificate text :=
  match compile_pair text with
  | Some (_,_,file) =>
      match select_profile file read_after_name, select_profile file setter_name with
      | Some p, Some callee =>
          Some (profile_bounds p,call_site (image file) 161,
            check_store_exit 4 file callee 0 1234,
            returns_word 4 file p read_region 161 13 6 0 R10)
      | _,_ => None
      end
  | None => None
  end.

Example checked_read_after :
  read_certificate read_after_ir = Some (CallBounds 72 [RCX],Some setter_name,true,true).
Proof. vm_compute. reflexivity. Qed.

Lemma pair_checked text md outputs file :
  compile_pair text = Some (md,outputs,file) ->
  checked_profiles 4 (stride pair_area) file = true.
Proof.
  unfold compile_pair. destruct (read_module _) as [source|]; [|discriminate].
  unfold rooted_compile.
  destruct (allocate_ir _ _ _) as [| |parts]; try discriminate.
  destruct (force_pieces parts) as [pieces|]; [|discriminate].
  destruct (final_ir _ _ _) as [final|]; [|discriminate].
  destruct (audit_profiles _ _ _ _) as [candidate|] eqn:Passed; [|discriminate].
  intro Success. injection Success as <- <- <-.
  exact (proj1 (proj2 (audited_profiles _ _ _ _ _ Passed))).
Qed.

(** ## Every caller

    The initial address and the contents of the object
    are arbitrary. A completed execution must return
    1234. In particular it cannot return normally if the
    argument lacked write permission for the entire word. *)

Definition exact_read_after md file :=
  exists f p callee,
    In (IFunc f) md /\ function_interface (module_symbols md) f = Some (inputs p) /\
    select_profile file read_after_name = Some p /\ profile_bounds p = CallBounds 72 [RCX] /\
    select_profile file setter_name = Some callee /\
    forall area n rt link w target t,
      stride area = 72 -> rooted_stack area (CallBounds 72 [RCX]) (S n) w ->
      stack_poll area w rt ->
      execution (image file) rt link (S n) read_after_name (initial w) target t ->
      get_reg S64 RDX t = 1234 /\
      access_res (objects w) (get_reg S64 RDX (initial w)) (authority w RCX) 8 Write 1 = Some ok /\
      paired_result (module_symbols md) f area file rt link n p w 161 13 callee 0 1234 R10 target t.

Lemma input_write sy f w :
  granted_by_argument sy f (CallBounds 72 [RCX]) w (setter_address (initial w) 0) 8 Write 1 ->
  access_res (objects w) (get_reg S64 RDX (initial w)) (authority w RCX) 8 Write 1 = Some ok.
Proof.
  intros (root & obj & _ & [<-|[]] & _ & _ & _ & Grant).
  unfold setter_address, word_of in Grant.
  now rewrite Z.add_0_r, wrap_small in Grant by apply get_reg_range.
Qed.

Lemma read_certificate_sound text md outputs file :
  compile_pair text = Some (md,outputs,file) ->
  read_certificate text = Some (CallBounds 72 [RCX],Some setter_name,true,true) ->
  exact_read_after md file.
Proof.
  intros Build. unfold read_certificate. rewrite Build.
  destruct (select_profile file read_after_name) as [p|] eqn:Selected; [|discriminate].
  destruct (select_profile file setter_name) as [callee|] eqn:Choice; [|discriminate].
  intro Test. injection Test as Bounds Called Setter Reader.
  pose proof (compile_pair_sound _ _ _ _ Build) as Program.
  destruct (profile_callee _ _ _ _ Program _ _ Selected) as (f & Here & Spec & _ & _ & Name).
  exists f,p,callee. split; [exact Here|]. split; [exact Spec|]. split; [exact Selected|].
  split; [exact Bounds|]. split; [exact Choice|].
  intros area n rt link w target t Limit Layout Poll Done.
  assert (Active : activation 4 area n file rt p w).
  { constructor.
    - rewrite Limit. exact (pair_checked _ _ _ _ Build).
    - exact (proj1 (profile_found _ _ _ Selected)).
    - now rewrite Bounds.
    - exact Poll. }
  assert (Call : calls_setter 4 file 161 callee 0 1234).
  { unfold calls_setter. rewrite <- (proj2 (profile_found _ _ _ Choice)).
    exact (conj Called (conj Choice Setter)). }
  rewrite <- Name in Done, Selected.
  pose proof (paired_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Spec Active Selected Call Reader Done) as Actual.
  split; [exact (proj1 (proj2 Actual))|]. split; [|exact Actual].
  destruct Actual as (_ & _ & WriteOk & _). rewrite Bounds in WriteOk.
  exact (input_write _ _ _ WriteOk).
Qed.

Theorem compiled_read_after :
  exists md outputs file, compile_pair read_after_ir = Some (md,outputs,file) /\
    exact_read_after md file.
Proof.
  destruct four_pairs_return as (_ & _ & (md & outputs & file & p & t & Build & _) & _).
  exists md,outputs,file. split; [exact Build|].
  exact (read_certificate_sound _ _ _ _ Build checked_read_after).
Qed.

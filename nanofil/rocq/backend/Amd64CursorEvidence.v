(** We inspect the evidence that the cursor checker found
    for a particular scalar access. The caller identifies
    an instruction by its block and position in the final
    IR. The checker supplies the input parameter, the
    displacement and the position in the machine code. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine Amd64LoopOperand
  Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReusePolicy Amd64NativeTransfer
  Amd64AuditState Amd64AuditClaims Amd64Location Amd64LocationChoice
  Amd64CursorPermission Amd64CursorLocation Amd64CursorRules Amd64CursorSuggest
  Amd64ReusePosition Amd64StaticUsesMap Amd64ScalarMove.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.

(** ## The name and the check

    We recover the pointer name from two independent
    computations. The validator finds it by looking up
    the earlier proof. The machine analysis uses it to
    look up the assigned register and spill locations. *)

Lemma proposed_rule_name f pl k r h :
  propose_hint f pl k r = Some h -> hint_name h = rule_name r.
Proof.
  unfold propose_hint. destruct (location_numbers f) as [[[tm cm] ns] count].
  cbv zeta.
  destruct (nm_find _ _); [|discriminate].
  destruct (address_origin_at _ _) as [[src delta]|]; [|discriminate].
  destruct (known_slot _ _) as [[root lower]|]; [|discriminate].
  destruct (parameter_at _ _) as [[p i]|]; [|discriminate].
  intro Found. injection Found as <-. reflexivity.
Qed.

Lemma checked_rule_name f pl rc k r h :
  test_rule f pl rc k r = Some h -> hint_name h = rule_name r.
Proof.
  unfold test_rule. destruct (propose_hint _ _ _ _) as [c|] eqn:Hint; [|discriminate].
  destruct (rule_test _ _ _ _ _ _); [|discriminate].
  intro Checked. injection Checked as <-. exact (proposed_rule_name _ _ _ _ _ Hint).
Qed.

Lemma rule_origin sy md f pl rc ordinal b k r :
  from_cursor sy md f pl rc ordinal b k = Some r ->
  cursor_witness md f b k = Some (rule_fact r,rule_extra r) /\
  f_p (rule_fact r) = Tmp (rule_name r) /\
  option_map fst (located_lines sy f pl ordinal k) = Some (rule_pc r).
Proof.
  unfold from_cursor.
  destruct (skipn _ _) as [|raw tail]; [discriminate|].
  destruct (Validate.raw_access raw) as [[[[q x] off] need]|]; [|discriminate].
  destruct (cursor_witness _ _ _ _) as [[fa extra]|]; [|discriminate].
  destruct (f_p fa) as [d| |] eqn:Pointer; try discriminate.
  cbv zeta.
  destruct (key_pm_loc _ _) as [home|]; [|discriminate].
  destruct (slot _ _) as [lower|]; [|discriminate].
  destruct (located_lines _ _ _ _ _) as [[pc lines]|]; [|discriminate].
  destruct (access_size_align x) as [width al].
  intro Built. injection Built as <-. exact (conj eq_refl (conj Pointer eq_refl)).
Qed.

(** ## The scalar operand

    The address setup can take more than one instruction,
    for example when it reloads a spilled pointer. We
    use the selected form of the access to compute the
    position of the payload instruction itself. *)

Record cursor_evidence := CursorEvidence {
  evidence_pc : nat;
  evidence_hint : location_hint;
  evidence_register : gpr;
  evidence_type : access_type;
  evidence_offset : Z;
  evidence_need : rights;
  evidence_size : size
}.

Definition scalar_evidence first rc raw h :=
  match Validate.raw_access raw with
  | Some (q,x,off,need) =>
      let ptr := Tmp (hint_name h) in
      match Fuse.proven_access Fuse.Heap raw q (AtValue ptr) with
      | Some ac =>
          let pc := (first + reuse_offset (ReuseAllocated rc) ptr ac)%nat in
          option_map (CursorEvidence pc h (payload_register ac) x off need) (scalar_payload ac)
      | None => None
      end
  | None => None
  end.

Definition resolve_cursor sy md f pl rc table ordinal k :=
  match nth_error (fn_blocks f) ordinal with
  | Some b =>
      match skipn k (b_insts b),pending_check (b_insts b) k, from_cursor sy md f pl rc ordinal b k with
      | raw :: _,None,Some r =>
          match nth_error table (rule_pc r) with
          | Some (Some row) =>
              match test_rule f pl rc row r with
              | Some h => scalar_evidence (rule_pc r) rc raw h
              | None => None
              end
          | _ => None
          end
      | _,_,_ => None
      end
  | None => None
  end.

Lemma scalar_evidence_ok first rc raw h e :
  scalar_evidence first rc raw h = Some e ->
  exists q x off need ac z,
    Validate.raw_access raw = Some (q,x,off,need) /\
    Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp (hint_name h))) = Some ac /\
    scalar_payload ac = Some z /\
    e = CursorEvidence (first + reuse_offset (ReuseAllocated rc) (Tmp (hint_name h)) ac)
      h (payload_register ac) x off need z.
Proof.
  unfold scalar_evidence.
  destruct (Validate.raw_access raw) as [[[[q x] off] need]|]; [|discriminate].
  cbv zeta.
  destruct (Fuse.proven_access _ _ _ _) as [ac|] eqn:Fuse; [|discriminate].
  destruct (scalar_payload ac) as [z|] eqn:Scalar; [|discriminate].
  intro Found. injection Found as <-. exists q,x,off,need,ac,z. auto.
Qed.

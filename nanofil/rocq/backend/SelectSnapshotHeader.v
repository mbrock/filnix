(** The promotion helper returns the same address in both halves of
    the pointer. The adapter saves that address in R12. It reads the
    [[aux]] array address from the header only for a nonempty packet. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import SelectRouting Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64File Amd64Labels Amd64Checks
  Amd64NativeHeap Amd64Aux Amd64ShadowRead Located Gimso SelectTerms SelectRep SelectFile
  SelectMoves SelectRoutes SelectShadowBranch SelectFootprint SelectRetained SelectScalar SelectVariadicStep
  SelectSnapshotWords SelectSnapshotKeep SelectSnapshotLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition header g := [ins "mov" "q" [reg "rax";reg "r12"];
  ins "xor" "l" [reg "r13d";reg "r13d"]; ins "test" "q" [reg "rdx";reg "rdx"];
  ins0 "jz" [sym g]; ins "mov" "q" [mem (-8) "rdx";reg "r13"];
  ins "movabs" "q" [imm aux_pointer_mask;reg "rax"]; ins "and" "q" [reg "rax";reg "r13"]; label g].

Definition saved v b := set_reg S32 R13 0 (set_reg S64 R12 b (bare v)).
Definition opened v b := let s := saved v b in if b =? 0 then s else
  set_reg S64 R13 (Amd64Aux.aux_address (Amd64Machine.bytes v) b) (set_reg S64 RAX aux_pointer_mask
    (set_reg S64 R13 (read_at S64 (bytes v) (b-8)) s)).

Lemma fields v b : get_reg S64 RAX v = b ->
  bytes (opened v b) = bytes v /\ mapped (opened v b) = mapped v /\
  get_reg S64 R12 (opened v b) = b /\ (b <> 0 -> get_reg S64 R13 (opened v b) = Amd64Aux.aux_address (Amd64Machine.bytes v) b) /\
  forall r, r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r (opened v b) = get_reg S64 r v.
Proof.
  intros A. assert (Small : wrap S64 b = b) by (rewrite <- A; apply wrap_small; apply get_reg_range).
  unfold opened,saved. destruct (Z.eqb_spec b 0); split; [reflexivity| |reflexivity|].
  all: split; [reflexivity|]. all: split; [rewrite !get_set_reg_other,get_set_reg_same by discriminate || reflexivity; exact Small|].
  all: split; [intro NZ; try contradiction|intros r X Y Z; now rewrite !get_set_reg_other by assumption].
  rewrite get_set_reg_same by reflexivity. apply wrap_small. unfold aux_address.
  change (0 <= read_at S64 (bytes v) (b-8) mod 2^48 < 2^64).
  pose proof (Z.mod_pos_bound (read_at S64 (bytes v) (b-8)) (2^48) ltac:(lia)). lia.
Qed.

Theorem read_header {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) (mode : routing a) ge lo cut rep c l pc v K ro arrays m xs b g :
  let run := run_by mode FileCall.owned result ge lo cut rep c in
  retained_on w md c l v K ro arrays -> lc_mem l = promoted m xs b ->
  (xs <> [] -> fresh m (packet_request xs) b) -> (xs = [] -> b = 0) ->
  (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) -> get_reg S64 RAX v = b -> get_reg S64 RDX v = b ->
  unique_labels code = true -> placed_at code pc (header g) ->
  (forall j, (pc < j < pc+8)%nat -> cut j = false) ->
  (forall t, bare t = opened v b -> run (cut (pc+8)%nat) l (pc+8)%nat t) -> run false l pc v.
Proof.
  intros run Held Mem Fresh Empty Root A D Unique Here Open Done.
  unfold header in Here. repeat match goal with H : placed_at _ _ (_::_) |- _ => apply placed_cons in H as [? H] end.
  replace (pc+8)%nat with (S (S (S (S (S (S (S (S pc)))))))) in Done by lia.
  eapply routed_line; [eassumption|apply ordinary_here; discriminate|eexists; split; [reflexivity|intros; discriminate]|].
  intro h. exists l. split; [apply rt_refl|]. set (s := set_reg S64 R12 (get_reg S64 RAX v) v).
  change (run (cut (S pc)) l (S pc) s). rewrite Open by lia.
  eapply routed_line; [eassumption|apply ordinary_here; discriminate|eexists; split; [reflexivity|intros; discriminate]|].
  intro h1. exists l. split; [apply rt_refl|]. set (y := get_reg S32 R13 s).
  set (u := set_flags h1 (binary_flags BXor S32 y y) (set_reg S32 R13 (Z.lxor y y) s)).
  change (run (cut (S (S pc))) l (S (S pc)) u). rewrite Open by lia.
  eapply routed_line; [eassumption|apply ordinary_here; discriminate|eexists; split; [reflexivity|intros; discriminate]|].
  intro h2. exists l. split; [apply rt_refl|]. set (x := get_reg S64 RDX v).
  set (t := set_flags h2 (binary_flags BTest S64 x x) u).
  change (run (cut (S (S (S pc)))) l (S (S (S pc))) t). rewrite Open by lia.
  eapply zero_branch_by; [eassumption|eapply local_target; [exact Unique|eassumption]|].
  assert (ZF0 : flags t ZF = (b =? 0)) by (change ((Z.land x x =? 0) = (b =? 0)); now rewrite Z.land_diag,<- D).
  assert (Image : bare t = saved v b) by (unfold t,u,s; rewrite Z.lxor_nilpotent,A; reflexivity).
  cbn zeta. rewrite ZF0. unfold opened in Done. destruct (Z.eqb_spec b 0) as [Null|NZ]; [now apply Done|].
  assert (Ne : xs <> []) by auto. destruct (Root Ne) as [Member Flag].
  pose proof (packet_root l v ro m xs b Mem Fresh K Member Flag Ne) as Authority.
  pose proof (found m xs b (Fresh Ne) Ne) as Region. rewrite <- Mem in Region.
  pose proof (headers_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Held) _ _ Member Region) as Header.
  pose proof (lower_range _ _ _ _ Header) as Range. cbv [Values.addr Memory.new_id] in Range.
  assert (Addr : effective_address (mkAddress RDX (-8)) t = b-8).
  { change (wrap S64 (get_reg S64 RDX v + -8) = b-8). rewrite D,wrap_small; [ring|change (0 <= b + -8 < 2^64); lia]. }
  assert (Load : moves a c lo l t [ins "mov" "q" [mem (-8) "rdx";reg "r13"]]
    (set_reg S64 R13 (read_at S64 (bytes v) (b-8)) t)).
  { eapply decoded_move with (i:=ILoad S64 (mkAddress RDX (-8)) R13); [auto|reflexivity| |].
    - intros p n r Touch. injection Touch as <- <- <-. rewrite Addr.
      eapply (original_header _ _ _ _ _ _ _ _ (Memory.new_id m b) (Ro (Memory.new_id m b)) t (b-8) 8 _ Held Authority Region);
        [now rewrite Flag|reflexivity|reflexivity|cbv [Values.addr Memory.new_id]; lia|cbv [Values.addr Memory.new_id]; lia].
    - intro h3. cbn [step]. rewrite Addr. change (accessible S64 (b-8) t) with (accessible S64 (b-8) v).
      assert (Map : accessible S64 (b-8) v = true) by exact (aux_mapped _ _ _ _ Header). now rewrite Map. }
  destruct Load as (op & suf & args & Eq & Permit & Step). injection Eq as <- <- <-.
  rewrite Open by lia. eapply routed_line; [eassumption|apply ordinary_here; discriminate|exact Permit|]. intro h3. rewrite Step. exists l. split; [apply rt_refl|].
  rewrite Open by lia. eapply routed_line; [eassumption|apply ordinary_here; discriminate|eexists; split; [reflexivity|intros; discriminate]|].
  intro h4. exists l. split; [apply rt_refl|]. set (word := read_at S64 (bytes v) (b-8)).
  set (z := set_reg S64 RAX aux_pointer_mask (set_reg S64 R13 word t)).
  change (run (cut (S (S (S (S (S (S pc))))))) l (S (S (S (S (S (S pc)))))) z). rewrite Open by lia.
  eapply routed_line; [eassumption|apply ordinary_here; discriminate|eexists; split; [reflexivity|intros; discriminate]|].
  intro h5. exists l. split; [apply rt_refl|]. set (r := get_reg S64 R13 z). set (q := get_reg S64 RAX z).
  set (out := set_flags h5 (binary_flags BAnd S64 r q) (set_reg S64 R13 (Z.land r q) z)).
  change (run (cut (S (S (S (S (S (S (S pc)))))))) l (S (S (S (S (S (S (S pc))))))) out).
  rewrite Open by lia. eapply routed_skip; [eassumption|]. apply Done.
  assert (Mask : Z.land r q = Amd64Aux.aux_address (Amd64Machine.bytes v) b).
  { unfold r,q,z. rewrite get_set_reg_other by discriminate. rewrite !get_set_reg_same by reflexivity.
    rewrite (wrap_small S64 word) by apply read_at_range. change (Z.land word aux_pointer_mask = word mod 2^48). apply aux_mask. }
  unfold out,z. rewrite Mask,<- Image. reflexivity.
Qed.

(** The compiler knows the offset and the extent of a named local.
    For an access that fits, the processor still tests the sign of
    the limit, the unsigned offset and the alignment before it can
    form an address in the [[frame]]. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64File Amd64Labels Amd64Checks Amd64LocalAccess
  Amd64ByteFamily Amd64AllocatedHome Located Gimso SelectRep SelectFile SelectFragment
  SelectMoves SelectSpill SelectRoutes SelectALU SelectPair.
From Backend Require Amd64ReadbackByte.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Check.
Context {OutsideStep : OpenIR.effect}.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma literal cx u n short r : register (reg64 short) = Some (S64,r) ->
  moves a c lo l u (load cx (Const n) L short) (set_reg S64 r (wrap S64 n) u).
Proof.
  intro R. rewrite <- Amd64ReadbackByte.signed_word.
  change (moves a c lo l u [ins "movabs" "q" [imm (signed_literal n); reg (reg64 short)]]
    (set_reg S64 r (wrap S64 (signed_literal n)) u)).
  apply (immediate a c lo l _ _ _ _ false); [auto|].
  assert (Fits : wide_immediate_fits (signed_literal n) = true).
  { pose proof (signed_literal_range n). unfold wide_immediate_fits.
    rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. change (-two63 <= signed_literal n < two64).
    unfold two63,two64 in *. lia. }
  lazy -[register wide_immediate_fits signed_literal reg64]. now rewrite R,Fits.
Qed.

Definition loaded_limits u off size n :=
  set_reg S64 RDX (wrap S64 (size-n)) (set_reg S64 RCX (wrap S64 size)
    (set_reg S64 RAX (wrap S64 off) u)).

Lemma tests u fail al off limit (post : machine -> Prop) : 0 <= off <= limit -> limit < 2^63 ->
  Z.land off (al-1) = 0 -> 1 <= al <= 16 ->
  get_reg S64 RAX u = off -> get_reg S64 RDX u = limit ->
  (forall h g k, post (set_flags h (binary_flags BTest S64 off (al-1))
    (set_flags g (binary_flags BCmp S64 off limit) (set_flags k (binary_flags BTest S64 limit limit) u)))) ->
  trace a c lo l (local_tests fail al) u post.
Proof.
  intros Range Bound Mask Align A D Done.
  assert (Fits : immediate_fits S64 (al-1) = true) by
    (apply fits_signed_iff; change (-2147483648 <= al-1 < 2147483648); lia).
  split.
  - exists (Basic (Ordinary (IBinary BTest S64 (SReg RDX) RDX))). split; [reflexivity|].
    intros p n r T. rewrite file_attempted_basic in T. discriminate.
  - intros h pc. set (t := set_flags h (binary_flags BTest S64 limit limit) u).
    exists t. split; [unfold t; rewrite <- D; reflexivity|]. split.
    + exists (Basic (Jump (Some CondS) fail)). split; [reflexivity|].
      intros p n r T. rewrite file_attempted_basic in T. discriminate.
    + intros h1 pc1. exists t. split.
      { assert (No : condition_holds CondS (flags t) = false).
        { change (sign_bit S64 (Z.land limit limit) = false). rewrite Z.land_diag.
          unfold sign_bit. rewrite wrap_small by (change (0 <= limit < 2^64); lia).
          apply Z.leb_gt. exact Bound. }
        change (option_map (fun j => (Go j,t)) (resume_pc code (S pc1)
          (if condition_holds CondS (flags t) then Some fail else None)) = Some (Go (S pc1),t)). now rewrite No. }
      split.
      * exists (Basic (Ordinary (IBinary BCmp S64 (SReg RDX) RAX))). split; [reflexivity|].
        intros p n r T. rewrite file_attempted_basic in T. discriminate.
      * intros h2 pc2. set (v := set_flags h2 (binary_flags BCmp S64 off limit) t).
        exists v. split; [unfold v; rewrite <- A,<- D; reflexivity|]. split.
        { exists (Basic (Jump (Some CondA) fail)). split; [reflexivity|].
          intros p n r T. rewrite file_attempted_basic in T. discriminate. }
        intros h3 pc3. exists v. split.
        { assert (No : condition_holds CondA (flags v) = false).
          { change (negb ((off <? limit) || (wrap S64 (off-limit) =? 0)) = false).
            rewrite unsigned_above by (change (size_modulus S64) with (2^64); lia).
            now apply negb_false_iff,Z.leb_le. }
          change (option_map (fun j => (Go j,v)) (resume_pc code (S pc3)
            (if condition_holds CondA (flags v) then Some fail else None)) = Some (Go (S pc3),v)). now rewrite No. }
        assert (Decode : audit_decode (ins "test" "q" [imm (al-1);reg "rax"]) =
          Some (Ordinary (IBinary BTest S64 (SImm (al-1)) RAX))).
        { lazy -[immediate_fits Z.sub]. now rewrite Fits. }
        split.
        { exists (Basic (Ordinary (IBinary BTest S64 (SImm (al-1)) RAX))). split; [exact (f_equal (option_map Basic) Decode)|].
          intros p n r T. rewrite file_attempted_basic in T. discriminate. }
        intros h4 pc4. set (z := set_flags h4 (binary_flags BTest S64 off (al-1)) v).
        exists z. split.
        { cbn [file_step ins local_call extra_decode helper_form is_ret].
          rewrite (audit_decode_sound rt h4 _ _ v Decode). cbn [audit_step Amd64Step.step source_value].
          rewrite (wrap_small S64 (al-1)) by (change (0 <= al-1 < 2^64); lia).
          unfold z. rewrite <- A. reflexivity. }
        split.
        { exists (Basic (Jump (Some CondNE) fail)). split; [reflexivity|].
          intros p n r T. rewrite file_attempted_basic in T. discriminate. }
        intros h5 pc5. exists z. split.
        { assert (No : condition_holds CondNE (flags z) = false).
          { change (negb (Z.land off (al-1) =? 0) = false). now rewrite Mask. }
          change (option_map (fun j => (Go j,z)) (resume_pc code (S pc5)
            (if condition_holds CondNE (flags z) then Some fail else None)) = Some (Go (S pc5),z)). now rewrite No. }
        apply Done.
Qed.

Lemma prefix cx off size n al fail u : local_pass off size n al = true ->
  size-n < 2^63 -> 1 <= al <= 16 ->
  trace a c lo l (Amd64LocalAccess.local_prefix cx off size n al fail) u (fun v => unchanged u v RAX).
Proof.
  unfold local_pass. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq.
  intros [[Low High] Mask] Bound Align. unfold Amd64LocalAccess.local_prefix.
  destruct (literal cx u off "a" RAX eq_refl) as (op & suf & args & E & Permit & Run).
  rewrite E. split; [exact Permit|]. intros h pc. eexists. split; [apply Run|].
  destruct (literal cx (set_reg S64 RAX (wrap S64 off) u) size "c" RCX eq_refl)
    as (op' & suf' & args' & E' & Permit' & Run').
  rewrite E'. split; [exact Permit'|]. intros h' pc'. eexists. split; [apply Run'|].
  destruct (literal cx (set_reg S64 RCX (wrap S64 size) (set_reg S64 RAX (wrap S64 off) u))
    (size-n) "d" RDX eq_refl) as (op'' & suf'' & args'' & E'' & Permit'' & Run'').
  rewrite E''. split; [exact Permit''|]. intros h'' pc''. exists (loaded_limits u off size n). split; [apply Run''|].
  apply (tests _ _ _ off (size-n)); [lia|exact Bound|exact Mask|exact Align| | |].
  - unfold loaded_limits. rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    rewrite wrap_wrap. apply wrap_small. change (0 <= off < 2^64). lia.
  - unfold loaded_limits. rewrite get_set_reg_same by reflexivity. rewrite wrap_wrap. apply wrap_small.
    change (0 <= size-n < 2^64). lia.
  - intros. split; [reflexivity|]. split; [reflexivity|]. intros r [->|[->|[[] ->]]] _; reflexivity.
Qed.

Lemma addresses_trace obj off n al u : local_pass off (ls_size obj) n al = true ->
  local_encodable obj off = true ->
  trace a c lo l (local_addresses obj off n al) u (eq (set_local_addresses obj off u)).
Proof.
  intros Pass Fits. apply andb_true_iff in Fits as [D A].
  unfold local_addresses,local_address. unfold local_pass in Pass. rewrite Pass.
  set (aux := mkAddress RBP (eight-ls_aux obj+off)). set (data := mkAddress RBP (-ls_payload obj+off)).
  assert (First : audit_decode (ins "lea" "q" [Layout.mem (eight-ls_aux obj+off) "rbp";reg "rdx"]) = Some (Lea aux RDX)).
  { unfold aux. generalize D. generalize (eight-ls_aux obj+off). intros d Fit. lazy -[fits_signed]. now rewrite Fit. }
  assert (Second : audit_decode (ins "lea" "q" [Layout.mem (-ls_payload obj+off) "rbp";reg "rax"]) = Some (Lea data RAX)).
  { unfold data. generalize A. generalize (-ls_payload obj+off). intros d Fit. lazy -[fits_signed]. now rewrite Fit. }
  split.
  - exists (Basic (Lea aux RDX)). split; [exact (f_equal (option_map Basic) First)|].
    intros p m r T. rewrite file_attempted_basic in T. discriminate.
  - intros h pc. set (t := set_reg S64 RDX (effective_address aux u) u). exists t. split.
    { cbn [file_step ins local_call extra_decode helper_form is_ret]. rewrite (audit_decode_sound rt h _ _ u First). reflexivity. }
    split.
    + exists (Basic (Lea data RAX)). split; [exact (f_equal (option_map Basic) Second)|].
      intros p m r T. rewrite file_attempted_basic in T. discriminate.
    + intros g j. exists (set_reg S64 RAX (effective_address data t) t). split.
      * cbn [file_step ins local_call extra_decode helper_form is_ret]. rewrite (audit_decode_sound rt g _ _ t Second). reflexivity.
      * change (set_local_addresses obj off u = set_reg S64 RAX (effective_address data u) t).
        unfold t,set_local_addresses,Amd64LocalAccess.local_target,effective_address,aux,data.
        cbn [address_base address_displacement local_depth].
        replace (get_reg S64 RBP u + (eight-ls_aux obj+off)) with (get_reg S64 RBP u-(ls_aux obj-eight)+off) by lia.
        replace (get_reg S64 RBP u + (-ls_payload obj+off)) with (get_reg S64 RBP u-ls_payload obj+off) by lia. reflexivity.
Qed.

(** The successful branch skips the entire reporter. The raw access
    starts with the payload address in RAX and the address of the
    corresponding [[shadow]] word in RDX. *)
Lemma check_segment_by {result : FileCall.exit_contract} (mode : routing a) ge cut rep pc u cx b i x obj off n r al tail :
  let lines := local_check cx b i x off (mkKind n (rights_write r) al) in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  nm_find x (cx_locals cx) = Some obj -> local_pass off (ls_size obj) n al = true ->
  ls_size obj-n < 2^63 -> 1 <= al <= 16 -> local_encodable obj off = true ->
  unique_labels code = true -> placed_at code pc (lines ++ tail) ->
  (forall j, (pc < j <= pc + List.length lines)%nat -> cut j = false) ->
  (forall v, unchanged u v RAX -> get_reg S64 RAX v = Amd64LocalAccess.local_target obj LocalPayload off u ->
    get_reg S64 RDX v = Amd64LocalAccess.local_target obj LocalShadow off u ->
    placed_at code (pc + List.length lines)%nat tail -> run false l (pc + List.length lines)%nat v) ->
  run false l pc u.
Proof.
  intros lines run Found Pass Bound Align Fits Unique Here Open End.
  destruct (placed_split _ _ _ _ Here) as [Whole Tail]. pose proof (fun v Same Addr Aux => End v Same Addr Aux Tail) as Next.
  unfold lines in Whole,Open,Next. rewrite (local_check_parts _ _ _ _ _ _ _ _ _ Found) in Whole,Open,Next.
  destruct (placed_split _ _ _ _ Whole) as [Tests Rest]. destruct (placed_split _ _ _ _ Rest) as [Branch Addr].
  set (fail := local_label cx b i "localfail") in *. set (good := local_label cx b i "localok") in *.
  set (mid := (pc + List.length (Amd64LocalAccess.local_prefix cx off (ls_size obj) n al fail))%nat) in *.
  assert (Mid : (pc < mid)%nat) by (unfold mid; change (pc < pc + 9)%nat; lia).
  rewrite !length_app,!Nat.add_assoc in Open,Next. fold mid in Open,Next.
  cbn [local_exits List.length] in Open,Next,Addr.
  assert (At : nth_error code (mid+7)%nat = Some (label good)) by (apply Branch; reflexivity).
  pose proof (SelectRoutes.local_target _ _ _ Unique At) as Target. rewrite <- Nat.add_succ_r in Target.
  pose proof (proj1 (placed_cons _ _ _ _ Branch)) as Jump.
  eapply run_trace_by; [|exact (prefix cx off _ n _ fail u Pass Bound Align)|exact Tests| |].
  - intros op Member t. destruct Member as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]; apply ordinary_here; discriminate.
  - intros j Range. apply Open. fold mid in Range. lia.
  - intros v Same. eapply routed_line; [exact Jump|apply ordinary_here; discriminate| |].
    + exists (Basic (Amd64AuditDecode.Jump None good)). split; [reflexivity|]. intros p z need T. rewrite file_attempted_basic in T. discriminate.
    + intro h. assert (GoTo : file_step a h mid (ins0 "jmp" [sym good]) v = Some (Go (mid+8)%nat,v)).
      { change (option_map (fun j => (Go j,v)) (label_pc code good) = Some (Go (mid+8)%nat,v)). now rewrite Target. }
      unfold ins0 in GoTo. fold mid. rewrite GoTo. exists l. split; [apply rt_refl|]. rewrite Open by lia.
      eapply run_trace_by; [|exact (addresses_trace _ _ _ _ v Pass Fits)|exact Addr|intros; apply Open; lia|].
      { intros op Member w. unfold local_addresses,local_address in Member. destruct (_ && _)%bool; destruct Member as [<-|[<-|[]]]; apply ordinary_here; discriminate. }
      intros t <-. apply Next.
      * destruct Same as (B & M & R). split; [exact B|]. split; [exact M|].
        intros reg Obs Ne. rewrite <- (R _ Obs Ne). destruct Obs as [->|[->|[[] ->]]]; reflexivity.
      * unfold set_local_addresses,Amd64LocalAccess.local_target. rewrite get_set_reg_same by reflexivity.
        rewrite wrap_wrap. now rewrite (proj2 (proj2 Same) RBP (or_introl eq_refl) ltac:(discriminate)).
      * unfold set_local_addresses,Amd64LocalAccess.local_target. rewrite get_set_reg_other by discriminate.
        rewrite get_set_reg_same by reflexivity. rewrite wrap_wrap.
        now rewrite (proj2 (proj2 Same) RBP (or_introl eq_refl) ltac:(discriminate)).
Qed.
End Check.

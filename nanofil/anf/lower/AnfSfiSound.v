(** Once a native SFI module passes [AnfSfiValid.sfi_valid], the host
    runtime needs a machine-checked guarantee that executing the module
    cannot escape its arena, shadow-root slice, or stack frame. This module
    proves the master [[soundness]] theorem [anf_sfi_sound] over the
    control-flow x86-64 semantics of [AnfSfi.v] and the byte memory of
    [Backend.Amd64Memory].

    For any module accepted by [sfi_valid] and any multi-step execution
    from a valid sandbox entry state, including arbitrary calls into
    allowlisted arena runtime helpers, execution never reaches [StepFault],
    every byte of memory outside `arena ∪ roots ∪ stack` stays bit-for-bit
    unchanged, and the host's saved return address on the call stack is
    never overwritten. The theorem is proved once for all programs with no
    extra axioms; [SfiEmit.v], [AnfNative.v], [AnfLower.v], and CertiRocq
    never enter the proof. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Maps.
From Backend Require Import Amd64Word Amd64Memory.
From Anf Require Import AnfSfi AnfSfiValid.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Basic Arithmetic and Memory Lemmas *)

Ltac zlia :=
  unfold arena_bytes, max_frame_bytes, max_root_bytes, incoming_stack_bytes in *;
  lia.

Ltac destruct_sat H :=
  destruct H as [sat_regs640 sat_r140 sat_rsp0 sat_rsp_chk0 sat_r150 sat_roots_chk0
                 sat_z320 sat_flag0 sat_rax_roots0 sat_eax_even0 sat_eax_bound0
                 sat_rbp0 sat_rt_rdi0 sat_rt_rsi0].

Ltac destruct_mwf H :=
  destruct H as [mwf_arena_mapped0 mwf_roots_mapped0 mwf_stack_mapped0 mwf_tables0].

Ltac destruct_rt H :=
  destruct H as [rt_next_fn0 rt_next_pc0 rt_mapped_eq0 rt_r140 rt_r150 rt_rsp0
                 rt_r130 rt_rax320 rt_r12_320 rt_regs640 rt_mem_isolated0].

Ltac cbn_abs :=
  cbn [entry_abs abs_after_call
       as_z32 as_rsp_active as_rsp_checked as_roots_checked as_rp_adj as_flag
       as_rax_roots as_eax_even as_eax_bound as_rbp as_rt_rdi as_rt_rsi
       st_regs st_flags st_mem st_mapped].

Ltac unfold_clobber H :=
  destruct H as [Hc1 Hc2 Hc3 Hc4 Hc5 Hc6 Hc7 Hc8 Hc9 Hc10 Hc11 Hc12 Hc13 Hc14];
  cbn [abs_clobber64 as_z32 as_rsp_active as_rsp_checked as_roots_checked as_rp_adj as_flag
       as_rax_roots as_eax_even as_eax_bound as_rbp as_rt_rdi as_rt_rsi
       st_regs st_flags st_mem st_mapped] in
       Hc1, Hc2, Hc3, Hc4, Hc5, Hc6, Hc7, Hc8, Hc9, Hc10, Hc11, Hc12, Hc13, Hc14.

Lemma size_mod_32 : size_modulus S32 = 2 ^ 32.
Proof. reflexivity. Qed.

Lemma size_mod_64 : size_modulus S64 = 2 ^ 64.
Proof. reflexivity. Qed.

Lemma wrap32_bounds : forall x, 0 <= wrap S32 x < 2 ^ 32.
Proof. intro x. pose proof (wrap_range S32 x). rewrite size_mod_32 in H. exact H. Qed.

Lemma wrap64_bounds : forall x, 0 <= wrap S64 x < 2 ^ 64.
Proof. intro x. pose proof (wrap_range S64 x). rewrite size_mod_64 in H. exact H. Qed.

Lemma wrap32_small : forall x, 0 <= x < 2 ^ 32 -> wrap S32 x = x.
Proof. intros x H. apply wrap_small. rewrite size_mod_32. exact H. Qed.

Lemma wrap64_small : forall x, 0 <= x < 2 ^ 64 -> wrap S64 x = x.
Proof. intros x H. apply wrap_small. rewrite size_mod_64. exact H. Qed.

Lemma reg_set_same : forall regs r v, reg_set regs r v r = wrap S64 v.
Proof. intros. unfold reg_set. rewrite gpr_eqb_refl. reflexivity. Qed.

Lemma reg_set_other : forall regs r r' v, r <> r' -> reg_set regs r v r' = regs r'.
Proof.
  intros regs r r' v Hne. unfold reg_set.
  destruct (gpr_eqb r r') eqn:E; [apply gpr_eqb_eq in E; contradiction | reflexivity].
Qed.

Lemma reg_set32_same : forall regs r v, reg_set32 regs r v r = wrap S32 v.
Proof.
  intros. unfold reg_set32. rewrite reg_set_same.
  apply wrap64_small. pose proof (wrap32_bounds v). lia.
Qed.

Lemma reg_set32_other : forall regs r r' v, r <> r' -> reg_set32 regs r v r' = regs r'.
Proof. intros. unfold reg_set32. apply reg_set_other. exact H. Qed.

Lemma reg_set_bounds : forall regs r v r',
    (forall q, 0 <= regs q < 2 ^ 64) ->
    0 <= reg_set regs r v r' < 2 ^ 64.
Proof.
  intros regs r v r' H. unfold reg_set.
  destruct (gpr_eqb r r'); [apply wrap64_bounds | apply H].
Qed.

Lemma reg_set32_bounds : forall regs r v r',
    (forall q, 0 <= regs q < 2 ^ 64) ->
    0 <= reg_set32 regs r v r' < 2 ^ 64.
Proof. intros. unfold reg_set32. apply reg_set_bounds. exact H. Qed.

Lemma write_at_outside : forall z b a v a',
    (a' < a \/ a + Z.of_nat (size_bytes z) <= a') ->
    write_at z b a v a' = b a'.
Proof. intros. unfold write_at. apply write_bytes_outside. exact H. Qed.

(** The core 32-bit arena bitwidth containment lemma: any 32-bit unsigned
    index scaled by 2 plus a displacement in `[0, 4092]` lands strictly
    inside the `8 GiB + 4 KiB` arena without wrapping 64 bits. *)
Lemma sfi_arena_in_bounds : forall cfg p idx disp,
    cfg_wf cfg p ->
    0 <= idx < 2 ^ 32 ->
    0 <= disp <= 4092 ->
    wrap S64 (cfg_arena_base cfg + 2 * idx + disp) = cfg_arena_base cfg + 2 * idx + disp /\
    (forall k, cfg_arena_base cfg + 2 * idx + disp <= k < cfg_arena_base cfg + 2 * idx + disp + 4 ->
               in_arena cfg k).
Proof.
  intros cfg p idx disp Hwf Hidx Hdisp.
  destruct (wf_arena_range _ _ Hwf) as [Ha0 Ha1].
  unfold arena_bytes, in_arena in *.
  split.
  - apply wrap64_small. zlia.
  - intros k Hk. zlia.
Qed.

(** ## List, Table, and Decoding Lemmas *)

Lemma find_func_in : forall p name f,
    find_func p name = Some f -> In f (sp_funcs p) /\ sf_name f = name.
Proof.
  intros p name f H. unfold find_func in H.
  apply find_some in H as [Hin Heq]. apply String.eqb_eq in Heq. auto.
Qed.

Lemma find_table_in : forall p name t,
    find_table p name = Some t -> In t (sp_tables p) /\ st_name t = name.
Proof.
  intros p name t H. unfold find_table in H.
  apply find_some in H as [Hin Heq]. apply String.eqb_eq in Heq. auto.
Qed.

Lemma find_rt_in : forall p sym e,
    find_rt p sym = Some e -> In e (sp_rt p) /\ rt_sym e = sym.
Proof.
  intros p sym e H. unfold find_rt in H.
  apply find_some in H as [Hin Heq]. apply String.eqb_eq in Heq. auto.
Qed.

Lemma resolve_code_addr_ok : forall cfg p f addr,
    cfg_wf cfg p ->
    In f (sp_funcs p) ->
    cfg_code_addr cfg (sf_name f) = Some addr ->
    resolve_code_addr cfg p addr = Some (sf_name f).
Proof.
  intros cfg p f addr Hwf Hin Haddr.
  unfold resolve_code_addr.
  destruct (find (fun f0 => match cfg_code_addr cfg (sf_name f0) with
                            | Some a => a =? addr
                            | None => false
                            end) (sp_funcs p)) eqn:E.
  - apply find_some in E as [_ Heq].
    destruct (cfg_code_addr cfg (sf_name s)) eqn:Es; [| discriminate].
    apply Z.eqb_eq in Heq. subst z.
    f_equal. eapply wf_code_inj; eauto.
  - exfalso. eapply find_none in E; eauto.
    rewrite Haddr in E. rewrite Z.eqb_refl in E. discriminate.
Qed.

Lemma decode_ret_none : forall cfg p,
    decode_ret cfg p (cfg_ret_code cfg None) = Some None.
Proof.
  intros. unfold decode_ret. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma decode_pcs_found : forall cfg p f n pc,
    cfg_wf cfg p ->
    In f (sp_funcs p) ->
    (n <= length (sf_code f))%nat ->
    (pc < n)%nat ->
    decode_pcs cfg (sf_name f) (cfg_ret_code cfg (Some (sf_name f, pc))) n =
      Some (Some (sf_name f, pc)).
Proof.
  intros cfg p f n pc Hwf Hin Hle Hlt.
  induction n as [| n IH]; [lia |]. simpl.
  destruct (Nat.eq_dec pc n) as [-> | Hne].
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (cfg_ret_code cfg (Some (sf_name f, pc)) =? cfg_ret_code cfg (Some (sf_name f, n))) eqn:E.
    + apply Z.eqb_eq in E.
      apply (wf_ret_enc_inj _ _ Hwf) in E;
        [inversion E; contradiction | exists f; repeat split; [exact Hin | lia] | exists f; repeat split; [exact Hin | lia]].
    + apply IH; lia.
Qed.

Lemma decode_pcs_some_inv : forall cfg p f f' n pc r,
    cfg_wf cfg p ->
    In f (sp_funcs p) ->
    In f' (sp_funcs p) ->
    (pc < length (sf_code f))%nat ->
    (n <= length (sf_code f'))%nat ->
    decode_pcs cfg (sf_name f') (cfg_ret_code cfg (Some (sf_name f, pc))) n = Some r ->
    r = Some (sf_name f, pc).
Proof.
  intros cfg p f f' n pc r Hwf Hin Hin' Hpc Hn H.
  induction n as [| n IH]; [discriminate |]. simpl in H.
  destruct (cfg_ret_code cfg (Some (sf_name f, pc)) =? cfg_ret_code cfg (Some (sf_name f', n))) eqn:E.
  - apply Z.eqb_eq in E.
    apply (wf_ret_enc_inj _ _ Hwf) in E;
      [congruence
      | exists f; repeat split; [exact Hin | exact Hpc]
      | exists f'; repeat split; [exact Hin' | lia]].
  - apply IH; [lia | exact H].
Qed.

Lemma decode_ret_some : forall cfg p f pc,
    cfg_wf cfg p ->
    In f (sp_funcs p) ->
    (pc < length (sf_code f))%nat ->
    decode_ret cfg p (cfg_ret_code cfg (Some (sf_name f, pc))) = Some (Some (sf_name f, pc)).
Proof.
  intros cfg p f pc Hwf Hin Hlt.
  unfold decode_ret.
  destruct (cfg_ret_code cfg (Some (sf_name f, pc)) =? cfg_ret_code cfg None) eqn:E0.
  - apply Z.eqb_eq in E0.
    apply (wf_ret_enc_inj _ _ Hwf) in E0;
      [discriminate | exists f; repeat split; [exact Hin | exact Hlt] | exact I].
  - assert (Hsub : forall fs,
        (forall fx, In fx fs -> In fx (sp_funcs p)) ->
        In f fs ->
        decode_funcs cfg (cfg_ret_code cfg (Some (sf_name f, pc))) fs =
          Some (Some (sf_name f, pc))).
    { induction fs as [| f' fs' IH]; intros Hsub0 Hin0; [inversion Hin0 |].
      cbn [decode_funcs].
      destruct (decode_pcs cfg (sf_name f') (cfg_ret_code cfg (Some (sf_name f, pc))) (length (sf_code f'))) eqn:Ep.
      - f_equal. exact (decode_pcs_some_inv cfg p f f' (length (sf_code f')) pc _ Hwf Hin (Hsub0 _ (or_introl eq_refl)) Hlt (Nat.le_refl _) Ep).
      - destruct Hin0 as [-> | Hin'].
        + rewrite (decode_pcs_found cfg p f (length (sf_code f)) pc Hwf Hin (Nat.le_refl _) Hlt) in Ep.
          discriminate.
        + apply IH; [intros fx Hfx; apply Hsub0; right; exact Hfx | exact Hin']. }
    apply Hsub; [intros fx Hfx; exact Hfx | exact Hin].
Qed.

(** ## Certificate Extraction from [check_func_with] *)

Lemma fold_left_check_inv : forall p f inv code pc0 ins pc,
    fst (fold_left
           (fun acc i =>
              let '(ok, k) := acc in
              if negb ok then (false, S k)
              else match ZMap.find (Z.of_nat k) inv with
                   | None => (true, S k)
                   | Some a =>
                       match check_ins p f k a i with
                       | None => (false, S k)
                       | Some succs =>
                           (forallb (fun s =>
                                       let '(npc, na) := s in
                                       (npc <? length (sf_code f))%nat
                                       && match ZMap.find (Z.of_nat npc) inv with
                                          | Some ta => abs_sub na ta
                                          | None => false
                                          end) succs, S k)
                       end
                   end)
           code (true, pc0)) = true ->
    nth_error code pc = Some ins ->
    forall a, ZMap.find (Z.of_nat (pc0 + pc)) inv = Some a ->
    exists succs,
      check_ins p f (pc0 + pc) a ins = Some succs /\
      (forall npc na, In (npc, na) succs ->
         (npc < length (sf_code f))%nat /\
         exists ta, ZMap.find (Z.of_nat npc) inv = Some ta /\ abs_sub na ta = true).
Proof.
  intros p f inv code.
  induction code as [| i rest IH]; intros pc0 ins pc Hfold Hnth a Hfind.
  - destruct pc; discriminate.
  - simpl in Hfold.
    assert (Hfalse : forall l k,
      fst (fold_left
             (fun acc i0 =>
                let '(ok, k0) := acc in
                if negb ok then (false, S k0)
                else match ZMap.find (Z.of_nat k0) inv with
                     | None => (true, S k0)
                     | Some a0 =>
                         match check_ins p f k0 a0 i0 with
                         | None => (false, S k0)
                         | Some succs =>
                             (forallb (fun s =>
                                         let '(npc, na) := s in
                                         (npc <? length (sf_code f))%nat
                                         && match ZMap.find (Z.of_nat npc) inv with
                                            | Some ta => abs_sub na ta
                                            | None => false
                                            end) succs, S k0)
                         end
                     end) l (false, k)) = false).
    { induction l as [| x xs IHl]; intro k; [reflexivity | simpl; apply IHl]. }
    destruct pc as [| pc'].
    + simpl in Hnth. inversion Hnth; subst i.
      rewrite Nat.add_0_r in Hfind. rewrite Hfind in Hfold.
      destruct (check_ins p f pc0 a ins) as [succs |] eqn:Eci; [| rewrite Hfalse in Hfold; discriminate].
      destruct (forallb _ succs) eqn:Efa; [| rewrite Hfalse in Hfold; discriminate].
      exists succs. split; [rewrite Nat.add_0_r; exact Eci |].
      intros npc na Hin.
      rewrite forallb_forall in Efa. specialize (Efa (npc, na) Hin).
      apply andb_prop in Efa as [Hlt Hta].
      apply Nat.ltb_lt in Hlt. split; [exact Hlt |].
      destruct (ZMap.find (Z.of_nat npc) inv) as [ta |] eqn:Ef; [exists ta; auto | discriminate].
    + simpl in Hnth.
      destruct (ZMap.find (Z.of_nat pc0) inv) as [a0 |].
      * destruct (check_ins p f pc0 a0 i) as [succs |]; [| rewrite Hfalse in Hfold; discriminate].
        destruct (forallb _ succs); [| rewrite Hfalse in Hfold; discriminate].
        replace (pc0 + S pc')%nat with (S pc0 + pc')%nat in Hfind by lia.
        replace (pc0 + S pc')%nat with (S pc0 + pc')%nat by lia.
        eapply IH; eauto.
      * replace (pc0 + S pc')%nat with (S pc0 + pc')%nat in Hfind by lia.
        replace (pc0 + S pc')%nat with (S pc0 + pc')%nat by lia.
        eapply IH; eauto.
Qed.

Lemma check_func_at : forall p f pc ins a,
    check_func p f = true ->
    nth_error (sf_code f) pc = Some ins ->
    ZMap.find (Z.of_nat pc) (infer_func p f) = Some a ->
    exists succs,
      check_ins p f pc a ins = Some succs /\
      (forall npc na, In (npc, na) succs ->
         (npc < length (sf_code f))%nat /\
         exists ta, ZMap.find (Z.of_nat npc) (infer_func p f) = Some ta /\ abs_sub na ta = true).
Proof.
  intros p f pc ins a Hcf Hnth Hfind.
  unfold check_func, check_func_with in Hcf.
  apply andb_prop in Hcf as [_ Hfold].
  pose proof (fold_left_check_inv p f (infer_func p f) (sf_code f) 0%nat ins pc Hfold Hnth a).
  simpl in H. apply H. exact Hfind.
Qed.

Lemma check_func_entry : forall p f,
    check_func p f = true ->
    func_header_ok f = true /\
    exists a0, ZMap.find 0 (infer_func p f) = Some a0 /\ abs_sub (entry_abs f) a0 = true.
Proof.
  intros p f Hcf. unfold check_func, check_func_with in Hcf.
  apply andb_prop in Hcf as [H1 _].
  apply andb_prop in H1 as [Hhdr H0].
  split; [exact Hhdr |].
  destruct (ZMap.find 0 (infer_func p f)) as [a0 |] eqn:E; [exists a0; auto | discriminate].
Qed.

(** ## Concrete Satisfaction of Abstract States *)

(** Static memory well-formedness: every `.data.rel.ro` dispatch table in
    [p] holds its exact target function code addresses in [mem], and every
    address in `arena ∪ roots ∪ stack` and every table is mapped in [mapped]. *)
Record mem_wf (cfg : sandbox_cfg) (p : sfi_prog) (mem : byte_map) (mapped : Z -> bool) : Prop := mkmwf {
  mwf_arena_mapped : forall a, in_arena cfg a -> mapped a = true;
  mwf_roots_mapped : forall a, in_roots cfg a -> mapped a = true;
  mwf_stack_mapped : forall a, in_stack cfg a -> mapped a = true;
  mwf_tables : forall t base,
      In t (sp_tables p) ->
      cfg_table_addr cfg (st_name t) = Some base ->
      (forall k, (k < length (st_entries t))%nat ->
         all_mapped 8%nat mapped (base + 8 * Z.of_nat k) = true /\
         exists fn f addr,
           nth_error (st_entries t) k = Some fn /\
           find_func p fn = Some f /\
           sf_arity f = st_arity t /\
           cfg_code_addr cfg fn = Some addr /\
           read_at S64 mem (base + 8 * Z.of_nat k) = addr)
}.

(** Concrete satisfaction of abstract state [a] inside function [f] whose
    frame entered with return slot [entry_sp] and shadow-root pointer [entry_rp]. *)
Record abs_sat (cfg : sandbox_cfg) (p : sfi_prog) (f : sfi_func)
               (entry_sp entry_rp : Z) (a : abs_state) (s : sfi_state) : Prop := mkasat {
  sat_regs64 : forall r, 0 <= st_regs s r < 2 ^ 64;
  sat_r14 : st_regs s R14 = cfg_arena_base cfg;
  sat_rsp : st_regs s RSp = entry_sp - (if as_rsp_active a then sf_frame f else 0);
  sat_rsp_chk : as_rsp_checked a = true ->
                (if sf_frame f =? 0 then True else cfg_stack_limit cfg < entry_sp - sf_frame f);
  sat_r15 : st_regs s R15 = entry_rp + as_rp_adj a;
  sat_roots_chk : as_roots_checked a = true -> entry_rp + 4 * sf_roots f <= cfg_roots_limit cfg;
  sat_z32 : forall r, as_z32 a r = true -> 0 <= st_regs s r < 2 ^ 32;
  sat_flag :
    match as_flag a with
    | FFNone => True
    | FFStackLim =>
        as_rsp_active a = true /\
        st_flags s = flags_cmp S64 (st_regs s RSp) (cfg_stack_limit cfg)
    | FFRootsLim =>
        st_regs s RAx = entry_rp + 4 * sf_roots f /\
        st_flags s = flags_cmp S64 (st_regs s RAx) (cfg_roots_limit cfg)
    | FFTestEven =>
        0 <= st_regs s RAx < 2 ^ 32 /\
        st_flags s = flags_test S32 (st_regs s RAx) 1
    | FFCmpBound k =>
        0 <= k < 2 ^ 32 /\
        0 <= st_regs s RAx < 2 ^ 32 /\
        st_flags s = flags_cmp S32 (st_regs s RAx) k
    end;
  sat_rax_roots : as_rax_roots a = true -> st_regs s RAx = entry_rp + 4 * sf_roots f;
  sat_eax_even : as_eax_even a = true -> st_regs s RAx mod 2 = 0;
  sat_eax_bound : forall bnd, as_eax_bound a = Some bnd -> st_regs s RAx < bnd;
  sat_rbp :
    match as_rbp a with
    | RbpNone => True
    | RbpTable tbl =>
        exists t base, find_table p tbl = Some t /\ cfg_table_addr cfg tbl = Some base /\
                       st_regs s RBp = base
    | RbpCode ar =>
        exists fn cf addr, find_func p fn = Some cf /\ sf_arity cf = ar /\
                           cfg_code_addr cfg fn = Some addr /\ st_regs s RBp = addr
    end;
  sat_rt_rdi : as_rt_rdi a = true -> st_regs s RDi = cfg_arena_base cfg;
  sat_rt_rsi : forall off, as_rt_rsi a = Some off ->
      st_regs s RSi = entry_rp + off /\ off mod 4 = 0
}.

(** Ghost call stack recording active caller frames above the current frame. *)
Record call_frame := mkcf {
  cf_ret_slot : Z;
  cf_ret_loc : option (string * nat);
  cf_caller_sp : Z;
  cf_caller_rp : Z;
  cf_caller_out : Z;
  cf_caller_roots_chk : bool;
  cf_caller_rp_adj : Z;
  cf_caller_abs : abs_state
}.

(** Invariant on a chain of saved call frames in concrete memory [mem]. *)
Fixpoint stack_wf (cfg : sandbox_cfg) (p : sfi_prog) (mem : byte_map)
                  (cur_sp cur_rp : Z) (cur_ar : nat) (frames : list call_frame) : Prop :=
  match frames with
  | [] => False
  | fr :: rest =>
      cf_ret_slot fr = cur_sp /\
      cfg_stack_limit cfg <= cur_sp /\
      cur_sp mod 8 = 0 /\
      incoming_stack_bytes cur_ar <= cf_caller_out fr /\
      cur_sp + 8 + cf_caller_out fr <= cfg_stack_top cfg /\
      cfg_roots_base cfg <= cur_rp /\
      cur_rp <= cfg_roots_limit cfg /\
      cur_rp mod 4 = 0 /\
      read_at S64 mem cur_sp = cfg_ret_code cfg (cf_ret_loc fr) /\
      match cf_ret_loc fr, rest with
      | None, [] => True
      | Some (cfn, cpc), _ :: _ =>
          exists cf a_ret,
            find_func p cfn = Some cf /\
            (cpc < length (sf_code cf))%nat /\
            ZMap.find (Z.of_nat cpc) (infer_func p cf) = Some a_ret /\
            abs_sub (abs_after_call (cf_caller_abs fr)) a_ret = true /\
            as_rsp_active (cf_caller_abs fr) = true /\
            as_rsp_checked (cf_caller_abs fr) = true /\
            0 < sf_frame cf /\
            cf_caller_out fr = sf_frame cf /\
            cur_sp + 8 = cf_caller_sp fr - sf_frame cf /\
            cur_rp = cf_caller_rp fr + as_rp_adj (cf_caller_abs fr) /\
            (as_roots_checked (cf_caller_abs fr) = true ->
               cf_caller_rp fr + 4 * sf_roots cf <= cfg_roots_limit cfg) /\
            stack_wf cfg p mem (cf_caller_sp fr) (cf_caller_rp fr) (sf_arity cf) rest
      | _, _ => False
      end
  end.

(** Full invariant on a running sandbox state. *)
Inductive state_inv (cfg : sandbox_cfg) (p : sfi_prog) (s : sfi_state) : Prop :=
| mksinv (si_func : sfi_func) (si_abs : abs_state)
         (si_entry_sp si_entry_rp : Z) (si_frames : list call_frame) :
    find_func p (st_fn s) = Some si_func ->
    (st_pc s < length (sf_code si_func))%nat ->
    ZMap.find (Z.of_nat (st_pc s)) (infer_func p si_func) = Some si_abs ->
    mem_wf cfg p (st_mem s) (st_mapped s) ->
    abs_sat cfg p si_func si_entry_sp si_entry_rp si_abs s ->
    stack_wf cfg p (st_mem s) si_entry_sp si_entry_rp (sf_arity si_func) si_frames ->
    state_inv cfg p s.

(** ## Subsumption and Memory-Preservation Lemmas *)

Lemma z32_sub_sound : forall a b r,
    z32_sub a b = true -> b r = true -> a r = true.
Proof.
  intros a b r Hsub Hbr. unfold z32_sub in Hsub.
  rewrite forallb_forall in Hsub.
  assert (Hin : In r all_gprs) by (destruct r; simpl; tauto).
  specialize (Hsub r Hin). rewrite Hbr in Hsub. simpl in Hsub. exact Hsub.
Qed.

Lemma abs_sub_sat : forall cfg p f esp erp a b s,
    abs_sub a b = true ->
    abs_sat cfg p f esp erp a s ->
    abs_sat cfg p f esp erp b s.
Proof.
  intros cfg p f esp erp a b s Hsub Hsat.
  unfold abs_sub in Hsub.
  apply andb_prop in Hsub as [Hsub Hrsi].
  apply andb_prop in Hsub as [Hsub Hrdi].
  apply andb_prop in Hsub as [Hsub Hrbp].
  apply andb_prop in Hsub as [Hsub Hbnd].
  apply andb_prop in Hsub as [Hsub Heven].
  apply andb_prop in Hsub as [Hsub Hraxr].
  apply andb_prop in Hsub as [Hsub Hfl].
  apply andb_prop in Hsub as [Hsub Hrpa].
  apply andb_prop in Hsub as [Hsub Hrchk].
  apply andb_prop in Hsub as [Hsub Hspchk].
  apply andb_prop in Hsub as [Hz32 Hact].
  apply Bool.eqb_prop in Hact.
  apply Z.eqb_eq in Hrpa.
  destruct Hsat as [Hr64 Hr14 Hrsp Hrsp_chk Hr15 Hroots_chk Hz32s Hflag Hraxr_s Heven_s Hbnd_s Hrbp_s Hrdi_s Hrsi_s].
  constructor; auto.
  - rewrite <- Hact. exact Hrsp.
  - intro Hb. apply Hrsp_chk. destruct (as_rsp_checked a); [reflexivity | rewrite Hb in Hspchk; discriminate].
  - rewrite <- Hrpa. exact Hr15.
  - intro Hb. apply Hroots_chk. destruct (as_roots_checked a); [reflexivity | rewrite Hb in Hrchk; discriminate].
  - intros r Hr. apply Hz32s. eapply z32_sub_sound; eauto.
  - destruct (as_flag b) eqn:Efb; [exact I | | | |];
    unfold flag_sub in Hfl;
    destruct (as_flag a) eqn:Efa; simpl in Hfl; try discriminate;
    try (apply Z.eqb_eq in Hfl; subst);
    try exact Hflag.
    + destruct Hflag as [Ha Hf0]. split; [congruence | exact Hf0].
  - intro Hb. apply Hraxr_s. destruct (as_rax_roots a); [reflexivity | rewrite Hb in Hraxr; discriminate].
  - intro Hb. apply Heven_s. destruct (as_eax_even a); [reflexivity | rewrite Hb in Heven; discriminate].
  - intros bnd Hbn. unfold bound_sub in Hbnd. rewrite Hbn in Hbnd.
    destruct (as_eax_bound a) as [na |] eqn:Ena; [| discriminate].
    apply Z.leb_le in Hbnd. specialize (Hbnd_s na eq_refl). lia.
  - destruct (as_rbp b) eqn:Erb; [exact I | |];
    unfold rbp_sub in Hrbp;
    destruct (as_rbp a) eqn:Era; simpl in Hrbp; try discriminate.
    + apply String.eqb_eq in Hrbp. subst. exact Hrbp_s.
    + apply Nat.eqb_eq in Hrbp. subst. exact Hrbp_s.
  - intro Hb. apply Hrdi_s. destruct (as_rt_rdi a); [reflexivity | rewrite Hb in Hrdi; discriminate].
  - intros off Hoff. unfold rsi_sub in Hrsi. rewrite Hoff in Hrsi.
    destruct (as_rt_rsi a) as [oa |] eqn:Eoa; [| discriminate].
    apply Z.eqb_eq in Hrsi. subst. apply Hrsi_s. reflexivity.
Qed.

Lemma mem_wf_write_sandbox : forall cfg p mem mapped z a v,
    cfg_wf cfg p ->
    mem_wf cfg p mem mapped ->
    (forall k, a <= k < a + Z.of_nat (size_bytes z) -> in_sandbox cfg k) ->
    mem_wf cfg p (write_at z mem a v) mapped.
Proof.
  intros cfg p mem mapped z a v Hwf Hmwf Hsb.
  destruct Hmwf. constructor; auto.
  intros t base Ht Htb k Hk.
  destruct (mwf_tables0 t base Ht Htb k Hk) as [Hmap [fn [f [addr [Hnth [Hff [Har [Hca Hrd]]]]]]]].
  split; [exact Hmap |].
  exists fn, f, addr. repeat split; auto.
  rewrite <- Hrd. apply read_at_agree. intros i Hi.
  apply write_at_outside.
  destruct (wf_tables_present _ _ Hwf t Ht) as [base' [Htb' [_ [_ Hdisj]]]].
  rewrite Htb in Htb'. inversion Htb'; subst base'.
  assert (Hnsb : ~ in_sandbox cfg (base + 8 * Z.of_nat k + i)).
  { apply Hdisj. simpl in Hi. lia. }
  destruct (Z_lt_ge_dec (base + 8 * Z.of_nat k + i) a); [left; lia |].
  destruct (Z_lt_ge_dec (base + 8 * Z.of_nat k + i) (a + Z.of_nat (size_bytes z))); [| right; lia].
  exfalso. apply Hnsb. apply Hsb. lia.
Qed.

Lemma stack_wf_write_below : forall cfg p mem cur_sp cur_rp cur_ar frames z a v,
    a + Z.of_nat (size_bytes z) <= cur_sp ->
    stack_wf cfg p mem cur_sp cur_rp cur_ar frames ->
    stack_wf cfg p (write_at z mem a v) cur_sp cur_rp cur_ar frames.
Proof.
  intros cfg p mem cur_sp cur_rp cur_ar frames.
  revert cur_sp cur_rp cur_ar.
  induction frames as [| fr rest IH]; intros cur_sp cur_rp cur_ar z a v Hbelow Hswf.
  - contradiction.
  - simpl in *.
    destruct Hswf as [Hslot [Hlim [Hal [Hout [Htop [Hrb [Hrl [Hr4 [Hrd Hrest]]]]]]]]].
    repeat split; auto.
    + rewrite <- Hrd. apply read_at_agree. intros i Hi.
      apply write_at_outside. right. lia.
    + destruct (cf_ret_loc fr) as [[cfn cpc] |]; destruct rest as [| fr2 rest2]; try contradiction; auto.
      destruct Hrest as [cf [a_ret [Hff [Hlt [Hinv [Hsub [Hact [Hchk [Hfr [Hco [Hsp [Hrp [Hrc Hrec]]]]]]]]]]]]].
      exists cf, a_ret. do 11 (split; [assumption |]).
      eapply IH; [lia | exact Hrec].
Qed.

Lemma stack_wf_write_nonstack : forall cfg p mem cur_sp cur_rp cur_ar frames z a v,
    (forall k, a <= k < a + Z.of_nat (size_bytes z) -> ~ in_stack cfg k) ->
    stack_wf cfg p mem cur_sp cur_rp cur_ar frames ->
    stack_wf cfg p (write_at z mem a v) cur_sp cur_rp cur_ar frames.
Proof.
  intros cfg p mem cur_sp cur_rp cur_ar frames.
  revert cur_sp cur_rp cur_ar.
  induction frames as [| fr rest IH]; intros cur_sp cur_rp cur_ar z a v Hns Hswf.
  - contradiction.
  - simpl in *.
    destruct Hswf as [Hslot [Hlim [Hal [Hout [Htop [Hrb [Hrl [Hr4 [Hrd Hrest]]]]]]]]].
    assert (Hout0 : 0 <= cf_caller_out fr).
    { unfold incoming_stack_bytes in Hout. lia. }
    repeat split; auto.
    + rewrite <- Hrd. apply read_at_agree. intros i Hi.
      apply write_at_outside.
      destruct (Z_lt_ge_dec (cur_sp + i) a); [left; lia |].
      destruct (Z_lt_ge_dec (cur_sp + i) (a + Z.of_nat (size_bytes z))); [| right; lia].
      exfalso. apply (Hns (cur_sp + i)); [lia |].
      unfold in_stack. simpl in Hi. lia.
    + destruct (cf_ret_loc fr) as [[cfn cpc] |]; destruct rest as [| fr2 rest2]; try contradiction; auto.
      destruct Hrest as [cf [a_ret [Hff [Hlt [Hinv [Hsub [Hact [Hchk [Hfr [Hco [Hsp [Hrp [Hrc Hrec]]]]]]]]]]]]].
      exists cf, a_ret. do 11 (split; [assumption |]).
      eapply IH; eauto.
Qed.

Lemma stack_wf_push : forall cfg p mem cur_sp cur_rp cur_ar frames
                             new_sp new_rp new_ar cfn cpc cf a_ret f_abs f_out,
    cfg_stack_limit cfg <= new_sp ->
    new_sp mod 8 = 0 ->
    incoming_stack_bytes new_ar <= f_out ->
    new_sp + 8 + f_out <= cfg_stack_top cfg ->
    cfg_roots_base cfg <= new_rp ->
    new_rp <= cfg_roots_limit cfg ->
    new_rp mod 4 = 0 ->
    find_func p cfn = Some cf ->
    (cpc < length (sf_code cf))%nat ->
    ZMap.find (Z.of_nat cpc) (infer_func p cf) = Some a_ret ->
    abs_sub (abs_after_call f_abs) a_ret = true ->
    as_rsp_active f_abs = true ->
    as_rsp_checked f_abs = true ->
    0 < sf_frame cf ->
    f_out = sf_frame cf ->
    new_sp + 8 = cur_sp - sf_frame cf ->
    new_rp = cur_rp + as_rp_adj f_abs ->
    (as_roots_checked f_abs = true -> cur_rp + 4 * sf_roots cf <= cfg_roots_limit cfg) ->
    cur_ar = sf_arity cf ->
    0 <= cfg_ret_code cfg (Some (cfn, cpc)) < 2 ^ 64 ->
    stack_wf cfg p mem cur_sp cur_rp cur_ar frames ->
    stack_wf cfg p (write_at S64 mem new_sp (cfg_ret_code cfg (Some (cfn, cpc))))
             new_sp new_rp new_ar
             (mkcf new_sp (Some (cfn, cpc)) cur_sp cur_rp f_out (as_roots_checked f_abs) (as_rp_adj f_abs) f_abs :: frames).
Proof.
  intros cfg p mem cur_sp cur_rp cur_ar frames
         new_sp new_rp new_ar cfn cpc cf a_ret f_abs f_out
         Hlim Hmod Hinc Htop Hrb Hrl Hr4 Hff Hlt Hinv Hsub Hact Hchk Hfr Hout Hsp Hrp Hrc Har Hret Hswf.
  destruct frames as [| fr0 rest0]; [contradiction |].
  change (cf_ret_slot (mkcf new_sp (Some (cfn, cpc)) cur_sp cur_rp f_out (as_roots_checked f_abs) (as_rp_adj f_abs) f_abs) = new_sp /\
          cfg_stack_limit cfg <= new_sp /\
          new_sp mod 8 = 0 /\
          incoming_stack_bytes new_ar <= f_out /\
          new_sp + 8 + f_out <= cfg_stack_top cfg /\
          cfg_roots_base cfg <= new_rp /\
          new_rp <= cfg_roots_limit cfg /\
          new_rp mod 4 = 0 /\
          read_at S64 (write_at S64 mem new_sp (cfg_ret_code cfg (Some (cfn, cpc)))) new_sp =
            cfg_ret_code cfg (Some (cfn, cpc)) /\
          exists cf' a_ret',
            find_func p cfn = Some cf' /\
            (cpc < length (sf_code cf'))%nat /\
            ZMap.find (Z.of_nat cpc) (infer_func p cf') = Some a_ret' /\
            abs_sub (abs_after_call f_abs) a_ret' = true /\
            as_rsp_active f_abs = true /\
            as_rsp_checked f_abs = true /\
            0 < sf_frame cf' /\
            f_out = sf_frame cf' /\
            new_sp + 8 = cur_sp - sf_frame cf' /\
            new_rp = cur_rp + as_rp_adj f_abs /\
            (as_roots_checked f_abs = true -> cur_rp + 4 * sf_roots cf' <= cfg_roots_limit cfg) /\
            stack_wf cfg p (write_at S64 mem new_sp (cfg_ret_code cfg (Some (cfn, cpc))))
                     cur_sp cur_rp (sf_arity cf') (fr0 :: rest0)).
  repeat (split; [assumption || reflexivity || (rewrite read_write_at_same; apply wrap64_small; exact Hret) |]).
  exists cf, a_ret.
  do 11 (split; [assumption |]).
  eapply stack_wf_write_below; [change (Z.of_nat (size_bytes S64)) with 8; lia | subst cur_ar; exact Hswf].
Qed.

Lemma z32_entry_sound : forall ar i m base r,
    check_arg_z32 ar i m = true ->
    (forall q, base q = true -> m q = true) ->
    z32_add_args ar i base r = true ->
    m r = true.
Proof.
  induction ar as [| ar IH]; intros i m base r Hchk Hbase Hz.
  - simpl in Hz. apply Hbase. exact Hz.
  - simpl in Hchk, Hz.
    destruct (gpr_arg i) as [rg |] eqn:Eg; [| apply Hbase; exact Hz].
    apply andb_prop in Hchk as [Hrg Hrest].
    eapply IH; [exact Hrest | | exact Hz].
    intros q Hq. rewrite z32_set_eq in Hq.
    destruct (gpr_eqb rg q) eqn:Eq; [apply gpr_eqb_eq in Eq; subst; exact Hrg | apply Hbase; exact Hq].
Qed.

Lemma z32_add_args_other : forall ar i base r,
    (forall k, gpr_arg k <> Some r) ->
    z32_add_args ar i base r = base r.
Proof.
  induction ar as [| ar IH]; intros i base r Hne; [reflexivity |].
  simpl. destruct (gpr_arg i) as [rg |] eqn:Eg; [| reflexivity].
  rewrite IH by exact Hne. rewrite z32_set_eq.
  destruct (gpr_eqb rg r) eqn:Eq; [apply gpr_eqb_eq in Eq; subst; exfalso; eapply Hne; exact Eg | reflexivity].
Qed.

Lemma z32_entry_ne_rsp : forall ar, z32_entry ar RSp = false.
Proof.
  intro ar. unfold z32_entry. rewrite z32_add_args_other; [reflexivity |].
  intros k Hk. destruct k as [|[|[|[|[|[|]]]]]]; simpl in Hk; discriminate.
Qed.

(** ## Operand Evaluation and Flag Lemmas *)

Lemma eval_op32_ok : forall cfg p f esp erp a s frames o,
    cfg_wf cfg p ->
    func_header_ok f = true ->
    mem_wf cfg p (st_mem s) (st_mapped s) ->
    abs_sat cfg p f esp erp a s ->
    stack_wf cfg p (st_mem s) esp erp (sf_arity f) frames ->
    check_op32 f a o = true ->
    exists v, eval_op32 s o = Some v.
Proof.
  intros cfg p f esp erp a s frames o Hwf Hhdr Hmwf Hsat Hswf Hop.
  destruct frames as [| fr rest]; [contradiction |].
  cbn [stack_wf] in Hswf.
  destruct Hswf as [_ [Hslim [_ [Hout [Hstop [Hrb [Hrl _]]]]]]].
  unfold incoming_stack_bytes in *.
  unfold func_header_ok in Hhdr.
  repeat (apply andb_prop in Hhdr; destruct Hhdr as [Hhdr ?]).
  destruct o; cbn [eval_op32 check_op32] in *; [eexists; reflexivity | eexists; reflexivity | | |].
  - (* O32Stack *)
    unfold check_stack_read in Hop.
    apply orb_prop in Hop as [Hown | Hinc].
    + apply andb_prop in Hown as [Hown Hhi].
      apply andb_prop in Hown as [Hown Hlo].
      apply andb_prop in Hown as [Hact Hchk_b].
      apply Z.leb_le in Hlo, Hhi.
      rewrite (sat_rsp _ _ _ _ _ _ _ Hsat). rewrite Hact.
      pose proof (sat_rsp_chk _ _ _ _ _ _ _ Hsat Hchk_b) as Hchk.
      destruct (sf_frame f =? 0) eqn:Ef0.
      * apply Z.eqb_eq in Ef0. lia.
      * simpl in Hchk. destruct (wf_stack_range _ _ Hwf) as [Hs1 [Hs2 Hs3]].
        rewrite wrap64_small by zlia.
        assert (Hm : all_mapped 4%nat (st_mapped s) (esp - sf_frame f + off) = true).
        { apply all_mapped_spec. intros i Hi. apply (mwf_stack_mapped _ _ _ _ Hmwf). unfold in_stack. zlia. }
        rewrite Hm. eexists; reflexivity.
    + apply andb_prop in Hinc as [Hlo Hhi]. apply Z.leb_le in Hlo, Hhi.
      rewrite (sat_rsp _ _ _ _ _ _ _ Hsat).
      destruct (wf_stack_range _ _ Hwf) as [Hs1 [Hs2 Hs3]].
      assert (Haddr : wrap S64 (esp - (if as_rsp_active a then sf_frame f else 0) + off) =
                      esp - (if as_rsp_active a then sf_frame f else 0) + off).
      { apply wrap64_small. destruct (as_rsp_active a); cbv zeta iota in Hlo, Hhi; zlia. }
      rewrite Haddr.
      assert (Hm : all_mapped 4%nat (st_mapped s)
                     (esp - (if as_rsp_active a then sf_frame f else 0) + off) = true).
      { apply all_mapped_spec. intros i Hi. apply (mwf_stack_mapped _ _ _ _ Hmwf).
        unfold in_stack. destruct (as_rsp_active a); cbv zeta iota in Hlo, Hhi; zlia. }
      rewrite Hm. eexists; reflexivity.
  - (* O32Root *)
    unfold check_root_access in Hop.
    apply andb_prop in Hop as [Hop Hhi].
    apply andb_prop in Hop as [Hop Hlo].
    apply andb_prop in Hop as [Hrchk_b Hadj].
    apply Z.eqb_eq in Hadj. apply Z.leb_le in Hlo, Hhi.
    rewrite (sat_r15 _ _ _ _ _ _ _ Hsat). rewrite Hadj.
    pose proof (sat_roots_chk _ _ _ _ _ _ _ Hsat Hrchk_b) as Hrchk.
    destruct (wf_roots_range _ _ Hwf) as [Hr1 [Hr2 Hr3]].
    rewrite Z.add_0_r. rewrite wrap64_small by zlia.
    assert (Hm : all_mapped 4%nat (st_mapped s) (erp + off) = true).
    { apply all_mapped_spec. intros i Hi. apply (mwf_roots_mapped _ _ _ _ Hmwf). unfold in_roots. zlia. }
    rewrite Hm. eexists; reflexivity.
  - (* O32Arena *)
    unfold check_arena_access in Hop.
    apply andb_prop in Hop as [Hd Hz]. apply andb_prop in Hd as [Hd0 Hd1].
    apply Z.leb_le in Hd0, Hd1.
    pose proof (sat_z32 _ _ _ _ _ _ _ Hsat idx Hz) as Hidx.
    rewrite (sat_r14 _ _ _ _ _ _ _ Hsat).
    destruct (sfi_arena_in_bounds cfg p (st_regs s idx) disp Hwf Hidx ltac:(lia)) as [Hwr Hin].
    rewrite Hwr.
    assert (Hm : all_mapped 4%nat (st_mapped s) (cfg_arena_base cfg + 2 * st_regs s idx + disp) = true).
    { apply all_mapped_spec. intros i Hi. apply (mwf_arena_mapped _ _ _ _ Hmwf). apply Hin. lia. }
    rewrite Hm. eexists; reflexivity.
Qed.

Lemma abs_write32_sat : forall cfg p f esp erp a s dst v fl,
    writable_gpr32 dst = true ->
    abs_sat cfg p f esp erp a s ->
    abs_sat cfg p f esp erp (abs_write32 a dst)
            (mkst (st_fn s) (S (st_pc s)) (reg_set32 (st_regs s) dst v) fl (st_mem s) (st_mapped s)).
Proof.
  intros cfg p f esp erp a s dst v fl Hw Hsat.
  unfold writable_gpr32 in Hw.
  assert (Hne_sp : dst <> RSp) by (destruct dst; simpl in Hw; try discriminate; congruence).
  assert (Hne_14 : dst <> R14) by (destruct dst; simpl in Hw; try discriminate; congruence).
  assert (Hne_15 : dst <> R15) by (destruct dst; simpl in Hw; try discriminate; congruence).
  destruct_sat Hsat.
  constructor; simpl; auto.
  - intro r. apply reg_set32_bounds. exact sat_regs640.
  - rewrite reg_set32_other; auto.
  - rewrite reg_set32_other; auto.
  - rewrite reg_set32_other; auto.
  - intros r Hr. rewrite z32_set_eq in Hr.
    destruct (gpr_eqb dst r) eqn:Eq.
    + apply gpr_eqb_eq in Eq. subst. rewrite reg_set32_same. apply wrap32_bounds.
    + rewrite reg_set32_other; [apply sat_z320; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - destruct (gpr_eqb dst RAx) eqn:Eq; [discriminate |].
    intro Hr. rewrite reg_set32_other; [apply sat_rax_roots0; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - destruct (gpr_eqb dst RAx) eqn:Eq; [discriminate |].
    intro Hr. rewrite reg_set32_other; [apply sat_eax_even0; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - destruct (gpr_eqb dst RAx) eqn:Eq; [intros; discriminate |].
    intros bnd Hbnd. rewrite reg_set32_other; [apply sat_eax_bound0; exact Hbnd | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - destruct (gpr_eqb dst RBp) eqn:Eq; [exact I |].
    assert (Hne : dst <> RBp) by (intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate).
    destruct (as_rbp a); [exact I | |];
    [destruct sat_rbp0 as [t [base [H1 [H2 H3]]]]; exists t, base; rewrite reg_set32_other; auto
    | destruct sat_rbp0 as [fn [cf [addr [H1 [H2 [H3 H4]]]]]]; exists fn, cf, addr; rewrite reg_set32_other; auto].
  - destruct (gpr_eqb dst RDi) eqn:Eq; [discriminate |].
    intro Hr. rewrite reg_set32_other; [apply sat_rt_rdi0; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - destruct (gpr_eqb dst RSi) eqn:Eq; [intros; discriminate |].
    intros off Hoff. destruct (sat_rt_rsi0 off Hoff) as [Hsi Hm4].
    split; [rewrite reg_set32_other; [exact Hsi | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate] | exact Hm4].
Qed.

Lemma abs_clobber64_sat : forall cfg p f esp erp a s dst v fl,
    dst <> RSp -> dst <> R14 -> dst <> R15 ->
    abs_sat cfg p f esp erp a s ->
    abs_sat cfg p f esp erp (abs_clobber64 a dst)
            (mkst (st_fn s) (S (st_pc s)) (reg_set (st_regs s) dst v) fl (st_mem s) (st_mapped s)).
Proof.
  intros cfg p f esp erp a s dst v fl Hne_sp Hne_14 Hne_15 Hsat.
  destruct_sat Hsat.
  constructor; simpl; auto.
  - intro r. apply reg_set_bounds. exact sat_regs640.
  - rewrite reg_set_other; auto.
  - rewrite reg_set_other; auto.
  - rewrite reg_set_other; auto.
  - intros r Hr. rewrite z32_set_eq in Hr.
    destruct (gpr_eqb dst r) eqn:Eq; [discriminate |].
    rewrite reg_set_other; [apply sat_z320; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - destruct (gpr_eqb dst RAx) eqn:Eq; [discriminate |].
    intro Hr. rewrite reg_set_other; [apply sat_rax_roots0; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - destruct (gpr_eqb dst RAx) eqn:Eq; [discriminate |].
    intro Hr. rewrite reg_set_other; [apply sat_eax_even0; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - destruct (gpr_eqb dst RAx) eqn:Eq; [intros; discriminate |].
    intros bnd Hbnd. rewrite reg_set_other; [apply sat_eax_bound0; exact Hbnd | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - destruct (gpr_eqb dst RBp) eqn:Eq; [exact I |].
    assert (Hne : dst <> RBp) by (intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate).
    destruct (as_rbp a); [exact I | |];
    [destruct sat_rbp0 as [t [base [H1 [H2 H3]]]]; exists t, base; rewrite reg_set_other; auto
    | destruct sat_rbp0 as [fn [cf [addr [H1 [H2 [H3 H4]]]]]]; exists fn, cf, addr; rewrite reg_set_other; auto].
  - destruct (gpr_eqb dst RDi) eqn:Eq; [discriminate |].
    intro Hr. rewrite reg_set_other; [apply sat_rt_rdi0; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - destruct (gpr_eqb dst RSi) eqn:Eq; [intros; discriminate |].
    intros off Hoff. destruct (sat_rt_rsi0 off Hoff) as [Hsi Hm4].
    split; [rewrite reg_set_other; [exact Hsi | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate] | exact Hm4].
Qed.

(** Unsigned flag-arithmetic lemmas linking [eval_cond] on [flags_cmp] /
    [flags_test] to ordinary integer inequalities. *)
Lemma cmp64_jbe_false : forall x y,
    0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 ->
    eval_cond CBE (flags_cmp S64 x y) = false ->
    y < x.
Proof.
  intros x y Hx Hy Hev.
  unfold eval_cond, flags_cmp in Hev.
  rewrite (wrap64_small x), (wrap64_small y) in Hev by lia.
  apply orb_false_iff in Hev as [Hlt Hze].
  apply Z.ltb_ge in Hlt.
  rewrite wrap64_small in Hze by lia.
  apply Z.eqb_neq in Hze. lia.
Qed.

Lemma cmp64_ja_false : forall x y,
    0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 ->
    eval_cond CA (flags_cmp S64 x y) = false ->
    x <= y.
Proof.
  intros x y Hx Hy Hev.
  unfold eval_cond, flags_cmp in Hev.
  rewrite (wrap64_small x), (wrap64_small y) in Hev by lia.
  apply andb_false_iff in Hev as [Hlt | Hze].
  - apply negb_false_iff in Hlt. apply Z.ltb_lt in Hlt. lia.
  - apply negb_false_iff in Hze. apply Z.eqb_eq in Hze.
    destruct (Z_lt_ge_dec x y); [lia |].
    rewrite wrap64_small in Hze by lia. lia.
Qed.

Lemma test32_bit0_jnz_false : forall x,
    0 <= x < 2 ^ 32 ->
    eval_cond CNE (flags_test S32 x 1) = false ->
    x mod 2 = 0.
Proof.
  intros x Hx Hev.
  unfold eval_cond, flags_test in Hev.
  rewrite (wrap32_small x), (wrap32_small 1) in Hev by zlia.
  replace (Z.land x 1) with (x mod 2) in Hev
    by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; reflexivity).
  apply negb_false_iff in Hev. apply Z.eqb_eq in Hev.
  exact Hev.
Qed.

Lemma cmp32_jae_false : forall x k,
    0 <= x < 2 ^ 32 -> 0 <= k < 2 ^ 32 ->
    eval_cond CAE (flags_cmp S32 x k) = false ->
    x < k.
Proof.
  intros x k Hx Hk Hev.
  unfold eval_cond, flags_cmp in Hev.
  rewrite (wrap32_small x), (wrap32_small k) in Hev by lia.
  apply negb_false_iff in Hev. apply Z.ltb_lt in Hev. exact Hev.
Qed.

(** ## Single-Step Soundness *)

(** Clean statement of single-step soundness and runtime-call preservation. *)
Record rt_step_ok (cfg : sandbox_cfg) (sym : string) (collects : bool)
                  (s s' : sfi_state) (next_fn : string) (next_pc : nat) : Prop := mkrtok {
  rt_next_fn : st_fn s' = next_fn;
  rt_next_pc : st_pc s' = next_pc;
  rt_mapped_eq : st_mapped s' = st_mapped s;
  rt_r14 : st_regs s' R14 = st_regs s R14;
  rt_r15 : st_regs s' R15 = st_regs s R15;
  rt_rsp : st_regs s' RSp = st_regs s RSp;
  rt_r13 : st_regs s' R13 = st_regs s R13;
  rt_rax32 : 0 <= st_regs s' RAx < 2 ^ 32;
  rt_r12_32 : 0 <= st_regs s' R12 < 2 ^ 32;
  rt_regs64 : forall r, 0 <= st_regs s' r < 2 ^ 64;
  rt_mem_isolated : forall a, ~ in_arena cfg a -> ~ in_roots cfg a -> st_mem s' a = st_mem s a
}.

(** Precondition proved at every [StepRtCall] site: the runtime helper
    receives the exact arena base in `%rdi`, an aligned in-bounds shadow
    root pointer in `%rsi` (with 4 bytes of headroom when [col = true]),
    a stack pointer strictly above `cfg_stack_limit`, and 32-bit nursery
    indices in `%r12` and `%r13`. *)
Definition rt_call_pre (cfg : sandbox_cfg) (col : bool) (s : sfi_state) : Prop :=
  st_regs s RDi = cfg_arena_base cfg /\
  cfg_roots_base cfg <= st_regs s RSi /\
  (if col then st_regs s RSi + 4 else st_regs s RSi) <= cfg_roots_limit cfg /\
  st_regs s RSi mod 4 = 0 /\
  cfg_stack_limit cfg < st_regs s RSp /\
  0 <= st_regs s R12 < 2 ^ 32 /\
  0 <= st_regs s R13 < 2 ^ 32.

Lemma sfi_step_sound : forall cfg p s,
    cfg_wf cfg p ->
    sfi_valid p = true ->
    state_inv cfg p s ->
    match sfi_step cfg p s with
    | StepFault => False
    | StepTrap => True
    | StepHalt _ _ => True
    | StepRtCall sym col nfn npc s_call =>
        s_call = s /\
        rt_call_pre cfg col s /\
        (forall s', rt_step_ok cfg sym col s s' nfn npc ->
           state_inv cfg p s' /\
           (forall a, ~ in_sandbox cfg a -> st_mem s' a = st_mem s a))
    | StepOk s' =>
        state_inv cfg p s' /\
        (forall a, ~ in_sandbox cfg a -> st_mem s' a = st_mem s a)
    end.
Proof.
  intros cfg p s Hwf Hval Hinv.
  destruct Hinv as [f a esp erp frames Hff Hpc Hinv_at Hmwf Hsat Hswf].
  rewrite sfi_valid_eq in Hval. apply andb_prop in Hval as [Htbls Hfuncs].
  assert (Hf_in : In f (sp_funcs p)) by (apply find_func_in in Hff; tauto).
  assert (Hf_name : sf_name f = st_fn s) by (apply find_func_in in Hff; tauto).
  assert (Hcf : check_func p f = true).
  { rewrite forallb_forall in Hfuncs. apply Hfuncs. exact Hf_in. }
  destruct (check_func_entry p f Hcf) as [Hhdr _].
  destruct (nth_error (sf_code f) (st_pc s)) as [ins |] eqn:Enth;
    [| apply nth_error_None in Enth; lia].
  destruct (check_func_at p f (st_pc s) ins a Hcf Enth Hinv_at) as [succs [Hci Hsuccs]].
  unfold sfi_step. rewrite Hff, Enth.
  assert (Hfr_hdr : ((sf_frame f =? 0) = true \/ (0 < sf_frame f /\ sf_frame f <= max_frame_bytes /\ sf_frame f mod 16 = 8)) /\
                    0 <= sf_roots f /\ 4 * sf_roots f <= max_root_bytes).
  { unfold func_header_ok in Hhdr.
    repeat (apply andb_prop in Hhdr; destruct Hhdr as [Hhdr ?]).
    apply orb_prop in Hhdr as [Hf0 | Hfn].
    - repeat split; try lia; auto.
    - repeat (apply andb_prop in Hfn; destruct Hfn as [Hfn ?]).
      apply Z.ltb_lt in Hfn. apply Z.leb_le in H3. apply Z.eqb_eq in H2.
      repeat split; try lia; right; auto. }
  destruct frames as [| fr rest] eqn:Efr; [contradiction |].
  assert (Hswf_copy := Hswf).
  cbn [stack_wf] in Hswf_copy.
  destruct Hswf_copy as [Hslot [Hslim [Hsal [Hout [Hstop [Hrb [Hrl [Hr4 [Hrd Hrest]]]]]]]]].
  destruct ins; cbn [check_ins check_ins_with] in Hci.
  - (* IMov32 *)
    destruct (writable_gpr32 dst) eqn:Ew; [| discriminate].
    destruct (check_op32 f a src) eqn:Eop; [| discriminate].
    inversion Hci; subst succs.
    destruct (eval_op32_ok cfg p f esp erp a s (fr :: rest) src Hwf Hhdr Hmwf Hsat Hswf Eop) as [v Hv].
    rewrite Hv.
    destruct (Hsuccs (S (st_pc s)) (abs_write32 a dst) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |]. apply abs_write32_sat; auto.
  - (* ILea32DoubleR12 *)
    destruct (writable_gpr32 dst) eqn:Ew; [| discriminate].
    inversion Hci; subst succs.
    destruct (Hsuccs (S (st_pc s)) (abs_write32 a dst) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |]. apply abs_write32_sat; auto.
  - (* IAlu32 *)
    destruct (writable_gpr32 dst) eqn:Ew; [| discriminate].
    destruct (check_op32 f a src) eqn:Eop; [| discriminate].
    inversion Hci; subst succs.
    destruct (eval_op32_ok cfg p f esp erp a s (fr :: rest) src Hwf Hhdr Hmwf Hsat Hswf Eop) as [v Hv].
    rewrite Hv.
    destruct (Hsuccs (S (st_pc s)) (abs_write32 a dst) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |]. apply abs_write32_sat; auto.
  - (* IImul32Imm *)
    destruct (writable_gpr32 dst) eqn:Ew; [| discriminate].
    inversion Hci; subst succs.
    destruct (Hsuccs (S (st_pc s)) (abs_write32 a dst) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |]. apply abs_write32_sat; auto.
  - (* INeg32 *)
    destruct (writable_gpr32 dst) eqn:Ew; [| discriminate].
    inversion Hci; subst succs.
    destruct (Hsuccs (S (st_pc s)) (abs_write32 a dst) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |]. apply abs_write32_sat; auto.
  - (* ISetccAl *)
    inversion Hci; subst succs.
    destruct (Hsuccs (S (st_pc s)) (abs_clobber64 a RAx) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |]. apply abs_clobber64_sat; try discriminate; auto.
  - (* IMovzblAl *)
    destruct (writable_gpr32 dst) eqn:Ew; [| discriminate].
    inversion Hci; subst succs.
    destruct (Hsuccs (S (st_pc s)) (abs_write32 a dst) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |]. apply abs_write32_sat; auto.
  - (* IStoreStack32 *)
    unfold check_stack_write in Hci.
    destruct (as_rsp_active a && as_rsp_checked a && (0 <=? off) && (off + 4 <=? sf_frame f)) eqn:Esw; [| discriminate].
    inversion Hci; subst succs.
    apply andb_prop in Esw as [Esw Hhi].
    apply andb_prop in Esw as [Esw Hlo].
    apply andb_prop in Esw as [Hact Hchk_b].
    apply Z.leb_le in Hlo, Hhi.
    pose proof (sat_rsp_chk _ _ _ _ _ _ _ Hsat Hchk_b) as Hchk.
    destruct (sf_frame f =? 0) eqn:Ef0; [apply Z.eqb_eq in Ef0; lia |].
    simpl in Hchk.
    rewrite (sat_rsp _ _ _ _ _ _ _ Hsat). rewrite Hact.
    destruct (wf_stack_range _ _ Hwf) as [Hs1 [Hs2 Hs3]].
    rewrite wrap64_small by zlia.
    assert (Hin : forall k, esp - sf_frame f + off <= k < esp - sf_frame f + off + 4 -> in_stack cfg k).
    { intros k Hk. unfold in_stack. zlia. }
    assert (Hm : all_mapped 4%nat (st_mapped s) (esp - sf_frame f + off) = true).
    { apply all_mapped_spec. intros i Hi. apply (mwf_stack_mapped _ _ _ _ Hmwf). apply Hin. lia. }
    rewrite Hm.
    destruct (Hsuccs (S (st_pc s)) a (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split.
    + eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
        cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
      * eapply mem_wf_write_sandbox; eauto. intros k Hk. simpl in Hk. right; right; apply Hin; lia.
      * eapply abs_sub_sat; [exact Hsub |]. destruct_sat Hsat; constructor; simpl; auto.
      * eapply stack_wf_write_below; [simpl; lia | exact Hswf].
    + intros a0 Hnsb. apply write_at_outside.
      destruct (Z_lt_ge_dec a0 (esp - sf_frame f + off)); [left; lia |].
      destruct (Z_lt_ge_dec a0 (esp - sf_frame f + off + 4)); [| right; simpl; lia].
      exfalso. apply Hnsb. right; right; apply Hin; lia.
  - (* IStoreRoot32 *)
    unfold check_root_access in Hci.
    destruct (as_roots_checked a && (as_rp_adj a =? 0) && (0 <=? off) && (off + 4 <=? 4 * sf_roots f)) eqn:Era; [| discriminate].
    inversion Hci; subst succs.
    apply andb_prop in Era as [Era Hhi].
    apply andb_prop in Era as [Era Hlo].
    apply andb_prop in Era as [Hrchk_b Hadj].
    apply Z.eqb_eq in Hadj. apply Z.leb_le in Hlo, Hhi.
    pose proof (sat_roots_chk _ _ _ _ _ _ _ Hsat Hrchk_b) as Hrchk.
    rewrite (sat_r15 _ _ _ _ _ _ _ Hsat). rewrite Hadj, Z.add_0_r.
    destruct (wf_roots_range _ _ Hwf) as [Hr1 [Hr2 Hr3]].
    rewrite wrap64_small by zlia.
    assert (Hin : forall k, erp + off <= k < erp + off + 4 -> in_roots cfg k).
    { intros k Hk. unfold in_roots. lia. }
    assert (Hm : all_mapped 4%nat (st_mapped s) (erp + off) = true).
    { apply all_mapped_spec. intros i Hi. apply (mwf_roots_mapped _ _ _ _ Hmwf). apply Hin. lia. }
    rewrite Hm.
    destruct (Hsuccs (S (st_pc s)) a (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split.
    + eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
        cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
      * eapply mem_wf_write_sandbox; eauto. intros k Hk. simpl in Hk. right; left; apply Hin; lia.
      * eapply abs_sub_sat; [exact Hsub |]. destruct_sat Hsat; constructor; simpl; auto.
      * eapply stack_wf_write_nonstack; [| exact Hswf].
        intros k Hk Hst. simpl in Hk. specialize (Hin k Hk).
        unfold in_roots, in_stack in *. destruct (wf_disj_rs _ _ Hwf); lia.
    + intros a0 Hnsb. apply write_at_outside.
      destruct (Z_lt_ge_dec a0 (erp + off)); [left; lia |].
      destruct (Z_lt_ge_dec a0 (erp + off + 4)); [| right; simpl; lia].
      exfalso. apply Hnsb. right; left; apply Hin; lia.
  - (* IStoreArena32 *)
    unfold check_arena_access in Hci.
    destruct ((0 <=? disp) && (disp <=? 4092) && as_z32 a idx) eqn:Eaa; [| discriminate].
    inversion Hci; subst succs.
    apply andb_prop in Eaa as [Hd Hz]. apply andb_prop in Hd as [Hd0 Hd1].
    apply Z.leb_le in Hd0, Hd1.
    pose proof (sat_z32 _ _ _ _ _ _ _ Hsat idx Hz) as Hidx.
    rewrite (sat_r14 _ _ _ _ _ _ _ Hsat).
    destruct (sfi_arena_in_bounds cfg p (st_regs s idx) disp Hwf Hidx ltac:(lia)) as [Hwr Hin].
    rewrite Hwr.
    assert (Hm : all_mapped 4%nat (st_mapped s) (cfg_arena_base cfg + 2 * st_regs s idx + disp) = true).
    { apply all_mapped_spec. intros i Hi. apply (mwf_arena_mapped _ _ _ _ Hmwf). apply Hin. lia. }
    rewrite Hm.
    destruct (Hsuccs (S (st_pc s)) a (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split.
    + eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
        cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
      * eapply mem_wf_write_sandbox; eauto. intros k Hk. change (Z.of_nat (size_bytes S32)) with 4 in Hk. left; apply Hin; lia.
      * eapply abs_sub_sat; [exact Hsub |]. destruct_sat Hsat; constructor; simpl; auto.
      * eapply stack_wf_write_nonstack; [| exact Hswf].
        intros k Hk Hst. change (Z.of_nat (size_bytes S32)) with 4 in Hk. specialize (Hin k Hk).
        unfold in_arena, in_stack in *. destruct (wf_disj_as _ _ Hwf); zlia.
    + intros a0 Hnsb. apply write_at_outside.
      destruct (Z_lt_ge_dec a0 (cfg_arena_base cfg + 2 * st_regs s idx + disp)); [left; lia |].
      destruct (Z_lt_ge_dec a0 (cfg_arena_base cfg + 2 * st_regs s idx + disp + 4)); [| right; change (Z.of_nat (size_bytes S32)) with 4; lia].
      exfalso. apply Hnsb. left; apply Hin; lia.
  - (* ICmp32 *)
    destruct (check_op32 f a rhs && check_op32 f a lhs) eqn:Eop; [| discriminate].
    apply andb_prop in Eop as [Er El].
    destruct (eval_op32_ok cfg p f esp erp a s (fr :: rest) rhs Hwf Hhdr Hmwf Hsat Hswf Er) as [vr Hvr].
    destruct (eval_op32_ok cfg p f esp erp a s (fr :: rest) lhs Hwf Hhdr Hmwf Hsat Hswf El) as [vl Hvl].
    rewrite Hvr, Hvl.
    inversion Hci; subst succs.
    set (ff := match rhs, lhs with
               | O32Imm k, O32Reg RAx => if as_z32 a RAx && (0 <=? k) && (k <? 2 ^ 32) then FFCmpBound k else FFNone
               | _, _ => FFNone
               end).
    destruct (Hsuccs (S (st_pc s)) (abs_set_flag a ff) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    destruct_sat Hsat; constructor; simpl; auto.
    subst ff. destruct rhs; try exact I. destruct lhs; try exact I. destruct r; try exact I.
    destruct (as_z32 a RAx && (0 <=? k) && (k <? 2 ^ 32)) eqn:Ek; [| exact I].
    apply andb_prop in Ek as [Ek Hkhi].
    apply andb_prop in Ek as [Hzax Hklo].
    apply Z.leb_le in Hklo. apply Z.ltb_lt in Hkhi.
    simpl in Hvr, Hvl. inversion Hvr; inversion Hvl; subst vr vl.
    pose proof (sat_z320 RAx Hzax) as Hax32.
    repeat split; try lia.
    rewrite (wrap32_small (st_regs s RAx)), (wrap32_small k) by lia. reflexivity.
  - (* ITest32 *)
    inversion Hci; subst succs.
    set (ff := match rhs, lhs with
               | IRImm k, IRReg RAx => if (k =? 1) && as_z32 a RAx then FFTestEven else FFNone
               | _, _ => FFNone
               end).
    destruct (Hsuccs (S (st_pc s)) (abs_set_flag a ff) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    destruct_sat Hsat; constructor; simpl; auto.
    subst ff. destruct rhs; try exact I. destruct lhs; try exact I. destruct r; try exact I.
    destruct ((k =? 1) && as_z32 a RAx) eqn:Ek; [| exact I].
    apply andb_prop in Ek as [Hk1 Hz]. apply Z.eqb_eq in Hk1. subst k.
    pose proof (sat_z320 RAx Hz) as Hax32.
    split; [exact Hax32 |]. unfold eval_ir.
    rewrite (wrap32_small (st_regs s RAx)), (wrap32_small 1) by zlia. reflexivity.
  - (* ISubRsp *)
    destruct ((n =? sf_frame f) && (0 <? n) && negb (as_rsp_active a) && (as_rp_adj a =? 0)) eqn:E; [| discriminate].
    inversion Hci; subst succs.
    apply andb_prop in E as [E Hadj].
    apply andb_prop in E as [E Hnact].
    apply andb_prop in E as [Hn_eq Hnpos].
    apply Z.eqb_eq in Hn_eq, Hadj. apply Z.ltb_lt in Hnpos. apply negb_true_iff in Hnact. subst n.
    set (a' := mkabs (z32_set (as_z32 a) RSp false) true false (as_roots_checked a) 0 FFNone
                     (as_rax_roots a) (as_eax_even a) (as_eax_bound a) (as_rbp a) (as_rt_rdi a) (as_rt_rsi a)).
    destruct (Hsuccs (S (st_pc s)) a' (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    destruct (wf_stack_range _ _ Hwf) as [Hs1 [Hs2 Hs3]].
    destruct Hfr_hdr as [[Hf0 | [_ [Hfmax _]]] _]; [apply Z.eqb_eq in Hf0; lia |].
    destruct_sat Hsat; constructor; simpl; auto;
      try (intros; rewrite reg_set_other; [solve [auto | congruence] | discriminate]).
    + intro r. apply reg_set_bounds. exact sat_regs640.
    + rewrite reg_set_same, sat_rsp0, Hnact, Z.sub_0_r. apply wrap64_small. zlia.
    + intros; discriminate.
    + intros r Hr. rewrite z32_set_eq in Hr. destruct (gpr_eqb RSp r) eqn:Eq; [discriminate |].
      rewrite reg_set_other; [apply sat_z320; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - (* IAddRsp *)
    destruct ((n =? sf_frame f) && (0 <? n) && as_rsp_active a && (as_rp_adj a =? 0)) eqn:E; [| discriminate].
    inversion Hci; subst succs.
    apply andb_prop in E as [E Hadj].
    apply andb_prop in E as [E Hact].
    apply andb_prop in E as [Hn_eq Hnpos].
    apply Z.eqb_eq in Hn_eq, Hadj. apply Z.ltb_lt in Hnpos. subst n.
    set (a' := mkabs (z32_set (as_z32 a) RSp false) false (as_rsp_checked a) (as_roots_checked a) 0 FFNone
                     (as_rax_roots a) (as_eax_even a) (as_eax_bound a) (as_rbp a) (as_rt_rdi a) (as_rt_rsi a)).
    destruct (Hsuccs (S (st_pc s)) a' (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    destruct (wf_stack_range _ _ Hwf) as [Hs1 [Hs2 Hs3]].
    destruct Hfr_hdr as [[Hf0 | [_ [Hfmax _]]] _]; [apply Z.eqb_eq in Hf0; lia |].
    destruct_sat Hsat; constructor; simpl; auto;
      try (intros; rewrite reg_set_other; [solve [auto | congruence] | discriminate]).
    + intro r. apply reg_set_bounds. exact sat_regs640.
    + rewrite reg_set_same, sat_rsp0, Hact, Z.sub_0_r.
      replace (esp - sf_frame f + sf_frame f) with esp by lia.
      apply wrap64_small. zlia.
    + intros r Hr. rewrite z32_set_eq in Hr. destruct (gpr_eqb RSp r) eqn:Eq; [discriminate |].
      rewrite reg_set_other; [apply sat_z320; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - (* ICmpStackLimit *)
    destruct (as_rsp_active a) eqn:Eact; [| discriminate].
    inversion Hci; subst succs.
    destruct (Hsuccs (S (st_pc s)) (abs_set_flag a FFStackLim) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    destruct_sat Hsat; constructor; simpl; auto.
  - (* ILeaRoot *)
    destruct ((as_rp_adj a =? 0) && (0 <=? off) && (off <=? 4 * sf_roots f) && (off mod 4 =? 0)) eqn:E; [| discriminate].
    apply andb_prop in E as [E Hmod4].
    apply andb_prop in E as [E Hhi].
    apply andb_prop in E as [Hadj Hlo].
    apply Z.eqb_eq in Hadj, Hmod4. apply Z.leb_le in Hlo, Hhi.
    destruct (wf_roots_range _ _ Hwf) as [Hr1 [Hr2 Hr3]].
    destruct Hfr_hdr as [_ [Hr0 Hrmax]].
    destruct (gpr_eqb dst RAx) eqn:Eax.
    + apply gpr_eqb_eq in Eax. subst dst. inversion Hci; subst succs.
      set (a1 := abs_clobber64 a RAx).
      set (a' := mkabs (as_z32 a1) (as_rsp_active a1) (as_rsp_checked a1) (as_roots_checked a1)
                       0 FFNone (off =? 4 * sf_roots f) false None (as_rbp a1) (as_rt_rdi a1) (as_rt_rsi a1)).
      destruct (Hsuccs (S (st_pc s)) a' (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
      split; [| intros; reflexivity].
      eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
        cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
      eapply abs_sub_sat; [exact Hsub |].
      pose proof (abs_clobber64_sat cfg p f esp erp a s RAx (st_regs s R15 + off) (st_flags s)
                    ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Hsat) as Hc.
      subst a1; unfold_clobber Hc; constructor; simpl; auto; try congruence; try (intros; discriminate).
      intro Hof. apply Z.eqb_eq in Hof. subst off.
      rewrite reg_set_same, (sat_r15 _ _ _ _ _ _ _ Hsat), Hadj, Z.add_0_r.
      apply wrap64_small. zlia.
    + destruct (gpr_eqb dst RSi) eqn:Esi; [| discriminate].
      apply gpr_eqb_eq in Esi. subst dst. inversion Hci; subst succs.
      set (a1 := abs_clobber64 a RSi).
      set (a' := mkabs (as_z32 a1) (as_rsp_active a1) (as_rsp_checked a1) (as_roots_checked a1)
                       0 FFNone (as_rax_roots a1) (as_eax_even a1) (as_eax_bound a1) (as_rbp a1) (as_rt_rdi a1) (Some off)).
      destruct (Hsuccs (S (st_pc s)) a' (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
      split; [| intros; reflexivity].
      eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
        cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
      eapply abs_sub_sat; [exact Hsub |].
      pose proof (abs_clobber64_sat cfg p f esp erp a s RSi (st_regs s R15 + off) (st_flags s)
                    ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Hsat) as Hc.
      subst a1; unfold_clobber Hc; constructor; simpl; auto; try congruence; try (intros; discriminate).
      intros off' Hof. inversion Hof; subst off'.
      split; [rewrite reg_set_same, (sat_r15 _ _ _ _ _ _ _ Hsat), Hadj, Z.add_0_r; apply wrap64_small; zlia
             | exact Hmod4].
  - (* ICmpRootsLimit *)
    destruct (as_rax_roots a && (as_rp_adj a =? 0)) eqn:E; [| discriminate].
    apply andb_prop in E as [Hrr _]. inversion Hci; subst succs.
    destruct (Hsuccs (S (st_pc s)) (abs_set_flag a FFRootsLim) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    destruct_sat Hsat; constructor; simpl; auto.
  - (* IAddR15 *)
    destruct ((as_rp_adj a =? 0) && as_roots_checked a && (0 <? n) && (n <=? 4 * sf_roots f) && (n mod 4 =? 0)) eqn:E; [| discriminate].
    apply andb_prop in E as [E Hmod4].
    apply andb_prop in E as [E Hnle].
    apply andb_prop in E as [E Hnpos].
    apply andb_prop in E as [Hadj Hrchk_b].
    apply Z.eqb_eq in Hadj, Hmod4. apply Z.ltb_lt in Hnpos. apply Z.leb_le in Hnle.
    inversion Hci; subst succs.
    set (a' := mkabs (z32_set (as_z32 a) R15 false) (as_rsp_active a) (as_rsp_checked a) true n FFNone
                     false (as_eax_even a) (as_eax_bound a) (as_rbp a) (as_rt_rdi a) None).
    destruct (Hsuccs (S (st_pc s)) a' (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    destruct (wf_roots_range _ _ Hwf) as [Hr1 [Hr2 Hr3]].
    pose proof (sat_roots_chk _ _ _ _ _ _ _ Hsat Hrchk_b) as Hrchk.
    destruct_sat Hsat; constructor; simpl; auto;
      try (intros; rewrite reg_set_other; [solve [auto | congruence] | discriminate]); try (intros; discriminate).
    + intro r. apply reg_set_bounds. exact sat_regs640.
    + rewrite reg_set_same, sat_r150, Hadj, Z.add_0_r. apply wrap64_small. zlia.
    + intros r Hr. rewrite z32_set_eq in Hr. destruct (gpr_eqb R15 r) eqn:Eq; [discriminate |].
      rewrite reg_set_other; [apply sat_z320; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - (* ISubR15 *)
    destruct ((as_rp_adj a =? n) && (0 <? n)) eqn:E; [| discriminate].
    apply andb_prop in E as [Heq Hpos]. apply Z.eqb_eq in Heq. apply Z.ltb_lt in Hpos.
    inversion Hci; subst succs.
    set (a' := mkabs (z32_set (as_z32 a) R15 false) (as_rsp_active a) (as_rsp_checked a) (as_roots_checked a) 0 FFNone
                     false (as_eax_even a) (as_eax_bound a) (as_rbp a) (as_rt_rdi a) None).
    destruct (Hsuccs (S (st_pc s)) a' (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    destruct (wf_roots_range _ _ Hwf) as [Hr1 [Hr2 Hr3]].
    destruct_sat Hsat; constructor; simpl; auto;
      try (intros; rewrite reg_set_other; [solve [auto | congruence] | discriminate]); try (intros; discriminate).
    + intro r. apply reg_set_bounds. exact sat_regs640.
    + rewrite reg_set_same, sat_r150, Heq, Z.add_0_r.
      replace (erp + n - n) with erp by lia. apply wrap64_small. zlia.
    + intros r Hr. rewrite z32_set_eq in Hr. destruct (gpr_eqb R15 r) eqn:Eq; [discriminate |].
      rewrite reg_set_other; [apply sat_z320; exact Hr | intro H; subst; rewrite gpr_eqb_refl in Eq; discriminate].
  - (* IMovR14Rdi *)
    inversion Hci; subst succs.
    set (a1 := abs_clobber64 a RDi).
    set (a' := mkabs (as_z32 a1) (as_rsp_active a1) (as_rsp_checked a1) (as_roots_checked a1)
                     (as_rp_adj a1) FFNone (as_rax_roots a1) (as_eax_even a1) (as_eax_bound a1)
                     (as_rbp a1) true (as_rt_rsi a1)).
    destruct (Hsuccs (S (st_pc s)) a' (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    pose proof (abs_clobber64_sat cfg p f esp erp a s RDi (st_regs s R14) (st_flags s)
                  ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Hsat) as Hc.
    destruct (wf_arena_range _ _ Hwf) as [Ha0 Ha1].
    subst a1; unfold_clobber Hc; constructor; simpl; auto; try (intros; discriminate).
    intro. rewrite reg_set_same, (sat_r14 _ _ _ _ _ _ _ Hsat). apply wrap64_small. zlia.
  - (* IMovR15Rsi *)
    destruct (as_rp_adj a =? 0) eqn:E0; [| discriminate].
    apply Z.eqb_eq in E0. inversion Hci; subst succs.
    set (a1 := abs_clobber64 a RSi).
    set (a' := mkabs (as_z32 a1) (as_rsp_active a1) (as_rsp_checked a1) (as_roots_checked a1)
                     0 FFNone (as_rax_roots a1) (as_eax_even a1) (as_eax_bound a1)
                     (as_rbp a1) (as_rt_rdi a1) (Some 0)).
    destruct (Hsuccs (S (st_pc s)) a' (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    pose proof (abs_clobber64_sat cfg p f esp erp a s RSi (st_regs s R15) (st_flags s)
                  ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Hsat) as Hc.
    destruct (wf_roots_range _ _ Hwf) as [Hr1 [Hr2 Hr3]].
    subst a1; unfold_clobber Hc; constructor; simpl; auto; try congruence; try (intros; discriminate).
    intros off Hof. inversion Hof; subst off.
    split; [rewrite reg_set_same, (sat_r15 _ _ _ _ _ _ _ Hsat), E0, Z.add_0_r; apply wrap64_small; zlia
           | reflexivity].
  - (* ILeaTable *)
    destruct (find_table p tbl) as [t |] eqn:Eft; [cbn [option_map] in Hci | cbn [option_map] in Hci; discriminate].
    inversion Hci; subst succs.
    destruct (find_table_in _ _ _ Eft) as [Ht_in Ht_nm].
    destruct (wf_tables_present _ _ Hwf t Ht_in) as [base [Htb [Hb0 [Hb1 _]]]].
    rewrite Ht_nm in Htb. rewrite Htb.
    set (a1 := abs_clobber64 a RBp).
    set (a' := mkabs (as_z32 a1) (as_rsp_active a1) (as_rsp_checked a1) (as_roots_checked a1)
                     (as_rp_adj a1) FFNone (as_rax_roots a1) (as_eax_even a1) (as_eax_bound a1)
                     (RbpTable tbl) (as_rt_rdi a1) (as_rt_rsi a1)).
    destruct (Hsuccs (S (st_pc s)) a' (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    pose proof (abs_clobber64_sat cfg p f esp erp a s RBp base (st_flags s)
                  ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Hsat) as Hc.
    subst a1; unfold_clobber Hc; constructor; simpl; auto; try (intros; discriminate).
    exists t, base. repeat split; auto.
    rewrite reg_set_same. apply wrap64_small. zlia.
  - (* ILoadTableInd *)
    destruct (as_rbp a) eqn:Erbp; try discriminate.
    destruct (as_eax_bound a) as [bnd |] eqn:Ebnd; [| discriminate].
    destruct (find_table p tbl) as [t |] eqn:Eft; [cbn [option_map] in Hci | cbn [option_map] in Hci; discriminate].
    destruct (as_z32 a RAx && as_eax_even a && (bnd <=? 2 * Z.of_nat (length (st_entries t)))) eqn:E; [| discriminate].
    inversion Hci; subst succs.
    apply andb_prop in E as [E Hbnd_le].
    apply andb_prop in E as [Hzax Heven_b].
    apply Z.leb_le in Hbnd_le.
    pose proof (sat_rbp _ _ _ _ _ _ _ Hsat) as Hrbp. rewrite Erbp in Hrbp.
    destruct Hrbp as [t' [base [Hft' [Htb Hregbp]]]].
    rewrite Eft in Hft'. inversion Hft'; subst t'.
    pose proof (sat_z32 _ _ _ _ _ _ _ Hsat RAx Hzax) as Hrax32.
    pose proof (sat_eax_even _ _ _ _ _ _ _ Hsat Heven_b) as Heven.
    pose proof (sat_eax_bound _ _ _ _ _ _ _ Hsat bnd Ebnd) as Hltbnd.
    set (k := Z.to_nat (st_regs s RAx / 2)).
    assert (Hk_eq : st_regs s RAx = 2 * Z.of_nat k).
    { subst k. rewrite Z2Nat.id by (apply Z.div_pos; lia).
      pose proof (Z.div_mod (st_regs s RAx) 2 ltac:(lia)). lia. }
    assert (Hk_lt : (k < length (st_entries t))%nat) by lia.
    destruct (find_table_in _ _ _ Eft) as [Ht_in Ht_nm].
    rewrite <- Ht_nm in Htb.
    destruct (wf_tables_present _ _ Hwf t Ht_in) as [base' [Htb' [Hb0 [Hb1 _]]]].
    rewrite Htb in Htb'. inversion Htb'; subst base'.
    destruct (mwf_tables _ _ _ _ Hmwf t base Ht_in Htb k Hk_lt)
      as [Hmap [fn [cf [addr [Hnth [Hff_cf [Har_cf [Hca_cf Hrd_cf]]]]]]]].
    rewrite Hregbp.
    replace (base + 4 * st_regs s RAx) with (base + 8 * Z.of_nat k) by lia.
    rewrite wrap64_small by zlia. rewrite Hmap, Hrd_cf.
    set (a1 := abs_clobber64 a RBp).
    set (a' := mkabs (as_z32 a1) (as_rsp_active a1) (as_rsp_checked a1) (as_roots_checked a1)
                     (as_rp_adj a1) FFNone (as_rax_roots a1) (as_eax_even a1) (as_eax_bound a1)
                     (RbpCode (st_arity t)) (as_rt_rdi a1) (as_rt_rsi a1)).
    destruct (Hsuccs (S (st_pc s)) a' (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |].
    pose proof (abs_clobber64_sat cfg p f esp erp a s RBp addr (st_flags s)
                  ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Hsat) as Hc.
    subst a1; unfold_clobber Hc; constructor; simpl; auto; try (intros; discriminate).
    exists fn, cf, addr. repeat split; auto.
    rewrite reg_set_same. apply wrap64_small.
    pose proof (wf_code_range _ _ Hwf _ _ Hca_cf). zlia.
  - (* IJmp *)
    destruct tgt as [pc' |]; [| exact I].
    destruct ((as_rp_adj a =? 0) && (pc' <? length (sf_code f))%nat) eqn:E; [| discriminate].
    inversion Hci; subst succs.
    destruct (Hsuccs pc' a (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    eapply abs_sub_sat; [exact Hsub |]. destruct_sat Hsat; constructor; simpl; auto.
  - (* IJcc *)
    destruct tgt as [pc' |].
    + destruct ((as_rp_adj a =? 0) && (pc' <? length (sf_code f))%nat) eqn:E; [| discriminate].
      inversion Hci; subst succs.
      destruct (eval_cond cc (st_flags s)).
      * destruct (Hsuccs pc' (abs_set_flag a FFNone) (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
        split; [| intros; reflexivity].
        eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
          cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
        eapply abs_sub_sat; [exact Hsub |]. destruct_sat Hsat; constructor; simpl; auto.
      * destruct (Hsuccs (S (st_pc s)) (abs_set_flag a FFNone) (or_intror (or_introl eq_refl))) as [Hlt [ta [Hta Hsub]]].
        split; [| intros; reflexivity].
        eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
          cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
        eapply abs_sub_sat; [exact Hsub |]. destruct_sat Hsat; constructor; simpl; auto.
    + inversion Hci; subst succs.
      destruct (eval_cond cc (st_flags s)) eqn:Eev; [exact I |].
      set (a_fall := match cc, as_flag a with
        | CBE, FFStackLim =>
            mkabs (as_z32 a) (as_rsp_active a) true (as_roots_checked a) (as_rp_adj a) FFNone
                  (as_rax_roots a) (as_eax_even a) (as_eax_bound a) (as_rbp a) (as_rt_rdi a) (as_rt_rsi a)
        | CA, FFRootsLim =>
            mkabs (as_z32 a) (as_rsp_active a) (as_rsp_checked a) true (as_rp_adj a) FFNone
                  (as_rax_roots a) (as_eax_even a) (as_eax_bound a) (as_rbp a) (as_rt_rdi a) (as_rt_rsi a)
        | CNE, FFTestEven =>
            mkabs (as_z32 a) (as_rsp_active a) (as_rsp_checked a) (as_roots_checked a) (as_rp_adj a) FFNone
                  (as_rax_roots a) true (as_eax_bound a) (as_rbp a) (as_rt_rdi a) (as_rt_rsi a)
        | CAE, FFCmpBound k =>
            mkabs (as_z32 a) (as_rsp_active a) (as_rsp_checked a) (as_roots_checked a) (as_rp_adj a) FFNone
                  (as_rax_roots a) (as_eax_even a) (Some k) (as_rbp a) (as_rt_rdi a) (as_rt_rsi a)
        | _, _ => abs_set_flag a FFNone
        end).
      destruct (Hsuccs (S (st_pc s)) a_fall (or_introl eq_refl)) as [Hlt [ta [Hta Hsub]]].
      split; [| intros; reflexivity].
      eapply mksinv with (si_func := f) (si_abs := ta) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
        cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
      eapply abs_sub_sat; [exact Hsub |].
      destruct_sat Hsat; subst a_fall.
      destruct cc, (as_flag a) as [| | | | k] eqn:Efl; try (constructor; simpl; auto; fail).
      * (* CNE, FFTestEven *)
        destruct sat_flag0 as [Hax Hfl]. rewrite Hfl in Eev.
        pose proof (test32_bit0_jnz_false (st_regs s RAx) Hax Eev).
        constructor; simpl; auto.
      * (* CBE, FFStackLim *)
        destruct sat_flag0 as [Hact Hfl]. rewrite Hfl in Eev.
        destruct (wf_stack_range _ _ Hwf) as [Hs1 [Hs2 Hs3]].
        pose proof (cmp64_jbe_false (st_regs s RSp) (cfg_stack_limit cfg) (sat_regs640 RSp) ltac:(zlia) Eev) as Hgt.
        rewrite sat_rsp0, Hact in Hgt.
        constructor; simpl; auto.
        destruct (sf_frame f =? 0); auto.
      * (* CA, FFRootsLim *)
        destruct sat_flag0 as [Hax Hfl]. rewrite Hfl in Eev.
        destruct (wf_roots_range _ _ Hwf) as [Hr1 [Hr2 Hr3]].
        pose proof (cmp64_ja_false (st_regs s RAx) (cfg_roots_limit cfg) (sat_regs640 RAx) ltac:(zlia) Eev) as Hle.
        rewrite Hax in Hle.
        constructor; simpl; auto.
      * (* CAE, FFCmpBound k *)
        destruct sat_flag0 as [Hk [Hax Hfl]]. rewrite Hfl in Eev.
        pose proof (cmp32_jae_false (st_regs s RAx) k Hax Hk Eev).
        constructor; simpl; auto.
        intros bnd Hbnd. inversion Hbnd; subst; exact H.
  - (* ITailDirect *)
    destruct (find_func p fn) as [cf |] eqn:Ecf; [| discriminate].
    destruct (negb (as_rsp_active a) && (as_rp_adj a =? 0) && (sf_arity cf <=? 6)%nat &&
              check_arg_z32 (sf_arity cf) 0%nat (as_z32 a) && as_z32 a R12 && as_z32 a R13) eqn:Et; [| discriminate].
    apply andb_prop in Et as [Et Hz13].
    apply andb_prop in Et as [Et Hz12].
    apply andb_prop in Et as [Et Hzargs].
    apply andb_prop in Et as [Et Har6].
    apply andb_prop in Et as [Hnact Hadj].
    apply negb_true_iff in Hnact. apply Z.eqb_eq in Hadj. apply Nat.leb_le in Har6.
    assert (Hcf_in : In cf (sp_funcs p)) by (apply find_func_in in Ecf; tauto).
    assert (Hcf_ok : check_func p cf = true) by (rewrite forallb_forall in Hfuncs; auto).
    destruct (check_func_entry p cf Hcf_ok) as [Hcf_hdr [a0 [Ha0 Hsub0]]].
    assert (Hcf_len : (0 < length (sf_code cf))%nat).
    { unfold func_header_ok in Hcf_hdr. apply andb_prop in Hcf_hdr as [_ Hlen]. apply Z.ltb_lt in Hlen. lia. }
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := cf) (si_abs := a0) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    + eapply abs_sub_sat; [exact Hsub0 |].
      destruct_sat Hsat; constructor; simpl; auto; try (intros; discriminate); try exact I.
      * rewrite sat_rsp0, Hnact, Z.sub_0_r. reflexivity.
      * intro Hf0. rewrite Hf0. exact I.
      * rewrite sat_r150, Hadj, Z.add_0_r. reflexivity.
      * intro Hr0. apply Z.eqb_eq in Hr0. rewrite Hr0. lia.
      * intros r Hr. apply sat_z320. eapply z32_entry_sound; [exact Hzargs | | exact Hr].
        intros q Hq. repeat rewrite z32_set_eq in Hq. unfold z32_none in Hq.
        destruct (gpr_eqb R13 q) eqn:E13; [apply gpr_eqb_eq in E13; subst; exact Hz13 |].
        destruct (gpr_eqb R12 q) eqn:E12; [apply gpr_eqb_eq in E12; subst; exact Hz12 | discriminate].
    + cbn [stack_wf]. do 9 (split; [try assumption; try reflexivity; try zlia |]). exact Hrest.
  - (* ITailInd *)
    destruct (as_rbp a) eqn:Erbp; try discriminate.
    destruct (negb (as_rsp_active a) && (as_rp_adj a =? 0) && (ar <=? 6)%nat &&
              check_arg_z32 ar 0%nat (as_z32 a) && as_z32 a R12 && as_z32 a R13) eqn:Et; [| discriminate].
    apply andb_prop in Et as [Et Hz13].
    apply andb_prop in Et as [Et Hz12].
    apply andb_prop in Et as [Et Hzargs].
    apply andb_prop in Et as [Et Har6].
    apply andb_prop in Et as [Hnact Hadj].
    apply negb_true_iff in Hnact. apply Z.eqb_eq in Hadj. apply Nat.leb_le in Har6.
    pose proof (sat_rbp _ _ _ _ _ _ _ Hsat) as Hrbp. rewrite Erbp in Hrbp.
    destruct Hrbp as [fn [cf [addr [Ecf [Har_cf [Hca Hregbp]]]]]].
    destruct (find_func_in _ _ _ Ecf) as [Hcf_in Hcf_nm].
    rewrite Hregbp. rewrite <- Hcf_nm in Hca.
    rewrite (resolve_code_addr_ok cfg p cf addr Hwf Hcf_in Hca).
    rewrite Hcf_nm.
    assert (Hcf_ok : check_func p cf = true) by (rewrite forallb_forall in Hfuncs; auto).
    destruct (check_func_entry p cf Hcf_ok) as [Hcf_hdr [a0 [Ha0 Hsub0]]].
    assert (Hcf_len : (0 < length (sf_code cf))%nat).
    { unfold func_header_ok in Hcf_hdr. apply andb_prop in Hcf_hdr as [_ Hlen]. apply Z.ltb_lt in Hlen. lia. }
    split; [| intros; reflexivity].
    eapply mksinv with (si_func := cf) (si_abs := a0) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
      cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
    + eapply abs_sub_sat; [exact Hsub0 |].
      destruct_sat Hsat; constructor; simpl; auto; try (intros; discriminate); try exact I.
      * rewrite sat_rsp0, Hnact, Z.sub_0_r. reflexivity.
      * intro Hf0. rewrite Hf0. exact I.
      * rewrite sat_r150, Hadj, Z.add_0_r. reflexivity.
      * intro Hr0. apply Z.eqb_eq in Hr0. rewrite Hr0. lia.
      * intros r Hr. apply sat_z320. rewrite Har_cf in Hr.
        eapply z32_entry_sound; [exact Hzargs | | exact Hr].
        intros q Hq. repeat rewrite z32_set_eq in Hq. unfold z32_none in Hq.
        destruct (gpr_eqb R13 q) eqn:E13; [apply gpr_eqb_eq in E13; subst; exact Hz13 |].
        destruct (gpr_eqb R12 q) eqn:E12; [apply gpr_eqb_eq in E12; subst; exact Hz12 | discriminate].
    + cbn [stack_wf]. do 9 (split; [try assumption; try reflexivity; try (rewrite Har_cf; zlia) |]). exact Hrest.
  - (* ICallDirect *)
    destruct (find_func p fn) as [cf |] eqn:Ecf; [| discriminate].
    destruct ((0 <? sf_frame f) && as_rsp_active a && as_rsp_checked a && (0 <=? as_rp_adj a) && (as_rp_adj a <=? 4 * sf_roots f) &&
              (as_rp_adj a mod 4 =? 0) &&
              implb (0 <? as_rp_adj a) (as_roots_checked a) && (incoming_stack_bytes (sf_arity cf) <=? sf_frame f) &&
              check_arg_z32 (sf_arity cf) 0%nat (as_z32 a) && as_z32 a R12 && as_z32 a R13) eqn:Ec; [| discriminate].
    inversion Hci; subst succs.
    apply andb_prop in Ec as [Ec Hz13].
    apply andb_prop in Ec as [Ec Hz12].
    apply andb_prop in Ec as [Ec Hzargs].
    apply andb_prop in Ec as [Ec Hinc_le].
    apply andb_prop in Ec as [Ec Hrchk_imp].
    apply andb_prop in Ec as [Ec Hadj_mod4].
    apply andb_prop in Ec as [Ec Hadj_hi].
    apply andb_prop in Ec as [Ec Hadj_lo].
    apply andb_prop in Ec as [Ec Hchk_b].
    apply andb_prop in Ec as [Hfpos_b Hact].
    apply Z.ltb_lt in Hfpos_b. apply Z.leb_le in Hadj_lo, Hadj_hi, Hinc_le. apply Z.eqb_eq in Hadj_mod4.
    destruct (Hsuccs (S (st_pc s)) (abs_after_call a) (or_introl eq_refl)) as [Hlt_ret [ta_ret [Hta_ret Hsub_ret]]].
    assert (Hcf_in : In cf (sp_funcs p)) by (apply find_func_in in Ecf; tauto).
    assert (Hcf_ok : check_func p cf = true) by (rewrite forallb_forall in Hfuncs; auto).
    destruct (check_func_entry p cf Hcf_ok) as [Hcf_hdr [a0 [Ha0 Hsub0]]].
    assert (Hcf_len : (0 < length (sf_code cf))%nat).
    { unfold func_header_ok in Hcf_hdr. apply andb_prop in Hcf_hdr as [_ Hlen]. apply Z.ltb_lt in Hlen. lia. }
    pose proof (sat_rsp_chk _ _ _ _ _ _ _ Hsat Hchk_b) as Hchk.
    destruct Hfr_hdr as [[Hf0 | [Hfpos [Hfmax Hfmod]]] [Hr0 Hrmax]]; [apply Z.eqb_eq in Hf0; lia |].
    destruct (sf_frame f =? 0) eqn:Ef0; [apply Z.eqb_eq in Ef0; lia |].
    simpl in Hchk.
    destruct (wf_stack_range _ _ Hwf) as [Hs1 [Hs2 Hs3]].
    destruct (wf_stack_align _ _ Hwf) as [Hal1 Hal2].
    assert (Hsp_mod : (esp - sf_frame f) mod 8 = 0).
    { assert (Hfm8 : sf_frame f mod 8 = 0).
      { pose proof (Z.div_mod (sf_frame f) 16 ltac:(lia)) as Hdm.
        rewrite Hfmod in Hdm.
        replace (sf_frame f) with ((2 * (sf_frame f / 16) + 1) * 8) by lia.
        apply Z.mod_mul. lia. }
      rewrite Zminus_mod, Hsal, Hfm8. reflexivity. }
    assert (Hnew_ge : cfg_stack_limit cfg <= esp - sf_frame f - 8).
    { pose proof (Z.div_mod (esp - sf_frame f) 8 ltac:(lia)) as Hdm1.
      pose proof (Z.div_mod (cfg_stack_limit cfg) 8 ltac:(lia)) as Hdm2.
      rewrite Hsp_mod in Hdm1. rewrite Hal1 in Hdm2. lia. }
    rewrite (sat_rsp _ _ _ _ _ _ _ Hsat), Hact.
    set (new_sp := esp - sf_frame f - 8).
    rewrite wrap64_small by zlia.
    assert (Hin : forall k, new_sp <= k < new_sp + 8 -> in_stack cfg k) by (intros k Hk; unfold in_stack; zlia).
    assert (Hm : all_mapped 8%nat (st_mapped s) new_sp = true).
    { apply all_mapped_spec. intros i Hi. apply (mwf_stack_mapped _ _ _ _ Hmwf). apply Hin. lia. }
    rewrite Hm.
    assert (Hnew_rp_le : erp + as_rp_adj a <= cfg_roots_limit cfg).
    { destruct (0 <? as_rp_adj a) eqn:Epos.
      - simpl in Hrchk_imp. pose proof (sat_roots_chk _ _ _ _ _ _ _ Hsat Hrchk_imp). lia.
      - apply Z.ltb_ge in Epos. lia. }
    assert (Hnew_rp_mod : (erp + as_rp_adj a) mod 4 = 0).
    { rewrite Zplus_mod, Hr4, Hadj_mod4. reflexivity. }
    set (new_fr := mkcf new_sp (Some (st_fn s, S (st_pc s))) esp erp (sf_frame f) (as_roots_checked a) (as_rp_adj a) a).
    split.
    + eapply mksinv with (si_func := cf) (si_abs := a0)
                         (si_entry_sp := new_sp) (si_entry_rp := erp + as_rp_adj a)
                         (si_frames := new_fr :: fr :: rest); cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
      * eapply mem_wf_write_sandbox; eauto. intros k Hk. simpl in Hk. right; right; apply Hin; lia.
      * eapply abs_sub_sat; [exact Hsub0 |].
        destruct_sat Hsat; constructor; cbn_abs; auto; try (intros; discriminate); try exact I.
        -- intro r. apply reg_set_bounds. exact sat_regs640.
        -- rewrite reg_set_same, Z.sub_0_r. apply wrap64_small. zlia.
        -- intro Hf0. rewrite Hf0. exact I.
        -- rewrite reg_set_other; [rewrite sat_r150; lia | discriminate].
        -- intro Hr_z. apply Z.eqb_eq in Hr_z. rewrite Hr_z. lia.
        -- intros r Hr.
           assert (Hne_sp : r <> RSp) by (intro Hre; subst r; rewrite z32_entry_ne_rsp in Hr; discriminate).
           rewrite reg_set_other; [| auto].
           apply sat_z320. eapply z32_entry_sound; [exact Hzargs | | exact Hr].
           intros q Hq. repeat rewrite z32_set_eq in Hq. unfold z32_none in Hq.
           destruct (gpr_eqb R13 q) eqn:E13; [apply gpr_eqb_eq in E13; subst; exact Hz13 |].
           destruct (gpr_eqb R12 q) eqn:E12; [apply gpr_eqb_eq in E12; subst; exact Hz12 | discriminate].
      * eapply stack_wf_push;
          [exact Hnew_ge
          | unfold new_sp; rewrite Zminus_mod, Hsp_mod; reflexivity
          | exact Hinc_le
          | unfold new_sp; zlia
          | lia
          | exact Hnew_rp_le
          | exact Hnew_rp_mod
          | exact Hff
          | exact Hlt_ret
          | exact Hta_ret
          | exact Hsub_ret
          | exact Hact
          | exact Hchk_b
          | exact Hfpos
          | reflexivity
          | unfold new_sp; lia
          | reflexivity
          | apply (sat_roots_chk _ _ _ _ _ _ _ Hsat)
          | reflexivity
          | apply (wf_ret_enc_range _ _ Hwf); destruct (find_func_in _ _ _ Hff) as [Hfi Hfn]; exists f; repeat split; [exact Hfi | exact Hfn | exact Hlt_ret]
          | exact Hswf].
    + intros a1 Hnsb. apply write_at_outside.
      destruct (Z_lt_ge_dec a1 new_sp); [left; lia |].
      destruct (Z_lt_ge_dec a1 (new_sp + 8)); [| right; simpl; lia].
      exfalso. apply Hnsb. right; right; apply Hin; lia.
  - (* ICallRt *)
    destruct (find_rt p sym) as [rte |] eqn:Ert; [| discriminate].
    destruct (as_rt_rsi a) as [off |] eqn:Ersi; [| discriminate].
    cbv zeta in Hci.
    destruct ((0 <? sf_frame f) && as_rsp_active a && as_rsp_checked a && (as_rp_adj a =? 0) && as_rt_rdi a &&
              (0 <=? off) && ((if rt_collects rte then off + 4 else off) <=? 4 * sf_roots f) &&
              implb (0 <? (if rt_collects rte then off + 4 else off)) (as_roots_checked a) &&
              as_z32 a R12 && as_z32 a R13) eqn:Ec; [| discriminate].
    inversion Hci; subst succs.
    apply andb_prop in Ec as [Ec Hz13].
    apply andb_prop in Ec as [Ec Hz12].
    apply andb_prop in Ec as [Ec Hrchk_imp].
    apply andb_prop in Ec as [Ec Hneed_le].
    apply andb_prop in Ec as [Ec Hoff_lo].
    apply andb_prop in Ec as [Ec Hrdi_b].
    apply andb_prop in Ec as [Ec Hadj0].
    apply andb_prop in Ec as [Ec Hrsp_chk_b].
    apply andb_prop in Ec as [Hfpos_b Hrsp_act].
    apply Z.ltb_lt in Hfpos_b. apply Z.leb_le in Hoff_lo, Hneed_le.
    destruct (Hsuccs (S (st_pc s)) (abs_after_call a) (or_introl eq_refl)) as [Hlt_ret [ta_ret [Hta_ret Hsub_ret]]].
    split; [reflexivity |].
    split.
    { unfold rt_call_pre.
      destruct (sat_rt_rsi _ _ _ _ _ _ _ Hsat off Ersi) as [Hsi_eq Hoff_m4].
      pose proof (sat_rt_rdi _ _ _ _ _ _ _ Hsat Hrdi_b) as Hdi_eq.
      pose proof (sat_rsp _ _ _ _ _ _ _ Hsat) as Hsp_eq. rewrite Hrsp_act in Hsp_eq.
      pose proof (sat_rsp_chk _ _ _ _ _ _ _ Hsat Hrsp_chk_b) as Hsp_lim.
      destruct (sf_frame f =? 0) eqn:Ef0; [apply Z.eqb_eq in Ef0; lia |].
      repeat split.
      - exact Hdi_eq.
      - lia.
      - destruct (rt_collects rte) eqn:Ecol.
        + assert (Hneed_pos : (0 <? off + 4) = true) by (apply Z.ltb_lt; lia).
          rewrite Hneed_pos in Hrchk_imp. simpl in Hrchk_imp.
          pose proof (sat_roots_chk _ _ _ _ _ _ _ Hsat Hrchk_imp) as Hrc. lia.
        + destruct (0 <? off) eqn:Epos.
          * simpl in Hrchk_imp.
            pose proof (sat_roots_chk _ _ _ _ _ _ _ Hsat Hrchk_imp) as Hrc. lia.
          * apply Z.ltb_ge in Epos. lia.
      - rewrite Hsi_eq, Zplus_mod, Hr4, Hoff_m4. reflexivity.
      - lia.
      - apply (proj1 (sat_z32 _ _ _ _ _ _ _ Hsat R12 Hz12)).
      - apply (proj2 (sat_z32 _ _ _ _ _ _ _ Hsat R12 Hz12)).
      - apply (proj1 (sat_z32 _ _ _ _ _ _ _ Hsat R13 Hz13)).
      - apply (proj2 (sat_z32 _ _ _ _ _ _ _ Hsat R13 Hz13)). }
    intros s' Hrt. destruct_rt Hrt.
    split.
    + eapply mksinv with (si_func := f) (si_abs := ta_ret) (si_entry_sp := esp) (si_entry_rp := erp) (si_frames := fr :: rest);
        cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
      * rewrite rt_next_fn0. exact Hff.
      * rewrite rt_next_pc0. exact Hlt_ret.
      * rewrite rt_next_pc0. exact Hta_ret.
      * destruct_mwf Hmwf. constructor; try (rewrite rt_mapped_eq0; auto).
        intros t base Ht Htb k Hk.
        destruct (mwf_tables0 t base Ht Htb k Hk) as [Hm [fn [cf [addr [Hnth [Hffc [Har [Hca Hrd_t]]]]]]]].
        split; [exact Hm |].
        exists fn, cf, addr. repeat split; auto.
        rewrite <- Hrd_t. apply read_at_agree. intros i Hi.
        destruct (wf_tables_present _ _ Hwf t Ht) as [base' [Htb' [_ [_ Hdisj]]]].
        rewrite Htb in Htb'. inversion Htb'; subst base'.
        apply rt_mem_isolated0; intro Hx; apply (Hdisj (base + 8 * Z.of_nat k + i)); simpl in Hi; try lia;
          unfold in_sandbox; auto.
      * eapply abs_sub_sat; [exact Hsub_ret |].
        destruct_sat Hsat; constructor; cbn_abs; auto; try (intros; discriminate); try exact I.
        -- rewrite rt_r140; exact sat_r140.
        -- rewrite rt_rsp0; exact sat_rsp0.
        -- rewrite rt_r150; exact sat_r150.
        -- intros r Hr. unfold z32_ret in Hr. repeat rewrite z32_set_eq in Hr. unfold z32_none in Hr.
           destruct (gpr_eqb R13 r) eqn:E13; [apply gpr_eqb_eq in E13; subst; rewrite rt_r130; apply sat_z320; exact Hz13 |].
           destruct (gpr_eqb R12 r) eqn:E12; [apply gpr_eqb_eq in E12; subst; exact rt_r12_320 |].
           destruct (gpr_eqb RAx r) eqn:Eax; [apply gpr_eqb_eq in Eax; subst; exact rt_rax320 | discriminate].
      * assert (Hst_eq : forall a0, in_stack cfg a0 -> st_mem s' a0 = st_mem s a0).
        { intros a0 Hst0. apply rt_mem_isolated0.
          - intro Hx; unfold in_arena, in_stack in *; destruct (wf_disj_as _ _ Hwf); zlia.
          - intro Hx; unfold in_roots, in_stack in *; destruct (wf_disj_rs _ _ Hwf); zlia. }
        clear -Hswf Hst_eq.
        set (fs := fr :: rest) in *. clearbody fs.
        revert Hswf. revert esp erp. generalize (sf_arity f). induction fs as [| fr0 rs IH]; intros ar esp0 erp0 Hsw; [contradiction |].
        cbn [stack_wf] in Hsw. destruct Hsw as [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 H10]]]]]]]]].
        assert (Hout0 : 0 <= cf_caller_out fr0) by (unfold incoming_stack_bytes in H4; lia).
        change (cf_ret_slot fr0 = esp0 /\
                cfg_stack_limit cfg <= esp0 /\
                esp0 mod 8 = 0 /\
                incoming_stack_bytes ar <= cf_caller_out fr0 /\
                esp0 + 8 + cf_caller_out fr0 <= cfg_stack_top cfg /\
                cfg_roots_base cfg <= erp0 /\
                erp0 <= cfg_roots_limit cfg /\
                erp0 mod 4 = 0 /\
                read_at S64 (st_mem s') esp0 = cfg_ret_code cfg (cf_ret_loc fr0) /\
                match cf_ret_loc fr0, rs with
                | None, [] => True
                | Some (cfn, cpc), _ :: _ =>
                    exists cf a_ret,
                      find_func p cfn = Some cf /\
                      (cpc < length (sf_code cf))%nat /\
                      ZMap.find (Z.of_nat cpc) (infer_func p cf) = Some a_ret /\
                      abs_sub (abs_after_call (cf_caller_abs fr0)) a_ret = true /\
                      as_rsp_active (cf_caller_abs fr0) = true /\
                      as_rsp_checked (cf_caller_abs fr0) = true /\
                      0 < sf_frame cf /\
                      cf_caller_out fr0 = sf_frame cf /\
                      esp0 + 8 = cf_caller_sp fr0 - sf_frame cf /\
                      erp0 = cf_caller_rp fr0 + as_rp_adj (cf_caller_abs fr0) /\
                      (as_roots_checked (cf_caller_abs fr0) = true ->
                         cf_caller_rp fr0 + 4 * sf_roots cf <= cfg_roots_limit cfg) /\
                      stack_wf cfg p (st_mem s') (cf_caller_sp fr0) (cf_caller_rp fr0) (sf_arity cf) rs
                | _, _ => False
                end).
        do 8 (split; [assumption |]). split.
        -- rewrite <- H9. apply read_at_agree. intros i Hi. apply Hst_eq. unfold in_stack. simpl in Hi. lia.
        -- destruct (cf_ret_loc fr0) as [[cfn cpc] |]; destruct rs as [| fr1 rs1]; try contradiction; auto.
           destruct H10 as [cf [ar0 [A1 [A2 [A3 [A4 [A5 [A6 [A7 [A8 [A9 [A10 [A11 A12]]]]]]]]]]]]].
           exists cf, ar0. do 11 (split; [assumption |]).
           eapply IH; exact A12.
    + intros a0 Hnsb. apply rt_mem_isolated0; intro Hx; apply Hnsb; unfold in_sandbox; auto.
  - (* ICallInd *)
    destruct (as_rbp a) as [| tbl | ar] eqn:Erbp; try discriminate.
    destruct ((0 <? sf_frame f) && as_rsp_active a && as_rsp_checked a && (0 <=? as_rp_adj a) && (as_rp_adj a <=? 4 * sf_roots f) &&
              (as_rp_adj a mod 4 =? 0) &&
              implb (0 <? as_rp_adj a) (as_roots_checked a) && (incoming_stack_bytes ar <=? sf_frame f) &&
              check_arg_z32 ar 0%nat (as_z32 a) && as_z32 a R12 && as_z32 a R13) eqn:Ec; [| discriminate].
    inversion Hci; subst succs.
    apply andb_prop in Ec as [Ec Hz13].
    apply andb_prop in Ec as [Ec Hz12].
    apply andb_prop in Ec as [Ec Hzargs].
    apply andb_prop in Ec as [Ec Hinc_le].
    apply andb_prop in Ec as [Ec Hrchk_imp].
    apply andb_prop in Ec as [Ec Hadj_mod4].
    apply andb_prop in Ec as [Ec Hadj_hi].
    apply andb_prop in Ec as [Ec Hadj_lo].
    apply andb_prop in Ec as [Ec Hchk_b].
    apply andb_prop in Ec as [Hfpos_b Hact].
    apply Z.ltb_lt in Hfpos_b. apply Z.leb_le in Hadj_lo, Hadj_hi, Hinc_le. apply Z.eqb_eq in Hadj_mod4.
    pose proof (sat_rbp _ _ _ _ _ _ _ Hsat) as Hrbp. rewrite Erbp in Hrbp.
    destruct Hrbp as [fn [cf [addr [Ecf [Har_cf [Hca Hregbp]]]]]].
    destruct (find_func_in _ _ _ Ecf) as [Hcf_in Hcf_nm].
    rewrite Hregbp. rewrite <- Hcf_nm in Hca.
    rewrite (resolve_code_addr_ok cfg p cf addr Hwf Hcf_in Hca).
    rewrite Hcf_nm.
    destruct (Hsuccs (S (st_pc s)) (abs_after_call a) (or_introl eq_refl)) as [Hlt_ret [ta_ret [Hta_ret Hsub_ret]]].
    assert (Hcf_ok : check_func p cf = true) by (rewrite forallb_forall in Hfuncs; auto).
    destruct (check_func_entry p cf Hcf_ok) as [Hcf_hdr [a0 [Ha0 Hsub0]]].
    assert (Hcf_len : (0 < length (sf_code cf))%nat).
    { unfold func_header_ok in Hcf_hdr. apply andb_prop in Hcf_hdr as [_ Hlen]. apply Z.ltb_lt in Hlen. lia. }
    pose proof (sat_rsp_chk _ _ _ _ _ _ _ Hsat Hchk_b) as Hchk.
    destruct Hfr_hdr as [[Hf0 | [Hfpos [Hfmax Hfmod]]] [Hr0 Hrmax]]; [apply Z.eqb_eq in Hf0; lia |].
    destruct (sf_frame f =? 0) eqn:Ef0; [apply Z.eqb_eq in Ef0; lia |].
    simpl in Hchk.
    destruct (wf_stack_range _ _ Hwf) as [Hs1 [Hs2 Hs3]].
    destruct (wf_stack_align _ _ Hwf) as [Hal1 Hal2].
    assert (Hsp_mod : (esp - sf_frame f) mod 8 = 0).
    { assert (Hfm8 : sf_frame f mod 8 = 0).
      { pose proof (Z.div_mod (sf_frame f) 16 ltac:(lia)) as Hdm.
        rewrite Hfmod in Hdm.
        replace (sf_frame f) with ((2 * (sf_frame f / 16) + 1) * 8) by lia.
        apply Z.mod_mul. lia. }
      rewrite Zminus_mod, Hsal, Hfm8. reflexivity. }
    assert (Hnew_ge : cfg_stack_limit cfg <= esp - sf_frame f - 8).
    { pose proof (Z.div_mod (esp - sf_frame f) 8 ltac:(lia)) as Hdm1.
      pose proof (Z.div_mod (cfg_stack_limit cfg) 8 ltac:(lia)) as Hdm2.
      rewrite Hsp_mod in Hdm1. rewrite Hal1 in Hdm2. lia. }
    rewrite (sat_rsp _ _ _ _ _ _ _ Hsat), Hact.
    set (new_sp := esp - sf_frame f - 8).
    rewrite wrap64_small by zlia.
    assert (Hin : forall k, new_sp <= k < new_sp + 8 -> in_stack cfg k) by (intros k Hk; unfold in_stack; zlia).
    assert (Hm : all_mapped 8%nat (st_mapped s) new_sp = true).
    { apply all_mapped_spec. intros i Hi. apply (mwf_stack_mapped _ _ _ _ Hmwf). apply Hin. lia. }
    rewrite Hm.
    assert (Hnew_rp_le : erp + as_rp_adj a <= cfg_roots_limit cfg).
    { destruct (0 <? as_rp_adj a) eqn:Epos.
      - simpl in Hrchk_imp. pose proof (sat_roots_chk _ _ _ _ _ _ _ Hsat Hrchk_imp). lia.
      - apply Z.ltb_ge in Epos. lia. }
    assert (Hnew_rp_mod : (erp + as_rp_adj a) mod 4 = 0).
    { rewrite Zplus_mod, Hr4, Hadj_mod4. reflexivity. }
    set (new_fr := mkcf new_sp (Some (st_fn s, S (st_pc s))) esp erp (sf_frame f) (as_roots_checked a) (as_rp_adj a) a).
    split.
    + eapply mksinv with (si_func := cf) (si_abs := a0)
                         (si_entry_sp := new_sp) (si_entry_rp := erp + as_rp_adj a)
                         (si_frames := new_fr :: fr :: rest); cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
      * eapply mem_wf_write_sandbox; eauto. intros k Hk. simpl in Hk. right; right; apply Hin; lia.
      * eapply abs_sub_sat; [exact Hsub0 |].
        destruct_sat Hsat; constructor; cbn_abs; auto; try (intros; discriminate); try exact I.
        -- intro r. apply reg_set_bounds. exact sat_regs640.
        -- rewrite reg_set_same, Z.sub_0_r. apply wrap64_small. zlia.
        -- intro Hf0. rewrite Hf0. exact I.
        -- rewrite reg_set_other; [rewrite sat_r150; lia | discriminate].
        -- intro Hr_z. apply Z.eqb_eq in Hr_z. rewrite Hr_z. lia.
        -- intros r Hr.
           assert (Hne_sp : r <> RSp) by (intro Hre; subst r; rewrite z32_entry_ne_rsp in Hr; discriminate).
           rewrite reg_set_other; [| auto].
           apply sat_z320. rewrite Har_cf in Hr. eapply z32_entry_sound; [exact Hzargs | | exact Hr].
           intros q Hq. repeat rewrite z32_set_eq in Hq. unfold z32_none in Hq.
           destruct (gpr_eqb R13 q) eqn:E13; [apply gpr_eqb_eq in E13; subst; exact Hz13 |].
           destruct (gpr_eqb R12 q) eqn:E12; [apply gpr_eqb_eq in E12; subst; exact Hz12 | discriminate].
      * eapply stack_wf_push;
          [exact Hnew_ge
          | unfold new_sp; rewrite Zminus_mod, Hsp_mod; reflexivity
          | rewrite Har_cf; exact Hinc_le
          | unfold new_sp; zlia
          | lia
          | exact Hnew_rp_le
          | exact Hnew_rp_mod
          | exact Hff
          | exact Hlt_ret
          | exact Hta_ret
          | exact Hsub_ret
          | exact Hact
          | exact Hchk_b
          | exact Hfpos
          | reflexivity
          | unfold new_sp; lia
          | reflexivity
          | apply (sat_roots_chk _ _ _ _ _ _ _ Hsat)
          | reflexivity
          | apply (wf_ret_enc_range _ _ Hwf); destruct (find_func_in _ _ _ Hff) as [Hfi Hfn]; exists f; repeat split; [exact Hfi | exact Hfn | exact Hlt_ret]
          | exact Hswf].
    + intros a1 Hnsb. apply write_at_outside.
      destruct (Z_lt_ge_dec a1 new_sp); [left; lia |].
      destruct (Z_lt_ge_dec a1 (new_sp + 8)); [| right; simpl; lia].
      exfalso. apply Hnsb. right; right; apply Hin; lia.
  - (* IRet *)
    destruct (negb (as_rsp_active a) && (as_rp_adj a =? 0) && as_z32 a RAx && as_z32 a R12 && as_z32 a R13) eqn:Er; [| discriminate].
    apply andb_prop in Er as [Er Hz13].
    apply andb_prop in Er as [Er Hz12].
    apply andb_prop in Er as [Er Hzax].
    apply andb_prop in Er as [Hnact Hadj].
    apply negb_true_iff in Hnact. apply Z.eqb_eq in Hadj.
    rewrite (sat_rsp _ _ _ _ _ _ _ Hsat), Hnact, Z.sub_0_r.
    assert (Hout0 : 0 <= cf_caller_out fr) by (unfold incoming_stack_bytes in Hout; lia).
    assert (Hm : all_mapped 8%nat (st_mapped s) esp = true).
    { apply all_mapped_spec. intros i Hi. apply (mwf_stack_mapped _ _ _ _ Hmwf). unfold in_stack. lia. }
    rewrite Hm, Hrd.
    destruct (cf_ret_loc fr) as [[cfn cpc] |] eqn:Eloc; destruct rest as [| fr2 rest2]; try contradiction.
    + destruct Hrest as [cf [a_ret [Hffc [Hltc [Hinvc [Hsubc [Hactc [Hchkc [Hfrc [Hcoc [Hspc [Hrpc [Hrcc Hswfc]]]]]]]]]]]]].
      destruct (find_func_in _ _ _ Hffc) as [Hcf_in Hcf_nm].
      rewrite <- Hcf_nm.
      rewrite (decode_ret_some cfg p cf cpc Hwf Hcf_in ltac:(lia)).
      rewrite Hcf_nm.
      split; [| intros; reflexivity].
      destruct (wf_stack_range _ _ Hwf) as [Hs1 [Hs2 Hs3]].
      eapply mksinv with (si_func := cf) (si_abs := a_ret)
                         (si_entry_sp := cf_caller_sp fr) (si_entry_rp := cf_caller_rp fr)
                         (si_frames := fr2 :: rest2); cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
      eapply abs_sub_sat; [exact Hsubc |].
      destruct_sat Hsat; constructor; cbn_abs; auto; try (intros; discriminate); try exact I.
      * intro r. apply reg_set_bounds. exact sat_regs640.
      * rewrite reg_set_same, Hactc.
        rewrite (wrap64_small (esp + 8)) by zlia.
        rewrite wrap64_small by zlia. lia.
      * intro. destruct (sf_frame cf =? 0) eqn:Ef0; [exact I |].
        apply Z.eqb_neq in Ef0. lia.
      * rewrite reg_set_other; [rewrite sat_r150, Hadj, Z.add_0_r; exact Hrpc | discriminate].
      * intros r Hr. unfold z32_ret in Hr. repeat rewrite z32_set_eq in Hr. unfold z32_none in Hr.
        destruct (gpr_eqb R13 r) eqn:E13;
          [apply gpr_eqb_eq in E13; subst; rewrite reg_set_other; [apply sat_z320; exact Hz13 | discriminate] |].
        destruct (gpr_eqb R12 r) eqn:E12;
          [apply gpr_eqb_eq in E12; subst; rewrite reg_set_other; [apply sat_z320; exact Hz12 | discriminate] |].
        destruct (gpr_eqb RAx r) eqn:Eax;
          [apply gpr_eqb_eq in Eax; subst; rewrite reg_set_other; [apply sat_z320; exact Hzax | discriminate] | discriminate].
    + rewrite decode_ret_none. exact I.
  - (* IUd2 *)
    exact I.
  - (* IBad *)
    discriminate.
Qed.

(** ## Multi-Step Execution and Master Soundness Theorem *)

(** Multi-step execution relation interleaving verified x86-64 steps with
    allowlisted runtime-helper steps satisfying [rt_step_ok]. *)
Inductive sfi_exec (cfg : sandbox_cfg) (p : sfi_prog) : nat -> sfi_state -> sfi_state -> Prop :=
| ExecZero s : sfi_exec cfg p 0%nat s s
| ExecStep n s s1 s2 :
    sfi_step cfg p s = StepOk s1 ->
    sfi_exec cfg p n s1 s2 ->
    sfi_exec cfg p (S n) s s2
| ExecRt n sym col nfn npc s s1 s2 :
    sfi_step cfg p s = StepRtCall sym col nfn npc s ->
    rt_step_ok cfg sym col s s1 nfn npc ->
    sfi_exec cfg p n s1 s2 ->
    sfi_exec cfg p (S n) s s2.

(** A well-formed initial sandbox entry state invoking verified function [fn]. *)
Inductive entry_state (cfg : sandbox_cfg) (p : sfi_prog) (fn : string) (s0 : sfi_state) : Prop :=
| mkentry (en_func : sfi_func) :
    find_func p fn = Some en_func ->
    st_fn s0 = fn ->
    st_pc s0 = 0%nat ->
    (forall r, 0 <= st_regs s0 r < 2 ^ 64) ->
    st_regs s0 R14 = cfg_arena_base cfg ->
    (cfg_roots_base cfg <= st_regs s0 R15 <= cfg_roots_limit cfg /\
     st_regs s0 R15 mod 4 = 0) ->
    (cfg_stack_limit cfg <= st_regs s0 RSp /\
     st_regs s0 RSp + 8 + incoming_stack_bytes (sf_arity en_func) <= cfg_stack_top cfg /\
     st_regs s0 RSp mod 8 = 0) ->
    read_at S64 (st_mem s0) (st_regs s0 RSp) = cfg_ret_code cfg None ->
    (forall r, z32_entry (sf_arity en_func) r = true -> 0 <= st_regs s0 r < 2 ^ 32) ->
    mem_wf cfg p (st_mem s0) (st_mapped s0) ->
    entry_state cfg p fn s0.

Lemma entry_state_inv : forall cfg p fn s0,
    cfg_wf cfg p ->
    sfi_valid p = true ->
    entry_state cfg p fn s0 ->
    state_inv cfg p s0.
Proof.
  intros cfg p fn s0 Hwf Hval Hen.
  destruct Hen as [f Hff Hfn Hpc Hr64 Hr14 [Hrp1 Hrp2] [Hsp1 [Hsp2 Hsp3]] Hret Hargs Hmwf].
  rewrite sfi_valid_eq in Hval. apply andb_prop in Hval as [_ Hfuncs].
  assert (Hfin : In f (sp_funcs p)) by (apply find_func_in in Hff; tauto).
  assert (Hcf : check_func p f = true) by (rewrite forallb_forall in Hfuncs; auto).
  destruct (check_func_entry p f Hcf) as [Hhdr [a0 [Ha0 Hsub0]]].
  assert (Hlen : (0 < length (sf_code f))%nat).
  { unfold func_header_ok in Hhdr. apply andb_prop in Hhdr as [_ Hl]. apply Z.ltb_lt in Hl. lia. }
  set (fr0 := mkcf (st_regs s0 RSp) None (st_regs s0 RSp) (st_regs s0 R15)
                   (incoming_stack_bytes (sf_arity f)) false 0 (entry_abs f)).
  eapply mksinv with (si_func := f) (si_abs := a0)
                     (si_entry_sp := st_regs s0 RSp) (si_entry_rp := st_regs s0 R15)
                     (si_frames := [fr0]); cbn [st_fn st_pc st_regs st_flags st_mem st_mapped]; eauto.
  - rewrite Hfn. exact Hff.
  - rewrite Hpc. exact Hlen.
  - rewrite Hpc. exact Ha0.
  - eapply abs_sub_sat; [exact Hsub0 |].
    constructor; simpl; auto; try (intros; discriminate); try exact I; try lia.
    + intro H0. rewrite H0. exact I.
    + intro Hr0. apply Z.eqb_eq in Hr0. rewrite Hr0. lia.
  - cbn [stack_wf]; subst fr0;
    cbn [cf_ret_slot cf_ret_loc cf_caller_sp cf_caller_rp cf_caller_out
         cf_caller_roots_chk cf_caller_rp_adj cf_caller_abs].
    repeat split; try lia; auto.
Qed.

Lemma stack_wf_bottom_ret : forall cfg p mem sp rp ar frames,
    stack_wf cfg p mem sp rp ar frames ->
    exists bsp, read_at S64 mem bsp = cfg_ret_code cfg None /\
                (forall fr, last frames fr = fr -> True).
Proof.
  intros cfg p mem sp rp ar frames. revert sp rp ar.
  induction frames as [| fr rest IH]; intros sp rp ar Hsw; [contradiction |].
  simpl in Hsw. destruct Hsw as [_ [_ [_ [_ [_ [_ [_ [_ [Hrd Hrest]]]]]]]]].
  destruct (cf_ret_loc fr) as [[cfn cpc] |]; destruct rest as [| fr2 rest2]; try contradiction.
  - destruct Hrest as [cf [a_ret [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hrec]]]]]]]]]]]]].
    eapply IH; exact Hrec.
  - exists sp. split; [exact Hrd | auto].
Qed.

(** Multi-step invariant and host-memory preservation. *)
Lemma sfi_exec_sound : forall cfg p n s s',
    cfg_wf cfg p ->
    sfi_valid p = true ->
    state_inv cfg p s ->
    sfi_exec cfg p n s s' ->
    state_inv cfg p s' /\
    (forall a, ~ in_sandbox cfg a -> st_mem s' a = st_mem s a).
Proof.
  intros cfg p n s s' Hwf Hval Hinv Hexec.
  induction Hexec.
  - split; [exact Hinv | intros; reflexivity].
  - pose proof (sfi_step_sound cfg p s Hwf Hval Hinv) as Hs.
    rewrite H in Hs. destruct Hs as [Hinv1 Hmem1].
    destruct (IHHexec Hinv1) as [Hinv2 Hmem2].
    split; [exact Hinv2 |].
    intros a Hnsb. rewrite Hmem2 by exact Hnsb. apply Hmem1. exact Hnsb.
  - pose proof (sfi_step_sound cfg p s Hwf Hval Hinv) as Hs.
    rewrite H in Hs. destruct Hs as [_ [_ Hrt_ok]].
    destruct (Hrt_ok s1 H0) as [Hinv1 Hmem1].
    destruct (IHHexec Hinv1) as [Hinv2 Hmem2].
    split; [exact Hinv2 |].
    intros a Hnsb. rewrite Hmem2 by exact Hnsb. apply Hmem1. exact Hnsb.
Qed.

(** The master SFI soundness theorem: for any verified module [p]
    (`sfi_valid p = true`), any multi-step execution from a valid sandbox
    entry state [s0] to [s'] never faults, satisfies [rt_call_pre] at
    every runtime helper call, never modifies any byte outside the sandbox
    (`arena ∪ roots ∪ stack`), and never overwrites the saved return
    addresses on the call stack. *)
Theorem anf_sfi_sound :
  forall cfg p fn s0 s' n,
    cfg_wf cfg p ->
    sfi_valid p = true ->
    entry_state cfg p fn s0 ->
    sfi_exec cfg p n s0 s' ->
    sfi_step cfg p s' <> StepFault /\
    (forall sym col nfn npc sc,
        sfi_step cfg p s' = StepRtCall sym col nfn npc sc ->
        sc = s' /\ rt_call_pre cfg col s') /\
    (forall a, ~ in_sandbox cfg a -> st_mem s' a = st_mem s0 a) /\
    (exists bsp, read_at S64 (st_mem s') bsp = cfg_ret_code cfg None).
Proof.
  intros cfg p fn s0 s' n Hwf Hval Hen Hexec.
  pose proof (entry_state_inv cfg p fn s0 Hwf Hval Hen) as Hinv0.
  destruct (sfi_exec_sound cfg p n s0 s' Hwf Hval Hinv0 Hexec) as [Hinv' Hmem'].
  split; [| split; [| split]].
  - intro Hflt. pose proof (sfi_step_sound cfg p s' Hwf Hval Hinv') as Hs.
    rewrite Hflt in Hs. exact Hs.
  - intros rsym rcol rnfn rnpc rsc Hrt.
    pose proof (sfi_step_sound cfg p s' Hwf Hval Hinv') as Hs.
    rewrite Hrt in Hs. exact (conj (proj1 Hs) (proj1 (proj2 Hs))).
  - exact Hmem'.
  - destruct Hinv' as [? ? ? ? ? ? ? ? ? ? Hsw].
    destruct (stack_wf_bottom_ret _ _ _ _ _ _ _ Hsw) as [bsp [Hrd _]].
    exists bsp. exact Hrd.
Qed.


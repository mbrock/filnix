(** The function check reads the flags and address from one header
    word. The flags identify a function, and the address must match
    the pointer's address before the caller reads its signature. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64File Amd64Checks Amd64Aux Located Gimso SelectRep SelectFile SelectSpill
  SelectALU SelectFootprint SelectTerms SelectMoves.
Import ListNotations.
From Backend Require Import Regs SelectFastGuard SelectFastSetup SelectFastWindow SelectReturn SelectPacket SelectDriver SelectAuxSlot SelectFragment SelectFastCall.
From Backend Require SelectCarry SelectDynamicForm SelectAdapterCall SelectIndirectSetup EntryOpaque.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Guard.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Local Ltac plain op :=
  split; [exists (Basic op); split; [reflexivity|intros p z r Touch; rewrite file_attempted_basic in Touch; discriminate]|].
Local Ltac advance op :=
  plain (Ordinary op); let h := fresh "h" in let pc := fresh "pc" in
  intros h pc; eexists; split; [reflexivity|].

Lemma equal_branch name u tail post :
  flags u ZF = true -> trace a c lo l tail u post -> trace a c lo l (ins0 "jne" [sym name]::tail) u post.
Proof.
  intros E Run. plain (Jump (Some CondNE) name). intros h pc. exists u. split; [|exact Run].
  change (option_map (fun j => (Go j,u)) (resume_pc code (S pc) (if negb (flags u ZF) then Some name else None)) = Some (Go (S pc),u)).
  now rewrite E.
Qed.

Lemma compared h x y u : x = y -> flags (set_flags h (binary_flags BCmp S64 x y) u) ZF = true.
Proof. intros ->. change ((wrap S64 (y-y) =? 0) = true). now rewrite Z.sub_diag. Qed.

Lemma check_function u b fail : function_header u b ->
  guard_operand lo l b (OpaqueFn b) ->
  get_reg S64 RAX u = b -> get_reg S64 RCX u = b ->
  trace a c lo l (function_check fail) u (fun v => SelectALU.unchanged u v RAX /\ get_reg S64 RCX v = b).
Proof.
  intros (Range & _ & _ & _ & Mapped & Header) Link A C. unfold function_check.
  assert (NZ : (Z.land (get_reg S64 RCX u) (get_reg S64 RCX u) =? 0) = false)
    by (rewrite Z.land_diag,C; apply Z.eqb_neq; lia).
  advance (IBinary BTest S64 (SReg RCX) RCX).
  plain (Jump (Some CondE) fail). intros h1 pc1.
  set (v := set_flags h (binary_flags BTest S64 (get_reg S64 RCX u) (get_reg S64 RCX u)) u).
  exists v. split.
  { change (option_map (fun j => (Go j,v)) (resume_pc code (S pc1) (if flags v ZF then Some fail else None)) = Some (Go (S pc1),v)).
    change (flags v ZF = false) in NZ. now rewrite NZ. }
  assert (Addr : effective_address (mkAddress RCX (-8)) v = b-8).
  { unfold effective_address. change (wrap S64 (get_reg S64 RCX u + -8) = b-8).
    rewrite C,wrap_small; [ring|change (0 <= b + -8 < 2^64); lia]. }
  split.
  { exists (Basic (Ordinary (ILoad S64 (mkAddress RCX (-8)) RDX))). split; [reflexivity|].
    intros p z r Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
    right. right. split; [reflexivity|]. split; [reflexivity|]. right. right. right.
    destruct (Link (or_intror eq_refl)) as (q & x & Q & V).
    split; [reflexivity|]. exists q,x,(OpaqueFn b),b. split; [exact Q|]. split; [exact V|].
    split; [now right|]. left. split; [reflexivity|right; exact Addr]. }
  intros h2 pc2. set (word := b + 131 * 2^48).
  exists (set_reg S64 RDX word v). split.
  { unfold file_step. cbn [local_call extra_decode helper_form is_ret].
    assert (Decode : audit_decode (ins "mov" "q" [mem (-8) "rcx";reg "rdx"]) =
      Some (Ordinary (ILoad S64 (mkAddress RCX (-8)) RDX))) by reflexivity.
    rewrite (audit_decode_sound rt h2 _ _ _ Decode). cbn [audit_step Amd64Step.step].
    change (accessible S64 (b-8) v = true) in Mapped. change (read_at S64 (bytes v) (b-8) = word) in Header.
    now rewrite Addr,Mapped,Header. }
  assert (Fits : wrap S64 word = word) by (apply wrap_small; change (0 <= word < 2^64); unfold word; lia).
  advance (IMov S64 (SImm special_type_mask) RSI).
  advance (IBinary BAnd S64 (SReg RDX) RSI).
  advance (IMov S64 (SImm function_bits) RDI).
  advance (IBinary BCmp S64 (SReg RDI) RSI).
  apply equal_branch.
  { apply compared. change (wrap S64 (wrap S64 (Z.land special_type_mask (wrap S64 (wrap S64 word)))) = function_bits).
    rewrite !wrap_wrap,Fits,Z.land_comm. unfold word. rewrite (Z.mul_comm 131),(type_bits b 131 ltac:(lia)). reflexivity. }
  advance (IMov S64 (SImm aux_pointer_mask) RSI).
  advance (IBinary BAnd S64 (SReg RSI) RDX).
  advance (IBinary BCmp S64 (SReg RDX) RAX).
  apply equal_branch.
  { apply compared. change (get_reg S64 RAX u = wrap S64 (wrap S64 (Z.land (wrap S64 (wrap S64 word)) aux_pointer_mask))).
    rewrite !wrap_wrap,A,Fits,aux_mask. unfold word. rewrite Z.mod_add,Z.mod_small by lia. symmetry. apply wrap_small. change (0 <= b < 2^64). lia. }
  split; [split; [reflexivity|split; [reflexivity|]]|exact C].
  intros r [->|[->|[x ->]]] _; [reflexivity|reflexivity|destruct x; reflexivity].
Qed.

(** The signature comparison reads exactly one word. This permission is
    separate from the authority to inspect the header. *)
Definition tag_access b p n r := p = b+16 /\ n = 8 /\ r = Read.
Lemma signature_flags (own : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop) u b sig tag :
  (forall v p n r, tag_access b p n r -> own c (lc_mem l) v p n r) ->
  16 <= b < 2^48 -> get_reg S64 RCX u = b -> accessible S64 (b+16) u = true ->
  read_at S64 (bytes u) (b+16) = tag -> 0 <= sig < size_modulus S64 ->
  forall h pc, exists v, permitted own a lo c l u (ins "movabs" "q" [imm sig;reg "rsi"]) /\
    file_step a h pc (ins "movabs" "q" [imm sig;reg "rsi"]) u = Some (Go (S pc),v) /\
    permitted own a lo c l v (ins "cmp" "q" [reg "rsi";mem function_object_signature "rcx"]) /\
    forall h' pc', exists t, file_step a h' pc' (ins "cmp" "q" [reg "rsi";mem function_object_signature "rcx"]) v = Some (Go (S pc'),t) /\
    flags t ZF = (tag =? sig) /\ SelectALU.unchanged u t RAX.
Proof.
  intros Grant Range C Map Word Fits h pc.
  assert (Wide : wide_immediate_fits sig = true).
  { unfold wide_immediate_fits. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt.
    change (-9223372036854775808 <= sig < size_modulus S64). lia. }
  assert (D : audit_decode (ins "movabs" "q" [imm sig;reg "rsi"]) = Some (Ordinary (IMov S64 (SImm sig) RSI))).
  { lazy -[wide_immediate_fits]. now rewrite Wide. }
  set (v := set_reg S64 RSI (wrap S64 sig) u).
  destruct (immediate a c lo l u "movabs" "q" "rsi" false sig RSI (or_intror eq_refl) D)
    as (op & suf & args & Eq & Safe & Step). injection Eq as <- <- <-.
  exists v. split.
  { exists (Basic (Ordinary (IMov S64 (SImm sig) RSI))). split.
    - exact (f_equal (option_map Basic) D).
    - intros p z r T. rewrite file_attempted_basic in T. discriminate. }
  split; [apply Step|].
  assert (Addr : effective_address (mkAddress RCX 16) v = b+16).
  { change (wrap S64 (get_reg S64 RCX u + 16) = b+16). rewrite C,wrap_small; [reflexivity|change (0 <= b+16 < 2^64); lia]. }
  split.
  { exists (Basic (CompareStack RSI (mkAddress RCX 16))). split; [reflexivity|].
    intros p z r Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
    left. exact (Grant v _ _ _ (conj Addr (conj eq_refl eq_refl))). }
  intros h' pc'. exists (set_flags h' (binary_flags BCmp S64 tag (get_reg S64 RSI v)) v). split.
  { unfold file_step. cbn [local_call extra_decode helper_form is_ret].
    assert (Decode : audit_decode (ins "cmp" "q" [reg "rsi";mem function_object_signature "rcx"]) =
      Some (CompareMemory (MemoryLeft RSI) (mkAddress RCX 16))) by reflexivity.
    rewrite (audit_decode_sound rt h' _ _ _ Decode). cbn [audit_step compare_size compare_flags].
    change (accessible S64 (b+16) v = true) in Map. change (read_at S64 (bytes v) (b+16) = tag) in Word.
    now rewrite Addr,Map,Word. }
  split.
  - unfold v. rewrite get_set_reg_same by reflexivity. rewrite wrap_wrap,wrap_small by assumption.
    destruct (Z.eqb_spec tag sig); [now apply compared|].
    change ((wrap S64 (tag-sig) =? 0) = false). apply Z.eqb_neq. intro E.
    apply (f_equal (fun x => wrap S64 (x+sig))) in E.
    assert (Bound : 0 <= tag < size_modulus S64) by (rewrite <- Word; apply read_at_range).
    rewrite wrap_add_l,Z.sub_simpl_r,Z.add_0_l,!wrap_small in E by assumption. contradiction.
  - split; [reflexivity|split; [reflexivity|]].
    intros r [->|[->|[x ->]]] _; [reflexivity|reflexivity|destruct x; reflexivity].
Qed.
End Guard.
Lemma guard {rt code} (a : addresses rt code) c lo l rc u p base d :
  let s := call_machine c in
  exit_area rc s u -> get_reg S64 RBP u = stack s - 8 -> pair_input rc s u (Tmp p) base base ->
  function_header u base -> guard_operand lo l base (OpaqueFn base) ->
  slot (rc_cx rc) KAux = Some d -> slot_ok rc s u d ->
  trace a c lo l (guard_lines rc p) u (fun t => exists v, SelectALU.unchanged u v RAX /\ get_reg S64 RCX v = base /\
    t = set_bytes (write_at S64 (bytes v) (at_slot s d) base) v).
Proof.
  intros s Area BP Pair Header Link Slot Safe.
  pose proof (proj1 Header) as Range.
  assert (Fits : wrap S64 base = base) by (apply wrap_small; change (0 <= base < 2^64); lia).
  set (v := set_reg S64 RAX base u). set (z := set_reg S64 RCX base v).
  pose proof (load_arg a c lo l rc u Area BP u ("a",RAX) false (Tmp p) base
    (or_intror (or_introl eq_refl)) ltac:(repeat split; reflexivity) (proj1 Pair)) as Address.
  cbn [width] in Address. rewrite Fits in Address.
  pose proof (load_lower a c lo l rc u Area BP v ("c",RCX) (Tmp p) base base
    (or_intror (or_intror (or_intror (or_introl eq_refl))))
    ltac:(repeat split; try reflexivity; intros g; destruct g; reflexivity) Pair) as Lower.
  unfold guard_lines,rflight_load. rewrite <- app_assoc.
  eapply trace_app with (mid:=fun t => t = v); [eapply trace_move; [exact Address|reflexivity]|]. intros t ->.
  eapply trace_app with (mid:=fun t => t = z); [eapply trace_move; [exact Lower|reflexivity]|]. intros t ->.
  eapply trace_app; [eapply check_function with (u:=z) (b:=base); [exact Header|exact Link| |]|].
  - unfold z,v. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. exact Fits.
  - unfold z. rewrite get_set_reg_same by reflexivity. exact Fits.
  - intros t [Same C]. destruct Same as (Bytes & Map & G).
    unfold slot_store,with_slot. rewrite Slot.
    pose proof (save_slot a c lo l s ltac:(split; [apply Z.le_refl|reflexivity]) rc t d "rcx" RCX eq_refl
      (SelectCarry.slot_still rc s u t d Map Safe) ltac:(rewrite G; [exact BP|now left|discriminate])) as Save.
    rewrite C in Save. eapply trace_move; [exact Save|]. exists t. split; [|now split].
    split; [exact Bytes|]. split; [exact Map|]. intros r Obs Diff. rewrite G by assumption.
    destruct Obs as [->|[->|[g ->]]]; [reflexivity|reflexivity|destruct g; reflexivity].
Qed.

(** A caller that expects a large result lowers its stack pointer, loads the
    arguments and passes the address of the free space in %rdi. The callee
    must keep that address until it returns, because it needs %rdi for other
    things. If either side loses the address, the callee writes its result
    somewhere else.

    In this file we follow the address through the code that the compiler
    emits. We run the caller's lines up to the call and show where the area
    lies and which bytes have changed. We then run the first lines of the
    callee and show that the address is in the frame slot [KRetbuf]. Both
    theorems hold for every compiled function and every machine on which the
    lines run to their end. *)
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout EmitInst EmitObject Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof Amd64File Amd64Xmm Amd64StaticUsesLines
  Amd64Survives Amd64EmitAllocation Amd64EmitPools Amd64EmitFrame Amd64AllocatedHome.
From Nanofil Require Validate.
From Backend Require SelectRep SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module Rep := SelectRep.
Local Abbreviation rd s a := (read_at S64 (bytes s) a).

(** ## Running lines in order

    Both pieces of code run from top to bottom. The relation [passes] runs a
    list of lines on the file machine and asks each line to continue at the
    next one. It does not say at which position of the file a line stands. *)
Section Lines.
Context {rt : linkage} {code : list line} (a : addresses rt code).
Inductive passes : list line -> machine -> machine -> Prop :=
| passes_nil u : passes [] u u
| passes_cons h pc op l ls u v w : file_decode code l = Some op -> file_step a h pc l u = Some (Go (S pc),v) -> passes ls v w -> passes (l::ls) u w.
Lemma passes_app xs ys u w : passes (xs ++ ys) u w <-> exists v, passes xs u v /\ passes ys v w.
Proof.
  split.
  - revert u. induction xs as [|x xs IH]; intros u R; [exists u; split; [constructor|exact R]|].
    inversion R as [|h pc op l ls u' v w' D St T]; subst. destruct (IH _ T) as (m & A & B). exists m. split; [econstructor; eassumption|exact B].
  - intros (v & A & B). induction A; [exact B|econstructor; eauto].
Qed.
Lemma passes_one l u w : passes [l] u w -> exists h pc op, file_decode code l = Some op /\ file_step a h pc l u = Some (Go (S pc),w).
Proof. intro R. inversion R as [|h pc op l' ls u' v w' D St T]; subst. inversion T; subst. eauto. Qed.

(** An instruction that continues does one step of the audited machine. *)
Lemma basic_step h pc l op u v n : file_decode code l = Some (Basic op) -> is_ret l = false -> file_step a h pc l u = Some (Go n,v) ->
  exists dst, audit_step rt h op u = Some (Continue dst,v).
Proof.
  unfold file_decode, file_step. destruct (local_call code l); [discriminate|]. destruct (extra_decode l); [discriminate|].
  destruct (audit_decode (helper_form l)) as [o|] eqn:D; [|discriminate]. intros E Ret. assert (o = op) as -> by (cbn in E; congruence). rewrite Ret.
  rewrite (audit_decode_sound _ _ _ _ _ D). destruct (audit_step rt h op u) as [[[dst|why] t]|]; cbn [advance_file].
  - destruct (next_pc code pc dst); [|discriminate]. cbn. intro S. injection S as _ ->. now exists dst.
  - discriminate.
  - unfold procedure_failure,without_return,runtime_stop. rewrite D. destruct op; try discriminate.
    + destruct (step h i u) as [?|[]]; discriminate.
    + destruct (option_map _ (helper_stop _ _ _)) as [[? ?]|] eqn:O; cbn; intro E'.
      * destruct (helper_stop _ _ _); cbn in O; [|discriminate]. injection O as <- <-. discriminate.
      * destruct (helper_resume _ _ _); discriminate.
Qed.

(** ## Lines that load arguments

    The lines that load arguments depend on the values of the call. We do not
    follow each of them. We only need that such a line writes one of five
    scratch registers, or a floating-point register, and leaves memory as it
    is. *)
Definition scratch := [RAX;RCX;RDX;R8;R9].
Definition writes op := match op with
  | Ordinary (IMov _ _ r) | Ordinary (ILoad _ _ r) | Ordinary (IBinary _ _ _ r) | Lea _ r | Rip _ r => Some r | _ => None end.
Definition only_reg r u v := bytes v = bytes u /\ mapped v = mapped u /\ forall q, q <> r -> get_reg S64 q v = get_reg S64 q u.
Lemma set_only z r x u : only_reg r u (set_reg z r x u).
Proof. split; [destruct z; reflexivity|]. split; [destruct z; reflexivity|]. intros q N. now rewrite get_set_reg_other. Qed.
Lemma flags_only h o r u v : only_reg r u v -> only_reg r u (set_flags h o v).
Proof. intros (B & M & R). split; [exact B|]. split; [exact M|]. intros q N. rewrite get_reg_set_flags. now apply R. Qed.
Lemma one_register op h r u v dst : writes op = Some r -> audit_step rt h op u = Some (Continue dst,v) -> dst = None /\ only_reg r u v.
Proof.
  destruct op; try discriminate; cbn [writes].
  - destruct i; try discriminate; intro E; injection E as ->; cbn [audit_step step]; cbv zeta;
      repeat match goal with |- context [if ?e then _ else _] => destruct e; try discriminate end;
      intro S; injection S as <- <-; (split; [reflexivity|]); repeat apply flags_only; try apply set_only; try (split; [reflexivity|split; reflexivity]).
  - intro E; injection E as ->. cbn [audit_step]. intro S. injection S as <- <-. split; [reflexivity|apply set_only].
  - intro E; injection E as ->. cbn [audit_step]. destruct (symbol_address _ _); [|discriminate]. intro S. injection S as <- <-. split; [reflexivity|apply set_only].
Qed.
Lemma not_ret l op : file_decode code l = Some op -> op <> Basic Return -> is_ret l = false.
Proof.
  intros D N. destruct (is_ret l) eqn:R; [|reflexivity]. exfalso. apply N.
  assert (l = Ins "ret" None []) as ->; [|cbn in D; congruence].
  destruct l as [| |n [s|] [|o args]|]; try discriminate; cbn [is_ret] in R;
    repeat match type of R with context [match ?e with _ => _ end] => is_var e; destruct e; try discriminate end; reflexivity.
Qed.
Definition harmless l := forall op, file_decode code l = Some op ->
  (exists b r, op = Basic b /\ writes b = Some r /\ In r scratch) \/ exists z s x, op = Extra (Scalar (ToXmm z s x)).
Definition unmoved u v := bytes v = bytes u /\ mapped v = mapped u /\ forall q, ~ In q scratch -> get_reg S64 q v = get_reg S64 q u.
Lemma harmless_runs ls u v : Forall harmless ls -> passes ls u v -> unmoved u v.
Proof.
  intros H R. revert H. induction R as [|h pc op l ls u v w D St R IH]; intro H; [now repeat split|].
  inversion H as [|? ? Hl H']; subst. specialize (IH H').
  assert (One : unmoved u v).
  { destruct (Hl _ D) as [(b & r & -> & W & I)|(z & s & x & ->)].
    - destruct (basic_step _ _ _ _ _ _ _ D (not_ret _ _ D ltac:(intro E; injection E as ->; discriminate)) St) as [dst A].
      destruct (one_register _ _ _ _ _ _ W A) as (_ & B & M & Q). split; [exact B|]. split; [exact M|]. intros q N. apply Q. intros ->. contradiction.
    - rewrite (extra_decoded _ _ _ _ _ _ D) in St. cbn [extra_step xmm_step] in St. injection St as <-. now repeat split. }
  destruct One as (B & M & Q), IH as (B' & M' & Q'). split; [congruence|]. split; [congruence|]. intros q N. now rewrite Q', Q.
Qed.

Lemma loads_register op sf x r o z R : op = "mov" \/ op = "movabs" -> match x with OReg _ | OImm _ | OMem _ _ => True | _ => False end ->
  suffix_size sf = Some z -> sized_register S64 (OReg r) = Some R \/ (op = "mov" /\ sized_register z (OReg r) = Some R) ->
  file_decode code (ins op sf [x; OReg r]) = Some o -> exists b, o = Basic b /\ writes b = Some R.
Proof.
  intros Op X Sf Reg D. unfold file_decode in D.
  assert (D' : option_map Basic (option_map Ordinary (decode_line (ins op sf [x; OReg r]))) = Some o).
  { destruct Op as [->| ->]; destruct x; try contradiction; first [exact D|discriminate D]. }
  clear D X. cbn [ins decode_line] in D'. rewrite Sf in D'. unfold decode_two in D'. destruct Op as [->| ->]; cbn [String.eqb Ascii.eqb Bool.eqb] in D'.
  - unfold decode_move in D'. cbn [memory_operand] in D'.
    assert (Same : forall q, sized_register z (OReg r) = Some q -> q = R).
    { intros q Q. destruct Reg as [Reg|[_ Reg]]; [|congruence]. unfold sized_register in Q, Reg. destruct (register r) as [[z' r']|]; [|discriminate]. destruct (size_eqb z' z), (size_eqb z' S64); congruence. }
    destruct (memory_operand x); [|destruct (sized_source z x)]; try discriminate; destruct (sized_register z (OReg r)) eqn:Q; try discriminate; injection D' as <-; eexists; (split; [reflexivity|]); cbn [writes]; f_equal; now apply Same.
  - unfold decode_wide_move in D'. destruct z; try discriminate. destruct Reg as [Reg|[Bad _]]; [|discriminate]. rewrite Reg in D'.
    repeat match type of D' with context [match ?e with _ => _ end] => is_var e; destruct e; try discriminate end. destruct (wide_immediate_fits _); [|discriminate]. injection D' as <-. eexists. split; reflexivity.
Qed.
Lemma lea_register nm r R o : sized_register S64 (OReg r) = Some R -> file_decode code (ins "lea" "q" [rip nm; OReg r]) = Some o -> exists b, o = Basic b /\ writes b = Some R.
Proof. intros Reg D. change (option_map Basic (option_map (Rip nm) (sized_register S64 (OReg r))) = Some o) in D. rewrite Reg in D. injection D as <-. eexists. split; reflexivity. Qed.
Definition shorts := ["a";"d";"c";"r8";"r9"].
Lemma short_registers r : In r shorts -> exists R, In R scratch /\ sized_register S64 (OReg (reg64 r)) = Some R /\ sized_register S32 (OReg (reg32 r)) = Some R.
Proof. cbn. intuition subst; eexists; (split; [|split; reflexivity]); cbn; tauto. Qed.
Ltac no_line := intros ? D; discriminate D.
Definition simple x := match x with OReg _ | OImm _ | OMem _ _ => True | _ => False end.
Lemma into_wide op x r R : op = "mov" \/ op = "movabs" -> simple x -> In R scratch -> sized_register S64 (OReg r) = Some R -> harmless (ins op "q" [x; reg r]).
Proof. intros Op X I Reg o D. destruct (loads_register op "q" x r o S64 R Op X eq_refl (or_introl Reg) D) as (b & -> & W). left. eauto. Qed.
Lemma into_narrow x r R : simple x -> In R scratch -> sized_register S32 (OReg r) = Some R -> harmless (ins "mov" "l" [x; reg r]).
Proof. intros X I Reg o D. destruct (loads_register "mov" "l" x r o S32 R (or_introl eq_refl) X eq_refl (or_intror (conj eq_refl Reg)) D) as (b & -> & W). left. eauto. Qed.
Lemma one_line l : harmless l -> Forall harmless [l].
Proof. intro H. constructor; [exact H|constructor]. Qed.
Lemma harmless_load rc v k r : In r shorts -> Forall harmless (rload rc v k r).
Proof.
  intro I. destruct (short_registers _ I) as (R & In' & Wide & Narrow). unfold rload. destruct v as [n|n|g].
  - destruct (class_half k) as [half|]; [|apply one_line; no_line].
    destruct (nm_find n (rc_reg rc)) as [hr|]; [|unfold with_slot; destruct (slot _ _) as [o|]; [|apply one_line; no_line]]; apply one_line;
      (destruct half; [apply (into_narrow _ _ R); [exact Logic.I|exact In'|exact Narrow]|apply (into_wide _ _ _ R); [now left|exact Logic.I|exact In'|exact Wide]]).
  - destruct (class_half k) as [half|]; [|apply one_line; no_line].
    unfold load_const_reg. cbv zeta. repeat match goal with |- context [if ?c then _ else _] => destruct c end; apply one_line;
      first [apply (into_narrow _ _ R); [exact Logic.I|exact In'|exact Narrow]|apply (into_wide _ _ _ R); [(now left) || (now right)|exact Logic.I|exact In'|exact Wide]].
  - apply one_line. intros op D. destruct (lea_register _ _ _ _ Wide D) as (b & -> & W). left. eauto.
Qed.
Lemma harmless_lower rc v r : In r shorts -> Forall harmless (rlower_load rc v (reg64 r)).
Proof.
  intro I. destruct (short_registers _ I) as (R & In' & Wide & _). unfold rlower_load,lower_load,slot_load,with_slot.
  destruct v as [n|n|g]; [destruct (slot _ _) as [o|]|..]; apply one_line; try no_line; (apply (into_wide _ _ _ R); [now left|exact Logic.I|exact In'|exact Wide]).
Qed.
Lemma harmless_word rc s r : In r shorts -> Forall harmless (rword_reg_load rc s r).
Proof. intro I. destruct s; cbn [rword_reg_load]; try (apply one_line; no_line); first [now apply harmless_load|now apply harmless_lower]. Qed.
Lemma harmless_xmm k i : Forall harmless (to_xmm k "a" (xmm_reg i)).
Proof.
  unfold to_xmm. apply one_line. intros op D. right. unfold file_decode in D.
  destruct k; cbn in D; (match type of D with context [option_map Scalar (match ?q with _ => _ end)] => destruct q end; [|discriminate]; injection D as <-; eauto).
Qed.

(** ## Lines that we follow exactly

    A few lines decide where the area is. They move the stack pointer, take
    the address of the area, and load or store one word of the frame. For
    these we say what the machine is afterwards. *)
Lemma stack_arith op n u v : (op = "sub" \/ op = "add") -> passes [ins op "q" [imm n; reg "rsp"]] u v ->
  bytes v = bytes u /\ mapped v = mapped u /\ get_reg S64 RSP v = wrap S64 (if String.eqb op "sub" then get_reg S64 RSP u - wrap S64 n else get_reg S64 RSP u + wrap S64 n) /\
  forall q, q <> RSP -> get_reg S64 q v = get_reg S64 q u.
Proof.
  intros Op R. destruct (passes_one _ _ _ R) as (h & pc & o & D & St).
  assert (D0 := D). assert (Fit : o = Basic (Ordinary (IBinary (if String.eqb op "sub" then BSub else BAdd) S64 (SImm n) RSP))).
  { destruct Op as [->| ->]; lazy -[fits_signed] in D |- *; destruct (fits_signed S32 n); try discriminate; now injection D. }
  subst o. destruct (basic_step _ _ _ _ _ _ _ D0 ltac:(destruct Op as [->| ->]; reflexivity) St) as [dst A].
  destruct Op as [->| ->]; cbn [String.eqb Ascii.eqb Bool.eqb] in *; cbn [audit_step step binary_writes binary_value source_value] in A; cbv zeta in A; injection A as <- <-;
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [rewrite get_reg_set_flags, get_set_reg_same by reflexivity; now rewrite ?wrap_wrap|]);
    intros q N; rewrite get_reg_set_flags; now rewrite get_set_reg_other.
Qed.

Lemma lea_run k u v : passes [ins "lea" "q" [mem k "rsp"; reg "rdi"]] u v -> v = set_reg S64 RDI (effective_address (mkAddress RSP k) u) u.
Proof.
  intro R. destruct (passes_one _ _ _ R) as (h & pc & o & D & St). assert (D0 := D).
  assert (o = Basic (Lea (mkAddress RSP k) RDI)) as -> by (lazy -[fits_signed] in D; destruct (fits_signed S32 k); [now injection D|discriminate]).
  destruct (basic_step _ _ _ _ _ _ _ D0 eq_refl St) as [dst A]. cbn [audit_step] in A. now injection A as _ <-.
Qed.
Lemma load_run k r R b B u v : register r = Some (S64,R) -> register b = Some (S64,B) -> passes [ins "mov" "q" [mem k b; reg r]] u v ->
  v = set_reg S64 R (rd u (effective_address (mkAddress B k) u)) u.
Proof.
  intros Hr Hb Run. destruct (passes_one _ _ _ Run) as (h & pc & o & D & St). assert (D0 := D).
  assert (o = Basic (Ordinary (ILoad S64 (mkAddress B k) R))) as ->.
  { change (option_map Basic (option_map Ordinary (decode_move S64 (mem k b) (reg r))) = Some o) in D. unfold decode_move in D. cbn [memory_operand mem] in D. rewrite Hb in D.
    destruct (fits_signed S32 k); [|cbn [sized_source sized_register reg size_eqb] in D; discriminate]. cbn [sized_register reg] in D. rewrite Hr in D. cbn in D. now injection D as <-. }
  destruct (basic_step _ _ _ _ _ _ _ D0 eq_refl St) as [dst A]. cbn [audit_step step] in A. destruct (accessible _ _ _); [|discriminate]. now injection A as _ <-.
Qed.
Lemma store_run k r R b B u v : register r = Some (S64,R) -> register b = Some (S64,B) -> passes [ins "mov" "q" [reg r; mem k b]] u v ->
  v = set_bytes (write_at S64 (bytes u) (effective_address (mkAddress B k) u) (get_reg S64 R u)) u.
Proof.
  intros Hr Hb Run. destruct (passes_one _ _ _ Run) as (h & pc & o & D & St). assert (D0 := D).
  assert (o = Basic (Ordinary (IStore S64 R (mkAddress B k)))) as ->.
  { unfold file_decode in D. cbn [local_call helper_form ins extra_decode audit_decode mem reg] in D. unfold audit_to_memory in D. cbn [suffix_size memory_operand] in D. rewrite Hb in D.
    destruct (fits_signed S32 k) eqn:Fit; [|discriminate]. cbn [String.eqb Ascii.eqb Bool.eqb] in D.
    change (option_map Basic (option_map Ordinary (decode_move S64 (reg r) (mem k b))) = Some o) in D. unfold decode_move in D. cbn [memory_operand mem reg] in D. rewrite Hb,Fit in D.
    cbn [sized_register reg] in D. rewrite Hr in D. cbn in D. now injection D as <-. }
  destruct (basic_step _ _ _ _ _ _ _ D0 eq_refl St) as [dst A]. cbn [audit_step step] in A. cbv zeta in A. destruct (accessible _ _ _); [|discriminate]. now injection A as _ <-.
Qed.

(** ## The packet of arguments

    Arguments that find no register go on the stack, below the area. We call
    that space the packet. We show that every store of an argument stays
    inside the packet, so the area and everything above it keep their
    bytes. *)
Definition packet n ws := stack_bytes (snd (fst (typed_locations ws (Buffer n)))).
Lemma bank_range ks rs x i : let '(ls,ns,_) := bank_locations ks rs x i in i <= ns /\ forall j, In (LocStack j) ls -> i <= j < ns.
Proof.
  revert rs x i. induction ks as [|k ks IH]; intros rs x i; [cbn; split; [lia|contradiction]|]. cbn [bank_locations].
  assert (Keep : forall rs x l, (forall j, l <> LocStack j) -> let '(ls,ns,_) := (let '(ls,ns,nx) := bank_locations ks rs x i in (l::ls,ns,nx)) in i <= ns /\ forall j, In (LocStack j) ls -> i <= j < ns).
  { intros rs' x' l L. specialize (IH rs' x' i). destruct (bank_locations ks rs' x' i) as [[ls ns] nx]. destruct IH as [A B]. split; [exact A|]. intros j [E|E]; [now apply L in E|now apply B]. }
  assert (Push : forall rs x, let '(ls,ns,_) := (let '(ls,ns,nx) := bank_locations ks rs x (i+1) in (LocStack i::ls,ns,nx)) in i <= ns /\ forall j, In (LocStack j) ls -> i <= j < ns).
  { intros rs' x'. specialize (IH rs' x' (i+1)). destruct (bank_locations ks rs' x' (i+1)) as [[ls ns] nx]. destruct IH as [A B]. split; [lia|]. intros j [E|E]; [injection E as <-; lia|apply B in E; lia]. }
  destruct (float_class k); [destruct (x <? eight); [apply Keep; discriminate|apply Push]|]. destruct rs; [apply Push|apply Keep; discriminate].
Qed.
Lemma packet_range n ws : 0 <= packet n ws /\ forall j, In (LocStack j) (fst (fst (typed_locations ws (Buffer n)))) -> 0 <= j /\ 8*j + 8 <= packet n ws.
Proof.
  unfold packet,typed_locations. pose proof (bank_range (map word_class ws) (form_short_regs (Buffer n)) 0 0) as H.
  destruct (bank_locations _ _ _ _) as [[ls ns] nx]. cbn [fst snd]. destruct H as [A B]. unfold stack_bytes,sixteen. pose proof (Z.div_mod (ns+1) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (ns+1) 2 ltac:(lia)).
  split; [lia|]. intros j J. apply B in J. lia.
Qed.
(** The code that loads arguments may change the scratch registers and the
    packet of m bytes, and nothing else. *)
Definition steady m u v := mapped v = mapped u /\ (forall q, ~ In q scratch -> get_reg S64 q v = get_reg S64 q u) /\
  forall x, ~ get_reg S64 RSP u <= x < get_reg S64 RSP u + m -> bytes v x = bytes u x.
Lemma steady_refl m u : steady m u u.
Proof. now repeat split. Qed.
Lemma not_scratch q : In q [RSP;RBP;RDI;RSI;RBX;R12;R13;R14;R15] -> ~ In q scratch.
Proof. cbn. intuition subst; discriminate. Qed.
Lemma steady_trans m u v w : steady m u v -> steady m v w -> steady m u w.
Proof.
  intros (M & R & B) (M' & R' & B'). split; [congruence|]. split; [intros q N; now rewrite R', R|]. intros x X. rewrite B'; [now apply B|].
  now rewrite (R RSP) by (apply not_scratch; cbn; tauto).
Qed.
Lemma steady_harmless m ls u v : Forall harmless ls -> passes ls u v -> steady m u v.
Proof. intros H R. destruct (harmless_runs _ _ _ H R) as (B & M & Q). split; [exact M|]. split; [exact Q|]. intros x _. now rewrite B. Qed.
Lemma packet_store m j u v : 0 <= j -> 8*j + 8 <= m -> get_reg S64 RSP u + m <= size_modulus S64 ->
  passes [ins "mov" "q" [reg "rax"; mem (eight*j) "rsp"]] u v -> steady m u v.
Proof.
  intros J M Top R. apply (store_run _ _ RAX _ RSP) in R; [|reflexivity|reflexivity]. subst v.
  split; [reflexivity|]. split; [reflexivity|]. intros x X. cbn [set_bytes bytes]. apply write_bytes_outside.
  unfold effective_address. cbn [address_base address_displacement]. pose proof (get_reg_range S64 RSP u). unfold eight. rewrite wrap_small by lia.
  change (Z.of_nat (size_bytes S64)) with 8. lia.
Qed.
Lemma stack_args_acc rc ws ls acc : rtyped_stack_args_acc rc ws ls acc = rev acc ++ rtyped_stack_args_acc rc ws ls [].
Proof.
  revert ls acc. induction ws as [|[k s] ws IH]; intros [|l ls] acc; cbn [rtyped_stack_args_acc]; try (unfold rev'; rewrite <- !rev_alt; cbn [rev]; now rewrite app_nil_r).
  rewrite IH, (IH ls (rev_append _ [])), !rev_append_rev, app_nil_r, rev_app_distr, rev_involutive. now rewrite app_assoc.
Qed.
Lemma register_args_acc rc ws ls acc : rtyped_register_args_acc rc ws ls acc = rev acc ++ rtyped_register_args_acc rc ws ls [].
Proof.
  revert ls acc. induction ws as [|[k s] ws IH]; intros [|l ls] acc; cbn [rtyped_register_args_acc]; try (unfold rev'; rewrite <- !rev_alt; cbn [rev]; now rewrite app_nil_r).
  rewrite IH, (IH ls (rev_append _ [])), !rev_append_rev, app_nil_r, rev_app_distr, rev_involutive. now rewrite app_assoc.
Qed.
Lemma stack_args_run rc m ws ls u v : (forall j, In (LocStack j) ls -> 0 <= j /\ 8*j + 8 <= m) -> get_reg S64 RSP u + m <= size_modulus S64 ->
  passes (rtyped_stack_args_acc rc ws ls []) u v -> steady m u v.
Proof.
  revert ls u. induction ws as [|[k s] ws IH]; intros [|l ls] u In0 Top R; cbn [rtyped_stack_args_acc] in R; try (inversion R; subst; apply steady_refl).
  rewrite stack_args_acc, rev_append_rev, app_nil_r, rev_involutive in R. apply passes_app in R as (w & A & B).
  assert (S1 : steady m u w).
  { destruct l as [r|x|j]; try (inversion A; subst; apply steady_refl). apply passes_app in A as (w' & A & A').
    assert (S0 : steady m u w') by (eapply steady_harmless; [apply harmless_word; now left|exact A]).
    eapply steady_trans; [exact S0|]. destruct (In0 j (or_introl eq_refl)). eapply packet_store; try eassumption.
    rewrite (proj1 (proj2 S0) RSP) by (apply not_scratch; cbn; tauto). exact Top. }
  eapply steady_trans; [exact S1|]. eapply IH; [intros j J; apply In0; right; exact J| |exact B].
  rewrite (proj1 (proj2 S1) RSP) by (apply not_scratch; cbn; tauto). exact Top.
Qed.
Lemma register_args_run rc m ws ls u v : Forall (fun l => match l with LocReg r => In r shorts | LocXmm x => exists i, x = xmm_reg i | LocStack _ => True end) ls ->
  passes (rtyped_register_args_acc rc ws ls []) u v -> steady m u v.
Proof.
  intros Ok R. revert u R. enough (H : Forall harmless (rtyped_register_args_acc rc ws ls [])) by (intros; eapply steady_harmless; eauto).
  revert ls Ok. induction ws as [|[k s] ws IH]; intros [|l ls] Ok; cbn [rtyped_register_args_acc]; try constructor.
  inversion Ok as [|? ? L Ok']; subst. rewrite register_args_acc, rev_append_rev, app_nil_r, rev_involutive. apply Forall_app. split; [|now apply IH].
  destruct l as [r|x|j]; [now apply harmless_word| |constructor]. destruct L as [i ->]. apply Forall_app. split; [apply harmless_word; now left|apply harmless_xmm].
Qed.
Lemma bank_lanes ks rs x i : (forall r, In r rs -> In r shorts) ->
  Forall (fun l => match l with LocReg r => In r shorts | LocXmm x => exists i, x = xmm_reg i | LocStack _ => True end) (fst (fst (bank_locations ks rs x i))).
Proof.
  revert rs x i. induction ks as [|k ks IH]; intros rs x i Ok; [constructor|]. cbn [bank_locations].
  destruct (float_class k); [destruct (x <? eight)|destruct rs as [|r rs]].
  - specialize (IH rs (x+1) i Ok). destruct (bank_locations _ _ _ _) as [[ls ns] nx]. constructor; [now exists x|exact IH].
  - specialize (IH rs x (i+1) Ok). destruct (bank_locations _ _ _ _) as [[ls ns] nx]. constructor; [exact I|exact IH].
  - specialize (IH [] x (i+1) Ok). destruct (bank_locations _ _ _ _) as [[ls ns] nx]. constructor; [exact I|exact IH].
  - specialize (IH rs x i (fun q Q => Ok q (or_intror Q))). destruct (bank_locations _ _ _ _) as [[ls ns] nx]. constructor; [apply Ok; now left|exact IH].
Qed.

(** ## The caller up to the call

    The compiler emits a direct call as one list of lines. We split the list
    at the call instruction. The theorem [direct_lines] checks the split for
    the plan that ResultRow.v derives. *)
Definition area_setup rc n ws := let ls := fst (fst (typed_locations ws (Buffer n))) in
  reserve_stack (packet n ws) ++ rtyped_stack_args_acc rc ws ls [] ++ rtyped_register_args_acc rc ws ls [] ++ slot_load (rc_cx rc) KThread "rsi" ++
  [ins "lea" "q" [mem (packet n ws) "rsp"; reg "rdi"]; ins "xor" "l" [reg "edx"; reg "edx"]].
Definition area_call g s := ins0 "call" [target_operand (TImplementation g s)].
Theorem direct_lines rc b index n g s ws c : flat_map (raction_lines rc b index)
    [AOrigin;AReserveResult (Buffer n);AInvoke (TImplementation g s) (Buffer n) ws;AResult (Buffer n) c;AReleaseResult (Buffer n)] =
  (ins "sub" "q" [imm (buffer_bytes n); reg "rsp"] :: area_setup rc n ws) ++ [area_call g s] ++ stack_release (packet n ws) ++ rfast_result rc (Buffer n) c ++
  [ins "add" "q" [imm (buffer_bytes n); reg "rsp"]].
Proof.
  cbn [flat_map raction_lines app]. unfold rfast_call,area_setup,packet,reserve_stack,stack_release. destruct (typed_locations _ _) as [[ls ns] nx]. cbn [fst snd entry_call area_call target_operand].
  rewrite ?app_nil_r, <- !app_assoc. reflexivity.
Qed.
Lemma buffer_holds n : 0 <= n -> 8 + 8*n <= buffer_bytes n.
Proof. intro N. unfold buffer_bytes,round16,eight,fifteen,sixteen. pose proof (Z.div_mod (8+8*n+15) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (8+8*n+15) 16 ltac:(lia)). lia. Qed.
(** The machine v is ready to call. The area starts at %rdi, and the packet
    lies directly below it. The thread is in %rsi if the frame is above the
    stack pointer. Only bytes of the packet differ from the machine u before
    the call. *)
Record area_passed rc n ws u v : Prop := {
  passed_stack : get_reg S64 RSP v = get_reg S64 RSP u - buffer_bytes n - packet n ws;
  passed_area : get_reg S64 RDI v = get_reg S64 RSP u - buffer_bytes n;
  passed_thread : exists d, slot (rc_cx rc) KThread = Some d /\ (0 <= d -> get_reg S64 RSP u <= get_reg S64 RBP u - d -> get_reg S64 RSI v = rd u (get_reg S64 RBP u - d));
  passed_base : get_reg S64 RBP v = get_reg S64 RBP u;
  passed_map : mapped v = mapped u;
  passed_bytes : forall x, ~ get_reg S64 RSP u - buffer_bytes n - packet n ws <= x < get_reg S64 RSP u - buffer_bytes n -> bytes v x = bytes u x
}.
Theorem area_sent rc n ws u v : 0 <= n -> buffer_bytes n + packet n ws <= get_reg S64 RSP u ->
  passes (ins "sub" "q" [imm (buffer_bytes n); reg "rsp"] :: area_setup rc n ws) u v -> area_passed rc n ws u v.
Proof.
  intros N Room R. pose proof (buffer_holds n N) as Hold. destruct (packet_range n ws) as [Pos Each]. pose proof (get_reg_range S64 RSP u) as Ru.
  change (ins "sub" "q" [imm (buffer_bytes n); reg "rsp"] :: area_setup rc n ws) with ([ins "sub" "q" [imm (buffer_bytes n); reg "rsp"]] ++ area_setup rc n ws) in R.
  apply passes_app in R as (u1 & R1 & R). destruct (stack_arith _ _ _ _ (or_introl eq_refl) R1) as (B1 & M1 & S1 & Q1). cbn [String.eqb Ascii.eqb Bool.eqb] in S1.
  rewrite (wrap_small S64 (buffer_bytes n)), wrap_small in S1 by lia.
  unfold area_setup in R. cbv zeta in R. apply passes_app in R as (u2 & R2 & R).
  assert (E2 : bytes u2 = bytes u1 /\ mapped u2 = mapped u1 /\ get_reg S64 RSP u2 = get_reg S64 RSP u1 - packet n ws /\ forall q, q <> RSP -> get_reg S64 q u2 = get_reg S64 q u1).
  { unfold reserve_stack in R2. destruct (packet n ws >? 0) eqn:P; [|inversion R2; subst; repeat split; rewrite Z.gtb_ltb in P; apply Z.ltb_ge in P; lia].
    destruct (stack_arith _ _ _ _ (or_introl eq_refl) R2) as (B2 & M2 & S2 & Q2). cbn [String.eqb Ascii.eqb Bool.eqb] in S2. rewrite (wrap_small S64 (packet n ws)), wrap_small in S2 by lia. auto. }
  destruct E2 as (B2 & M2 & S2 & Q2). set (m := packet n ws) in *.
  apply passes_app in R as (u3 & R3 & R). apply (stack_args_run rc m) in R3; [|exact Each|lia].
  apply passes_app in R as (u4 & R4 & R). apply (register_args_run rc m) in R4; [|apply bank_lanes; cbn; intuition].
  pose proof (steady_trans _ _ _ _ R3 R4) as (M4 & Q4 & B4).
  apply passes_app in R as (u5 & R5 & R). unfold slot_load at 1, with_slot in R5. destruct (slot (rc_cx rc) KThread) as [d|] eqn:Th; [|destruct (passes_one _ _ _ R5) as (? & ? & ? & D & _); discriminate].
  apply (load_run _ _ RSI _ RBP) in R5; [|reflexivity|reflexivity].
  change (passes ([ins "lea" "q" [mem m "rsp"; reg "rdi"]] ++ [ins "xor" "l" [reg "edx"; reg "edx"]]) u5 v) in R. apply passes_app in R as (u7 & R7 & R). apply lea_run in R7.
  assert (E8 : steady m u7 v).
  { eapply steady_harmless; [|exact R]. apply one_line. intros op D. left. cbn in D. injection D as <-. eexists _,_. split; [reflexivity|]. split; [reflexivity|]. cbn; tauto. }
  destruct E8 as (M8 & Q8 & B8).
  assert (G : forall q, In q [RSP;RBP] -> get_reg S64 q v = get_reg S64 q u2 /\ get_reg S64 q u4 = get_reg S64 q u2 /\ get_reg S64 q u5 = get_reg S64 q u2).
  { intros q Q. assert (NS : ~ In q scratch) by (apply not_scratch; cbn in *; tauto). rewrite Q8 by exact NS. rewrite R7, get_set_reg_other by (cbn in Q; intuition congruence). rewrite R5, get_set_reg_other by (cbn in Q; intuition congruence). rewrite Q4 by exact NS. auto. }
  destruct (G RSP (or_introl eq_refl)) as (Gv & G4 & G6), (G RBP (or_intror (or_introl eq_refl))) as (Hv & H4 & H6).
  assert (Mem : forall x, ~ get_reg S64 RSP u2 <= x < get_reg S64 RSP u2 + m -> bytes v x = bytes u x).
  { intros x X. rewrite B8 by (rewrite R7, get_set_reg_other by discriminate; now rewrite G6). rewrite R7. change (bytes u5 x = bytes u x).
    rewrite R5. change (bytes u4 x = bytes u x). rewrite B4 by exact X. now rewrite B2, B1. }
  constructor.
  - rewrite Gv. lia.
  - rewrite Q8 by (apply not_scratch; cbn; tauto). rewrite R7, get_set_reg_same by reflexivity. unfold effective_address. cbn [address_base address_displacement]. rewrite G6.
    assert (E : get_reg S64 RSP u2 + m = get_reg S64 RSP u - buffer_bytes n) by lia. rewrite E, wrap_wrap. apply wrap_small. lia.
  - exists d. split; [exact Th|]. rewrite Q8 by (apply not_scratch; cbn; tauto). rewrite R7, get_set_reg_other by discriminate. rewrite R5, get_set_reg_same by reflexivity.
    intros D Hi. pose proof (get_reg_range S64 RBP u) as Rb. unfold effective_address. cbn [address_base address_displacement]. rewrite H4, Q2, Q1 by discriminate.
    replace (get_reg S64 RBP u + - d) with (get_reg S64 RBP u - d) by lia. rewrite (wrap_small S64 (get_reg S64 RBP u - d)) by lia. rewrite wrap_small by apply read_at_range.
    apply read_at_agree. intros i Hi'. change (0 <= i < 8) in Hi'. rewrite B4 by lia. now rewrite B2, B1.
  - rewrite Hv, Q2, Q1 by discriminate. reflexivity.
  - rewrite M8, R7. change (mapped u5 = mapped u). rewrite R5. change (mapped u4 = mapped u). congruence.
  - intros x X. apply Mem. lia.
Qed.

(** ## The callee's first lines

    The callee receives the area in %rdi and the thread in %rsi. It builds
    its frame, moves the thread to %rdi and checks the stack limit. It then
    saves registers and stores both words in frame slots. *)
Definition entry_start rc n := [ins "push" "q" [reg "rbp"]; ins "mov" "q" [reg "rsp"; reg "rbp"]; ins "sub" "q" [imm (Rep.depth rc); reg "rsp"]] ++
  entry_regs_shift (Buffer n) ++ [ins "cmp" "q" [reg "rsp"; mem thread_stack_limit "rdi"]; ins0 "jae" [plt "filc_stack_overflow_failure"]] ++
  callee_save_stores (rc_saves rc) ++ slot_store (rc_cx rc) "rdi" KThread ++ slot_store (rc_cx rc) "rax" KRetbuf.
Lemma entry_split rc p n : pl_return p = Buffer n -> exists rest, rentry_lines rc p = entry_start rc n ++ rest.
Proof. intro R. unfold rentry_lines,entry_start. rewrite R. cbv zeta. eexists. rewrite <- !app_assoc. cbn [app]. reflexivity. Qed.
Lemma context_frame md sy f p rc : Validate.valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some p -> allocated_context sy f p = Some rc ->
  frame_ready rc (root_count (entry_plan f p)).
Proof.
  intros Valid Fn Low Chosen. unfold allocated_context in Chosen. destruct (number_func_blocks _ _) as [[[tm cm] names] count]. destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate].
  injection Chosen as <-. exact (assigned_frame _ _ _ _ _ _ _ _ Valid Fn Low).
Qed.
Lemma step_one l op u v : passes [l] u v -> file_decode code l = Some (Basic op) -> is_ret l = false -> exists h dst, audit_step rt h op u = Some (Continue dst,v).
Proof.
  intros R D Ret. destruct (passes_one _ _ _ R) as (h & pc & o & D' & St). destruct (basic_step _ _ _ _ _ _ _ D Ret St) as [dst A]. eauto.
Qed.
(** The machine u has passed these lines after the entry e. The slots
    [KRetbuf] and [KThread] hold the two words, the old %rbp lies under the
    return address, and bytes outside the new frame are as before. *)
Record area_kept rc e u : Prop := {
  kept_base : get_reg S64 RBP u = Rep.stack e - 8;
  kept_stack : Rep.stack u = Rep.at_slot e (Rep.depth rc);
  kept_old : rd u (Rep.stack e - 8) = get_reg S64 RBP e;
  kept_area : exists d, slot (rc_cx rc) KRetbuf = Some d /\ 8 <= d <= Rep.depth rc /\ rd u (Rep.at_slot e d) = get_reg S64 RDI e;
  kept_thread : exists d, slot (rc_cx rc) KThread = Some d /\ 8 <= d <= Rep.depth rc /\ rd u (Rep.at_slot e d) = get_reg S64 RSI e;
  kept_map : mapped u = mapped e;
  kept_bytes : forall x, ~ Rep.at_slot e (Rep.depth rc) <= x < Rep.stack e -> bytes u x = bytes e x
}.
Lemma frame_store k r R S u v : register r = Some (S64,R) -> get_reg S64 RBP u = S - 8 -> 0 <= S - 8 - k -> 0 <= k -> passes [ins "mov" "q" [reg r; mem (-k) "rbp"]] u v ->
  v = set_bytes (write_at S64 (bytes u) (S-8-k) (get_reg S64 R u)) u.
Proof.
  intros Hr BP Lo K Run. apply (store_run _ _ R _ RBP) in Run; [|exact Hr|reflexivity]. subst v. do 2 f_equal. unfold effective_address. cbn [address_base address_displacement].
  pose proof (get_reg_range S64 RBP u). rewrite BP in *. rewrite wrap_small; lia.
Qed.
Lemma hreg_named h : exists R, register (hreg64 h) = Some (S64,R).
Proof. destruct h; eexists; reflexivity. Qed.
Lemma saves_run S size saves u v : (forall r d, In (r,d) saves -> 8 <= d <= size) -> get_reg S64 RBP u = S - 8 -> size + 8 <= S ->
  passes (callee_save_stores saves) u v -> mapped v = mapped u /\ (forall q, get_reg S64 q v = get_reg S64 q u) /\ forall x, ~ S - 8 - size <= x < S - 8 -> bytes v x = bytes u x.
Proof.
  intros In0 BP Room R. revert u BP R. induction saves as [|[r d] saves IH]; intros u BP R; [inversion R; subst; repeat split|].
  change (callee_save_stores ((r,d)::saves)) with ([ins "mov" "q" [reg (hreg64 r); mem (-d) "rbp"]] ++ callee_save_stores saves) in R. apply passes_app in R as (w & A & B).
  destruct (hreg_named r) as [Q Hq]. destruct (In0 r d (or_introl eq_refl)) as [Lo Hi]. apply (frame_store _ _ _ S _ _ Hq BP) in A; [|lia|lia].
  destruct (IH (fun r d I => In0 r d (or_intror I)) w ltac:(rewrite A; exact BP) B) as (M & G & Y). subst w. split; [exact M|]. split; [exact G|]. intros x X. rewrite Y by exact X.
  cbn [set_bytes bytes]. apply write_bytes_outside. change (x < S-8-d \/ S-8-d+8 <= x). lia.
Qed.
(** Each save has its own aligned word. The induction follows one
    register through the stores, including the stores after its own. *)
Lemma save_cells rc count S saves u v : frame_ready rc count -> Rep.depth rc + 8 <= S ->
  incl saves (rc_saves rc) -> NoDup (map snd saves) -> get_reg S64 RBP u = S - 8 ->
  passes (callee_save_stores saves) u v -> forall r d, In (r,d) (rc_saves rc) ->
  (In (r,d) saves \/ (~ In d (map snd saves) /\ rd u (S-8-d) = get_reg S64 (home_register r) u)) ->
  rd v (S-8-d) = get_reg S64 (home_register r) u.
Proof.
  intros Ready Room. destruct (base_bounds _ _ Ready) as [_ Base]. fold (Rep.depth rc) in Base.
  revert u. induction saves as [|[q k] tail IH]; intros u Sub Unique BP Run r d Pair Have.
  - inversion Run; subst. destruct Have as [[]|[_ H]]. exact H.
  - inversion Unique as [|? ? Fresh Rest]; subst. cbn [snd] in Fresh.
    change (callee_save_stores ((q,k)::tail)) with
      ([ins "mov" "q" [reg (hreg64 q); mem (-k) "rbp"]] ++ callee_save_stores tail) in Run.
    apply passes_app in Run as (w & Store & More).
    destruct (save_bounds _ _ Ready _ _ (Sub _ (or_introl eq_refl))) as [[K Ak] _].
    destruct (save_bounds _ _ Ready _ _ Pair) as [[D Ad] _].
    apply (frame_store _ _ (home_register q) S) in Store; [|destruct q; reflexivity|exact BP|lia|lia].
    subst w. refine (IH _ (fun a A => Sub a (or_intror A)) Rest _ More r d Pair _); [exact BP|].
    destruct Have as [[Eq|Hit]|[Miss Val]]; [|now left|].
    + injection Eq as <- <-. right. split; [exact Fresh|]. rewrite bytes_set_bytes,read_write_at_same. apply wrap_small,get_reg_range.
    + assert (d <> k) by (intros ->; apply Miss; now left).
      right. split; [intro I; apply Miss; now right|]. rewrite bytes_set_bytes,read_write_at_apart; [exact Val|].
      change (size_bytes S64) with 8%nat. pose proof (Z.div_mod d 8 ltac:(lia)). pose proof (Z.div_mod k 8 ltac:(lia)). lia.
Qed.

(** A register that the allocator uses has a saved cell. The other
    callee-saved registers still hold their incoming values. *)
Definition held_saves rc s u :=
  (forall r d, In (r,d) (rc_saves rc) -> rd u (Rep.at_slot s d) = get_reg S64 (home_register r) s) /\
  (forall r, In r callee_saved_hregs -> (forall d, ~ In (r,d) (rc_saves rc)) ->
    get_reg S64 (home_register r) u = get_reg S64 (home_register r) s).

Theorem area_and_saves rc count n e u : frame_ready rc count -> Rep.depth rc + 8 <= Rep.stack e ->
  passes (entry_start rc n) e u -> area_kept rc e u /\ held_saves rc e u.
Proof.
  intros Ready Room R. pose proof (get_reg_range S64 RSP e) as Re. change (get_reg S64 RSP e) with (Rep.stack e) in Re. set (S := Rep.stack e) in *.
  destruct (base_bounds _ _ Ready) as [Cnt Base]. change (cx_size (rc_cx rc)) with (Rep.depth rc) in Base.
  unfold entry_start in R. apply passes_app in R as (u3 & R & R').
  change (passes ([ins "push" "q" [reg "rbp"]] ++ [ins "mov" "q" [reg "rsp"; reg "rbp"]] ++ [ins "sub" "q" [imm (Rep.depth rc); reg "rsp"]]) e u3) in R.
  apply passes_app in R as (u1 & R1 & R). apply passes_app in R as (u2 & R2 & R3).
  destruct (step_one _ Push _ _ R1 eq_refl eq_refl) as (h1 & d1 & A1). cbn [audit_step] in A1. cbv zeta in A1. destruct (accessible _ _ _); [|discriminate]. injection A1 as <- E1.
  change (get_reg S64 RSP e) with S in E1. rewrite (wrap_small S64 (S-8)) in E1 by lia.
  destruct (step_one _ (Ordinary (IMov S64 (SReg RSP) RBP)) _ _ R2 eq_refl eq_refl) as (h2 & d2 & A2). cbn [audit_step step source_value] in A2. injection A2 as <- E2.
  destruct (stack_arith _ _ _ _ (or_introl eq_refl) R3) as (B3 & M3 & S3 & Q3). cbn [String.eqb Ascii.eqb Bool.eqb] in S3.
  apply passes_app in R' as (u5 & R & R'). change (passes ([ins "mov" "q" [reg "rdi"; reg "rax"]] ++ [ins "mov" "q" [reg "rsi"; reg "rdi"]]) u3 u5) in R. apply passes_app in R as (u4 & R4 & R5).
  destruct (step_one _ (Ordinary (IMov S64 (SReg RDI) RAX)) _ _ R4 eq_refl eq_refl) as (h4 & d4 & A4). cbn [audit_step step source_value] in A4. injection A4 as <- E4.
  destruct (step_one _ (Ordinary (IMov S64 (SReg RSI) RDI)) _ _ R5 eq_refl eq_refl) as (h5 & d5 & A5). cbn [audit_step step source_value] in A5. injection A5 as <- E5.
  apply passes_app in R' as (u7 & R & R'). change (passes ([ins "cmp" "q" [reg "rsp"; mem thread_stack_limit "rdi"]] ++ [ins0 "jae" [plt "filc_stack_overflow_failure"]]) u5 u7) in R. apply passes_app in R as (u6 & R6 & R7).
  destruct (step_one _ (CompareStack RSP (mkAddress RDI thread_stack_limit)) _ _ R6 eq_refl eq_refl) as (h6 & d6 & A6). cbn [audit_step CompareStack] in A6. cbv zeta in A6. destruct (accessible _ _ _); [|discriminate]. injection A6 as <- E6.
  destruct (step_one _ Overflow _ _ R7 eq_refl eq_refl) as (h7 & d7 & A7). cbn [audit_step] in A7. destruct (condition_holds _ _); [discriminate|]. injection A7 as <- E7.
  assert (G : forall q, get_reg S64 q u7 = get_reg S64 q u5) by (intro q; rewrite <- E7, <- E6; apply get_reg_set_flags).
  assert (Sp1 : get_reg S64 RSP u1 = S - 8) by (rewrite <- E1, get_set_reg_same by reflexivity; apply wrap_small; lia).
  assert (Bp : get_reg S64 RBP u7 = S - 8).
  { rewrite G, <- E5, get_set_reg_other, <- E4, get_set_reg_other, Q3, <- E2, get_set_reg_same, Sp1 by (discriminate || reflexivity). apply wrap_small. lia. }
  assert (Old : forall q, q <> RSP -> q <> RBP -> get_reg S64 q u3 = get_reg S64 q e) by (intros q N1 N2; rewrite Q3, <- E2, get_set_reg_other, <- E1, get_set_reg_other by assumption; reflexivity).
  assert (Ax : get_reg S64 RAX u7 = get_reg S64 RDI e).
  { rewrite G, <- E5, get_set_reg_other, <- E4, get_set_reg_same, Old by (discriminate || reflexivity). unfold get_reg. apply wrap_wrap. }
  assert (Di : get_reg S64 RDI u7 = get_reg S64 RSI e).
  { rewrite G, <- E5, get_set_reg_same, <- E4, get_set_reg_other, Old by (discriminate || reflexivity). unfold get_reg. apply wrap_wrap. }
  assert (Sp : get_reg S64 RSP u7 = S - 8 - Rep.depth rc).
  { rewrite G, <- E5, get_set_reg_other, <- E4, get_set_reg_other, S3 by discriminate. rewrite <- E2, get_set_reg_other, Sp1 by discriminate. rewrite (wrap_small S64 (Rep.depth rc)) by lia. apply wrap_small. lia. }
  assert (Mm : mapped u7 = mapped e) by (rewrite <- E7, <- E6, <- E5, <- E4; change (mapped u3 = mapped e); rewrite M3, <- E2, <- E1; reflexivity).
  assert (Mb : bytes u7 = write_at S64 (bytes e) (S-8) (get_reg S64 RBP e)) by (rewrite <- E7, <- E6, <- E5, <- E4; change (bytes u3 = write_at S64 (bytes e) (S-8) (get_reg S64 RBP e)); rewrite B3, <- E2, <- E1; reflexivity).
  assert (Homes : forall r, get_reg S64 (home_register r) u7 = get_reg S64 (home_register r) e).
  { intro r. rewrite G, <- E5, get_set_reg_other, <- E4, get_set_reg_other, Old by (destruct r; discriminate). reflexivity. }
  clear E1 E2 E4 E5 E6 E7 G Sp1 B3 M3 S3 Q3 Old R1 R2 R3 R4 R5 R6 R7.
  apply passes_app in R' as (u8 & R8 & R). destruct (saves_run S (Rep.depth rc) _ _ _ ltac:(intros r d I; destruct (save_bounds _ _ Ready _ _ I) as [[W _] _]; lia) Bp ltac:(lia) R8) as (M8 & G8 & B8).
  apply passes_app in R as (u9 & R9 & R10). unfold slot_store,with_slot in R9, R10.
  destruct (slot (rc_cx rc) KThread) as [dt|] eqn:Th; [|destruct (passes_one _ _ _ R9) as (? & ? & ? & D & _); discriminate].
  destruct (slot (rc_cx rc) KRetbuf) as [db|] eqn:Rb; [|destruct (passes_one _ _ _ R10) as (? & ? & ? & D & _); discriminate].
  destruct (word_bounds _ _ Ready _ _ Th) as [Wt At], (word_bounds _ _ Ready _ _ Rb) as [Wb Ab].
  assert (Ne : db <> dt).
  { intros ->. assert (K : KRetbuf = KThread); [|discriminate K]. apply (thread_only _ _ Ready). rewrite Rb. f_equal. unfold thread_offset. now rewrite Th. }
  assert (Apart : db + 8 <= dt \/ dt + 8 <= db) by (pose proof (Z.div_mod db 8 ltac:(lia)); pose proof (Z.div_mod dt 8 ltac:(lia)); lia).
  apply (frame_store _ _ RDI S) in R9; [|reflexivity|rewrite G8; exact Bp|lia|lia]. rewrite G8, Di in R9.
  apply (frame_store _ _ RAX S) in R10; [|reflexivity|rewrite R9; change (get_reg S64 RBP u8 = S - 8); rewrite G8; exact Bp|lia|lia].
  assert (Ax9 : get_reg S64 RAX u9 = get_reg S64 RDI e) by (rewrite R9; change (get_reg S64 RAX u8 = get_reg S64 RDI e); now rewrite G8). rewrite Ax9 in R10.
  assert (Mem : forall x, ~ S - 8 - Rep.depth rc <= x < S - 8 -> bytes u x = bytes u7 x).
  { intros x X. rewrite R10. cbn [set_bytes bytes]. unfold write_at. rewrite write_bytes_outside by (change (x < S-8-db \/ S-8-db+8 <= x); lia). rewrite R9. cbn [set_bytes bytes]. unfold write_at. rewrite write_bytes_outside by (change (x < S-8-dt \/ S-8-dt+8 <= x); lia). now apply B8. }
  split.
  2: { split.
    - intros r d Hit. destruct (save_bounds _ _ Ready _ _ Hit) as [[D Ad] _].
      assert (Away : forall k a, slot (rc_cx rc) k = Some a -> d + 8 <= a \/ a + 8 <= d).
      { intros k a0 K. pose proof (save_only _ _ Ready _ _ Hit k). destruct (word_bounds _ _ Ready _ _ K) as [_ A].
        assert (d <> a0) by congruence. pose proof (Z.div_mod d 8 ltac:(lia)). pose proof (Z.div_mod a0 8 ltac:(lia)). lia. }
      pose proof (Away _ _ Th). pose proof (Away _ _ Rb). unfold Rep.at_slot. fold S.
      rewrite R10,bytes_set_bytes,read_write_at_apart by (change (size_bytes S64) with 8%nat; lia).
      rewrite R9,bytes_set_bytes,read_write_at_apart by (change (size_bytes S64) with 8%nat; lia).
      rewrite <- Homes. exact (save_cells rc count S _ _ _ Ready Room (incl_refl _) (save_unique _ _ Ready) Bp R8 r d Hit (or_introl Hit)).
    - intros r _ _. rewrite R10,R9. change (get_reg S64 (home_register r) u8 = get_reg S64 (home_register r) e). now rewrite G8,Homes. }
  constructor; unfold Rep.at_slot; fold S.
  - rewrite R10. change (get_reg S64 RBP u9 = S - 8). rewrite R9. change (get_reg S64 RBP u8 = S - 8). now rewrite G8.
  - rewrite R10. change (get_reg S64 RSP u9 = S - 8 - Rep.depth rc). rewrite R9. change (get_reg S64 RSP u8 = S - 8 - Rep.depth rc). now rewrite G8.
  - rewrite (read_at_agree S64 (bytes u) (bytes u7)) by (intros i I; change (0 <= i < 8) in I; apply Mem; lia). rewrite Mb, read_write_at_same. apply wrap_small, get_reg_range.
  - exists db. split; [exact Rb|]. split; [lia|]. rewrite R10. cbn [set_bytes bytes]. rewrite read_write_at_same. apply wrap_small, get_reg_range.
  - exists dt. split; [exact Th|]. split; [lia|]. rewrite R10. cbn [set_bytes bytes]. rewrite read_write_at_apart by (change (size_bytes S64) with 8%nat; lia). rewrite R9. cbn [set_bytes bytes]. rewrite read_write_at_same. apply wrap_small, get_reg_range.
  - rewrite R10. change (mapped u9 = mapped e). rewrite R9. change (mapped u8 = mapped e). congruence.
  - intros x X. rewrite Mem by lia. rewrite Mb. apply write_bytes_outside. change (x < S-8 \/ S-8+8 <= x). lia.
Qed.
Theorem area_received rc count n e u : frame_ready rc count -> Rep.depth rc + 8 <= Rep.stack e -> passes (entry_start rc n) e u -> area_kept rc e u.
Proof. intros Ready Room Run. exact (proj1 (area_and_saves rc count n e u Ready Room Run)). Qed.
End Lines.

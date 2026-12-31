(** When the argument registers fill up, the caller must put the
    remaining words on the stack. The adapter copies each word
    through RAX. We show that the callee receives the same words
    regardless of the flags left when the adapter reads a [[lower]]. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import SelectRouting Asm Plan Layout EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64AuditTransfer Amd64AuditDecode Amd64AuditDecodeProof Amd64File Located Gimso SelectRep SelectFile
  Amd64Labels Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard SelectRoutes SelectWire
  SelectMoves SelectSpill SelectOutgoing SelectStubReload SelectRootedReload SelectSnapshotLayout SelectSnapshotLoad
  SelectSnapshotAccess SelectSnapshotKeep SelectSnapshotArgs.
From Backend Require SelectTrace SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition loaded_word w z u := match w with
  | Wf _ (SrcAux _) => read_aux u z
  | _ => set_reg S64 RAX z u end.

Fixpoint written ws zs i u := match ws,zs with
  | w::tail,z::rest => written tail rest (i+1)
      (set_bytes (write_at S64 (bytes u) (stack u+8*i) z) (bare (loaded_word w z u)))
  | _,_ => bare u end.

Definition reserved k u := if pop k >? 0 then set_reg S64 RSP (wrap S64 (stack u - pop k)) (bare u) else bare u.
Definition stacked k ws zs u := written ws zs 0 (reserved k u).

Lemma word_fields w z u : scratch u (loaded_word w z u) /\
  bare (loaded_word w z (bare u)) = bare (loaded_word w z u).
Proof.
  destruct w as [k src]. destruct src; cbn [loaded_word]; try unfold read_aux;
    change (get_reg S64 R13 (bare u)) with (get_reg S64 R13 u); try destruct (get_reg S64 R13 u =? 0).
  all: split; [|reflexivity]; split; [reflexivity|]; split; [reflexivity|]; intros r Ne; destruct r; try reflexivity; contradiction.
Qed.

Lemma written_bare ws zs i u : written ws zs i (bare u) = written ws zs i u.
Proof. destruct ws,zs; try reflexivity. cbn [written]. now rewrite (proj2 (word_fields _ _ _)). Qed.

Lemma write ws zs i u : List.length ws = List.length zs -> Forall (fun z => wrap S64 z = z) zs ->
  let t := written ws zs i u in
  mapped t = mapped u /\ kept_regs u t [RAX] /\
  (forall p, p < stack u+8*i \/ stack u+8*i+8*Z.of_nat (List.length zs) <= p -> bytes t p = bytes u p) /\
  stack_values t (stack u+8*i) zs.
Proof.
  revert ws i u. induction zs as [|z zs IH]; intros [|w ws] i u Len Wide t; try discriminate.
  - repeat split; auto.
  - injection Len as Len. inversion Wide as [|? ? Small Tail]; subst.
    set (p := stack u+8*i). set (v := set_bytes (write_at S64 (bytes u) p z) (bare (loaded_word w z u))).
    destruct (proj1 (word_fields w z u)) as (_ & Map & Reg).
    assert (SP : stack v = stack u) by (apply Reg; discriminate).
    destruct (IH ws (i+1) v Len Tail) as (M & Keep & Same & Words).
    split; [exact (eq_trans M Map)|]. split.
    + intros r Away. unfold t. cbn [written]. rewrite Keep by exact Away. apply Reg. intro E. apply Away. now left.
    + rewrite SP in Same,Words. split.
      * intros q Away. cbn [List.length] in Away. unfold t. cbn [written]. rewrite Same by lia.
        unfold v. cbn [set_bytes bytes write_at]. apply write_bytes_outside. cbn; unfold p; lia.
      * split.
        -- transitivity (read_at S64 (bytes v) p).
           ++ apply read_at_agree. intros j J. change (0 <= j < 8) in J. apply Same. lia.
           ++ unfold v. cbn [set_bytes bytes]. now rewrite read_write_at_same.
        -- replace (p+8) with (stack u+8*(i+1)) by lia. exact Words.
Qed.

Lemma allocate {rt code} (a : addresses rt code) c lo l k u : (k <= 64)%nat -> 496 <= stack u ->
  trace a c lo l (reserve_stack (pop k)) u (fun v => bare v = reserved k u /\
    stack v = stack u - pop k /\ bytes v = bytes u /\ mapped v = mapped u /\ xmm_bits v = xmm_bits u /\ kept_regs u v [RSP]).
Proof.
  intros Fit Range. pose proof (pop_size k Fit) as Size.
  pose proof (reserve_packet a c lo l u (pop k) ltac:(unfold stack_slack; lia) ltac:(lia)) as Run.
  unfold reserved,reserve_stack in *. destruct (pop k >? 0); [|split; [reflexivity|exact Run]].
  destruct Run as [Permit Step]. split; [exact Permit|]. intros h pc. destruct (Step h pc) as (v & Go & Rest).
  exists v. split; [exact Go|]. split; [|exact Rest].
  assert (Fits : fits_signed S32 (pop k) = true) by (apply fits_signed_iff; change (-2147483648 <= pop k < 2147483648); lia).
  assert (Decode : audit_decode (ins "sub" "q" [imm (pop k);reg "rsp"]) =
    Some (Ordinary (IBinary BSub S64 (SImm (pop k)) RSP))).
  { lazy -[fits_signed pop]. now rewrite Fits. }
  unfold file_step in Go. cbn [app ins local_call extra_decode helper_form is_ret] in Go.
  rewrite (audit_decode_sound rt h _ _ u Decode) in Go. injection Go as <-.
  rewrite (wrap_small S64 (pop k)) by (change (0 <= pop k < 2^64); lia). reflexivity.
Qed.

(** ## Executing the stores *)

(** The adapter may branch around a missing [[aux]] array. Both
    paths leave RAX ready for the same store instruction. *)

Definition get w g := match adapter_word true w with
  | (k,Some op) => adapter_load k op g
  | _ => [] end.

Section Stores.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (mode : routing a) (ge : genv) (cut : nat -> bool)
  (rep : function_call -> lconfig -> nat -> machine -> Prop).
Let run := run_by mode FileCall.owned result ge lo cut rep c.
Context (b : Z) (n : nat) (g : string).
Hypothesis Count : (n <= 32)%nat.
Hypothesis Unique : unique_labels code = true.

Lemma load pc s w z : reads c lo l s b n -> fetch s b (lc_mem l) n w z ->
  get_reg S64 R12 s = b -> ((0 < n)%nat -> get_reg S64 R13 s = Amd64Aux.aux_address (Amd64Machine.bytes s) b) ->
  let last := (pc + List.length (get w g))%nat in
  placed_at code pc (get w g) -> (forall j, (pc < j < last)%nat -> cut j = false) ->
  (forall t, scratch s t -> get_reg S64 RAX t = z -> bare t = bare (loaded_word w z s) ->
    run (cut last) l last t) -> run false l pc s.
Proof.
  intros Read Word Base Aux last Here Open Done. unfold last in *. destruct Word as [i k I Kind|i I|].
  - destruct (payload a c lo l s b n Read Count s i ("a",RAX) (or_introl eq_refl) I eq_refl eq_refl Base)
      as (op & suf & args & Eq & Permit & Move). injection Eq as <- <- <-.
    destruct Kind as [->| ->]; apply placed_cons in Here as [Line _].
    all: eapply routed_line; [exact Line|apply ordinary_here; discriminate|exact Permit|intro h; rewrite Move; exists l; split; [apply rt_refl|]].
    all: change (List.length (get _ g)) with 1%nat in Done; rewrite Nat.add_1_r in Done; apply Done;
      [split; [reflexivity|]; split; [reflexivity|]; intros r Ne; now apply get_set_reg_other|
       rewrite get_set_reg_same by reflexivity; apply wrap_small,read_at_range|reflexivity].
  - exact (shadow a c lo l mode ge cut rep s b n Read Count pc s g i I eq_refl eq_refl (Aux ltac:(lia)) Unique Here Open Done).
  - apply placed_cons in Here as [Line _]. eapply routed_line; [exact Line|apply ordinary_here; discriminate| |].
    + eexists. split; [reflexivity|intros p size rights Touch; discriminate].
    + intro h. exists l. split; [apply rt_refl|]. change (List.length (get _ g)) with 1%nat in Done.
      rewrite Nat.add_1_r in Done. change (run (cut (S pc)) l (S pc) (set_reg S64 RAX (get_reg S64 R12 s) s)).
      rewrite Base. apply Done.
      * split; [reflexivity|]. split; [reflexivity|]. intros r Ne. now apply get_set_reg_other.
      * rewrite get_set_reg_same by reflexivity. rewrite <- Base. apply wrap_small,get_reg_range.
      * reflexivity.
Qed.

Context (v : machine).
Hypothesis Mapped : forall t p, backed c t -> limit (call_machine c) - stack_slack <= p ->
  p <= stack (call_machine c) -> accessible S64 p t = true.
Hypothesis Back : backed c v.
Hypothesis Stable : forall u, mapped u = mapped v -> private_change (call_machine c) v u ->
  reads c lo l u b n /\ ((0 < n)%nat -> Amd64Aux.aux_address (Amd64Machine.bytes u) b = Amd64Aux.aux_address (Amd64Machine.bytes v) b) /\
  forall op z, fetch v b (lc_mem l) n op z -> fetch u b (lc_mem l) n op z.

Lemma spill_by ws zs : Forall2 (fetch v b (lc_mem l) n) ws zs ->
  forall pc u i, mapped u = mapped v -> private_change (call_machine c) v u ->
  get_reg S64 R12 u = b -> ((0 < n)%nat -> get_reg S64 R13 u = Amd64Aux.aux_address (Amd64Machine.bytes v) b) ->
  0 <= i -> 8*i + 8*Z.of_nat (List.length zs) <= 496 -> limit (call_machine c) - stack_slack <= stack u ->
  stack u + 8*i + 8*Z.of_nat (List.length zs) <= stack (call_machine c) ->
  let lines := adapter_stack (map (adapter_word true) ws) (slots_from i zs) g in
  let last := (pc + List.length lines)%nat in
  placed_at code pc lines -> (forall j, (pc <= j <= last)%nat -> cut j = false) ->
  (forall t, bare t = written ws zs i u -> run false l last t) -> run false l pc u.
Proof.
  intro Fetch. induction Fetch as [|w z ws zs Word Tail IH]; intros pc u i Map Change Base Aux Low Size Floor High lines last Here Open Done.
  - unfold last,lines in Done. cbn [map adapter_stack List.length] in Done. rewrite Nat.add_0_r in Done. now apply Done.
  - set (rest := adapter_stack (map (adapter_word true) ws) (slots_from (i+1) zs) g).
    assert (Split : lines = (get w g ++ [ins "mov" "q" [reg "rax";mem (8*i) "rsp"]]) ++ rest).
    { destruct Word as [j k J [->| ->]|j J|]; reflexivity. }
    unfold last in *. rewrite Split in Here,Open,Done. rewrite !length_app,!Nat.add_assoc in Open,Done.
    cbn [List.length] in Open,Done,High,Size. apply placed_split in Here as [Chunk Rest].
    rewrite length_app,Nat.add_assoc in Rest. apply placed_split in Chunk as [Load Store]. apply placed_cons in Store as [Line _].
    destruct (Stable u Map Change) as (Reads & Array & Same).
    refine (load pc u w z Reads (Same _ _ Word) Base ltac:(intros N; rewrite Array by assumption; auto) Load ltac:(intros; apply Open; lia) _).
    intros t (B & M & R) Value Exact. rewrite Open by lia.
    assert (SP : stack t = stack u) by (apply R; discriminate).
    assert (Pages : backed c t) by (unfold backed; now rewrite M,Map).
    pose proof (get_reg_range S64 RSP u) as Range. fold (stack u) in Range.
    destruct (write_argument a c lo l t (8*i) ltac:(unfold stack_slack; lia) ltac:(lia) ltac:(lia) ltac:(lia)
      (Mapped t (stack t+8*i) Pages ltac:(lia) ltac:(lia))) as (op & suf & args & Eq & Permit & Move).
    injection Eq as <- <- <-. eapply routed_line; [exact Line|apply ordinary_here; discriminate|exact Permit|]. intro h. rewrite Move,Value,SP,B.
    exists l. split; [apply rt_refl|]. rewrite Open by lia.
    set (next := set_bytes (write_at S64 (bytes u) (stack u+8*i) z) t).
    assert (Pos : stack next = stack u) by exact SP.
    cbn [List.length] in Rest. rewrite Nat.add_1_r in Rest,Done.
    refine (IH _ next (i+1) (eq_trans M Map) _ _ _ ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Rest ltac:(intros; apply Open; unfold rest; lia) _).
    + intros p Away. unfold next. cbn [set_bytes bytes mapped]. unfold write_at. rewrite M,write_bytes_outside by
        (change (p < stack u+8*i \/ stack u+8*i+8 <= p); lia). now apply Change.
    + exact (eq_trans (R R12 ltac:(discriminate)) Base).
    + intros N. exact (eq_trans (R R13 ltac:(discriminate)) (Aux N)).
    + intros out Image. apply Done. cbn [written]. rewrite <- Exact,Image. exact (eq_sym (written_bare ws zs (i+1) next)).
Qed.
End Stores.

Definition spill {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code)
    c lo l mode ge cut rep b n g count unique w md v (ready : SelectRuntime.ready w md c) :=
  spill_by (OutsideStep:=OutsideStep) (result:=result) a c lo l mode ge cut rep b n g count unique v
    (fun t p => SelectTrace.stack_word w md c t p ready).

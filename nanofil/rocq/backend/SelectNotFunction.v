(** A failed function check stops the caller before it reads the
    signature or either entry address. A null [[lower]] takes the
    first branch without even reading an object header. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Emit Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64File Located LocatedAllocation SelectRep SelectFile Gimso
  SelectFragment Amd64Compiled Amd64StaticUsesLines Amd64Survives Amd64Labels Amd64AuditCompiler
  Amd64EmitListing SelectLayout SelectDriver SelectWindows SelectExternal SelectReport SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition reporter := [ins "mov" "q" [reg "rax";reg "rdi"];
  ins "mov" "q" [reg "rcx";reg "rsi"]; ins0 "call" [plt "filc_check_function_call_fail"]].

Lemma report_run {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc l u md :
  FileCall.admitted md c -> limit (call_machine c) <= stack u <= stack (call_machine c) ->
  label_pc code "filc_check_function_call_fail" = None -> lfinal ge lo l (Semantics.Trap NotAFunction) ->
  fragment result a c ge lo (fun _ _ _ => False) reporter pc l u.
Proof.
  intros [table Ready] Range External Final. unfold reporter. cbn [fragment_with].
  do 2 (split; [eexists; split; [reflexivity|intros; discriminate]|];
    intro; exists l; split; [apply rt_refl|]; left; split; [reflexivity|]).
  assert (D : file_decode code (ins0 "call" [plt "filc_check_function_call_fail"]) = Some (Extra (Report (Semantics.Trap NotAFunction)))).
  { unfold file_decode. cbn [local_call helper_form ins0 plt]. now rewrite External. }
  split.
  { eexists. split; [exact D|]. intros addr n need Touch. injection Touch as <- <- <-. left.
    eapply return_slot; [exact Ready|]. change (limit (call_machine c) - 1072 <= stack u <= stack (call_machine c)). lia. }
  intro last. rewrite (reporter_stop a last _ _ _ _ D). exists l. split; [apply rt_refl|exact Final].
Qed.

Lemma handler md os x : force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> In x (items md) -> has_dispatch (pl_blocks (lowered x)) = true ->
  let cx := rc_cx (context x) in
  exists pc, label_pc (output_lines os) (special_label cx "notfn") = Some pc /\
    placed_at (output_lines os) pc reporter /\
    (forall j, (pc <= j < pc + List.length reporter)%nat -> cuts os md j = false).
Proof.
  intros Built Unique X Has cx. destruct (proj1 (tail_listing os md x Built X)) as [post File].
  assert (Split : exists pre rest, allocated_tail (fn x) (lowered x) (context x) =
    pre ++ label (special_label cx "notfn") :: reporter ++ rest).
  { unfold allocated_tail,not_function_block. cbn zeta. rewrite Has.
    match goal with |- exists _ _, (?h ++ ?b ++ ?d ++ _) = _ => exists (h ++ b ++ d) end.
    eexists. unfold reporter. rewrite <- !app_assoc. reflexivity. }
  destruct Split as (pre & rest & Split). rewrite Split in File.
  match type of File with _ = ?prefix ++ _ => set (beginning := prefix ++ pre) end.
  rewrite <- (app_assoc pre) in File. rewrite app_assoc in File. fold beginning in File.
  cbn [app] in File. rewrite <- !app_assoc in File.
  exists (S (List.length beginning)). split; [eapply label_pc_at; [exact Unique|exact File]|]. split.
  - rewrite File. replace (S (List.length beginning)) with (List.length (beginning ++ [label (special_label cx "notfn")]))
      by (rewrite length_app; cbn [List.length]; lia).
    pose proof (placed_in_piece (beginning ++ [label (special_label cx "notfn")]) reporter (rest ++ post)) as Place.
    rewrite <- app_assoc in Place. exact Place.
  - intros j Range. apply (tail_interior os md x Built X). rewrite Split. unfold beginning in Range.
    rewrite !length_app in Range |- *. cbn [List.length]. rewrite !length_app. lia.
Qed.

Local Lemma unequal h x y u : 0 <= x < size_modulus S64 -> 0 <= y < size_modulus S64 ->
  x <> y -> flags (set_flags h (binary_flags BCmp S64 x y) u) ZF = false.
Proof.
  intros X Y Ne. change ((wrap S64 (x-y) =? 0) = false). apply Z.eqb_neq. intro E.
  apply (f_equal (fun v => wrap S64 (v+y))) in E.
  rewrite wrap_add_l,Z.sub_simpl_r,Z.add_0_l,!wrap_small in E by assumption. contradiction.
Qed.

Section Guard.
Context {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (c : function_call)
  (ge : genv) (lo : layout) (l : lconfig) (fail : string) (dst : nat) (Target : label_pc code fail = Some dst).

Definition guard_exit u (t : option target) next v := t = Some (Named fail) /\ next = l /\ stack v = stack u.

Local Ltac plain op := split; [exists (Basic op); split; [reflexivity|intros p z r Touch;
  rewrite file_attempted_basic in Touch; discriminate]|].
Local Ltac advance op := plain (Ordinary op); intro; exists l; split; [apply rt_refl|]; left; split; [reflexivity|].

Variable own : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop.
Lemma reject_ne u v tail pc : stack v = stack u -> flags v ZF = false ->
  fragment_with own result a c ge lo (guard_exit u) (ins0 "jne" [sym fail] :: tail) pc l v.
Proof.
  intros SP Flag. plain (Jump (Some CondNE) fail). intro h.
  assert (Step : file_step a h pc (ins0 "jne" [sym fail]) v = Some (Go dst,v)).
  { change (option_map (fun j => (Go j,v)) (resume_pc code (S pc) (if negb (flags v ZF) then Some fail else None)) = Some (Go dst,v)).
    rewrite Flag. cbn [negb resume_pc]. now rewrite Target. }
  rewrite Step. exists l. split; [apply rt_refl|]. right. exists (Named fail). split; [exact Target|now repeat split].
Qed.

(** Only the nonzero case needs permission to read the header. The
    second test compares its type bits and the last compares its low
    48 bits with the address that arrived in RAX. *)
Definition rejected_with u :=
  let b := get_reg S64 RCX u in let word := read_at S64 (bytes u) (b-8) in
  b <> 0 -> 8 <= b /\ accessible S64 (b-8) u = true /\
    (forall h, permitted own a lo c l (set_flags h (binary_flags BTest S64 b b) u)
      (ins "mov" "q" [mem (-8) "rcx";reg "rdx"])) /\
    (Z.land word special_type_mask <> function_bits \/ get_reg S64 RAX u <> Z.land word aux_pointer_mask).

Lemma reject_with u pc : rejected_with u ->
  fragment_with own result a c ge lo (guard_exit u) (function_check fail) pc l u.
Proof.
  unfold rejected_with. set (b := get_reg S64 RCX u). set (word := read_at S64 (bytes u) (b-8)).
  intro Bad. unfold function_check. advance (IBinary BTest S64 (SReg RCX) RCX).
  plain (Jump (Some CondE) fail). intro h1.
  set (v := set_flags h (binary_flags BTest S64 b b) u).
  assert (Step : file_step a h1 (S pc) (ins0 "jz" [sym fail]) v =
    option_map (fun j => (Go j,v)) (if b =? 0 then label_pc code fail else Some (S (S pc)))).
  { change (option_map (fun j => (Go j,v)) (resume_pc code (S (S pc)) (if flags v ZF then Some fail else None)) =
      option_map (fun j => (Go j,v)) (if b =? 0 then label_pc code fail else Some (S (S pc)))).
    assert (Flag : flags v ZF = (b =? 0)) by (change ((Z.land b b =? 0) = (b =? 0)); now rewrite Z.land_diag).
    rewrite Flag. now destruct (b =? 0). }
  match goal with |- match file_step _ _ _ _ ?t with _ => _ end => change t with v end.
  rewrite Step. destruct (b =? 0) eqn:N.
  { rewrite Target. exists l. split; [apply rt_refl|]. right. exists (Named fail). split; [exact Target|now repeat split]. }
  apply Z.eqb_neq in N. destruct (Bad N) as (Low & Map & Read & Reject).
  exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  split; [apply Read|]. intro h2.
  assert (Load : file_step a h2 (S (S pc)) (ins "mov" "q" [mem (-8) "rcx";reg "rdx"]) v =
    Some (Go (S (S (S pc))),set_reg S64 RDX word v)).
  { unfold file_step. cbn [local_call extra_decode helper_form is_ret].
    assert (Decode : audit_decode (ins "mov" "q" [mem (-8) "rcx";reg "rdx"]) =
      Some (Ordinary (ILoad S64 (mkAddress RCX (-8)) RDX))) by reflexivity.
    rewrite (audit_decode_sound rt h2 _ _ _ Decode). cbn [audit_step Amd64Step.step].
    assert (Addr : effective_address (mkAddress RCX (-8)) v = b-8).
    { change (wrap S64 (b + -8) = b-8). pose proof (get_reg_range S64 RCX u). fold b in H.
      rewrite wrap_small; [ring|lia]. }
    change (accessible S64 (b-8) v = true) in Map. now rewrite Addr,Map. }
  rewrite Load. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  advance (IMov S64 (SImm special_type_mask) RSI).
  advance (IBinary BAnd S64 (SReg RDX) RSI).
  advance (IMov S64 (SImm function_bits) RDI).
  advance (IBinary BCmp S64 (SReg RDI) RSI).
  assert (Fits : 0 <= word < size_modulus S64) by apply read_at_range.
  assert (Mask : forall m, 0 <= m < size_modulus S64 ->
    wrap S64 (wrap S64 (Z.land (wrap S64 (wrap S64 word)) m)) = Z.land word m).
  { intros m M. rewrite !wrap_wrap,(wrap_small _ _ Fits). apply wrap_small,land_range; assumption. }
  destruct (Z.eq_dec (Z.land word special_type_mask) function_bits) as [Tag|Tag].
  2: { apply reject_ne; [reflexivity|]. apply unequal; [apply get_reg_range|apply get_reg_range|].
       change (wrap S64 (wrap S64 (Z.land special_type_mask (wrap S64 (wrap S64 word)))) <> function_bits).
       rewrite Z.land_comm,Mask by (vm_compute; easy). exact Tag. }
  plain (Jump (Some CondNE) fail). intro branch.
  match goal with |- match file_step _ _ ?i ?line ?t with _ => _ end =>
    assert (Pass : file_step a branch i line t = Some (Go (S i),t)) end.
  { match goal with |- file_step _ _ ?i _ ?t = _ =>
      change (option_map (fun j => (Go j,t)) (resume_pc code (S i) (if negb (flags t ZF) then Some fail else None)) = Some (Go (S i),t))
    end.
    match goal with |- context [flags ?t ZF] => assert (Flag : flags t ZF = true) end.
    { change ((wrap S64 (wrap S64 (wrap S64 (Z.land special_type_mask (wrap S64 (wrap S64 word)))) - function_bits) =? 0) = true).
      rewrite Z.land_comm,Mask,Tag,Z.sub_diag by (vm_compute; easy). reflexivity. }
    now rewrite Flag. }
  rewrite Pass. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  advance (IMov S64 (SImm aux_pointer_mask) RSI).
  advance (IBinary BAnd S64 (SReg RSI) RDX).
  advance (IBinary BCmp S64 (SReg RDX) RAX).
  apply reject_ne; [reflexivity|]. apply unequal; [apply get_reg_range|apply get_reg_range|].
  change (get_reg S64 RAX u <> wrap S64 (wrap S64 (Z.land (wrap S64 (wrap S64 word)) aux_pointer_mask))).
  destruct Reject as [BadTag|BadAddr]; [contradiction|]. intro E. apply BadAddr.
  apply (eq_trans E). apply Mask. split; [discriminate|reflexivity].
Qed.
End Guard.
Definition rejected {rt code} (a:addresses rt code) c lo l := rejected_with a c lo l FileCall.owned.
Lemma reject {result : FileCall.exit_contract} {rt code} (a:addresses rt code) c ge lo l fail dst (Target:label_pc code fail = Some dst) u pc :
  rejected a c lo l u -> fragment result a c ge lo (guard_exit l fail u) (function_check fail) pc l u.
Proof. exact (reject_with a c ge lo l fail dst Target FileCall.owned u pc). Qed.

(** The three branches reach the same reporter. No jump passes a
    return point, and the reporter cannot resume the caller. *)
Theorem rejected_call {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md os x {rt} (a : addresses rt (output_lines os))
    hs c ge lo l u pc after :
  let fail := special_label (rc_cx (context x)) "notfn" in let lines := function_check fail in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> has_dispatch (pl_blocks (lowered x)) = true ->
  FileCall.admitted md c -> limit (call_machine c) <= stack u <= stack (call_machine c) ->
  placed_at (output_lines os) pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cuts os md j = false) ->
  lfinal ge lo l (Semantics.Trap NotAFunction) -> rejected a c lo l u ->
  segment FileCall.owned result a hs ge lo (cuts os md) after c false l pc u.
Proof.
  intros fail lines Built Unique X Has Ready Range Here Inside Final Bad.
  destruct (handler md os x Built Unique X Has) as (dst & Target & Place & Interior). fold fail in Target.
  refine (placed_continuation FileCall.owned result a hs c ge lo (cuts os md) after
    (guard_exit l fail u) _ l _ lines pc l u (rt_refl _ _ _) Here eq_refl Inside
    (reject a c ge lo l fail dst Target u pc Bad)).
  intros t next v j _ (-> & -> & SP) At. change (label_pc (output_lines os) fail = Some j) in At.
  rewrite Target in At. injection At as <-. rewrite Interior by (cbn [reporter List.length]; lia).
  refine (placed_segment FileCall.owned result a hs c ge lo (cuts os md) after
    (fun _ _ _ => False) _ l _ reporter dst l v (rt_refl _ _ _) Place eq_refl _ _).
  - intros until j. contradiction.
  - intros j Bounds. apply Interior. lia.
  - eapply report_run; [exact Ready|now rewrite SP|now apply (runtime_external md _ _ Built)|exact Final].
Qed.

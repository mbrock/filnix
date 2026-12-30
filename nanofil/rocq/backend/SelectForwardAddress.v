(** Between a [[check]] and a load, the compiler can reuse a register
    for another value. If the program still needs the pointer after
    the load, the register must still hold its address. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Step
  Amd64Asm Amd64Flow Amd64File Amd64AllocatedHome Amd64StaticUsesLines Amd64LoopGuard Amd64LoopAttempt Located LocatedAllocation
  LocatedLive LocatedNeed Gimso SelectRep SelectDriver SelectFragment SelectRetained SelectRuntime
  SelectScalar SelectFootprint SelectFile SelectMoves SelectAccessSetup SelectALU
  Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof Amd64Reused.
From Backend Require Import SelectRouting SelectAccessSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The processor needs the [[lower]] as well as the address for a
    pointer load. The live pointer supplies both words even when the
    allocator puts the address in a stack slot. *)
Lemma forward_home w md K m ro u fr n ptr d :
  let f := lf_fn fr in let pm := lo_place (layout_of md) f in
  demands w md K m ro u fr (get_reg S64 RBP u) [] ->
  In (n,P) (function_temps f) -> (forall k, In (n,k) (function_temps f) -> k = P) ->
  needed f (lf_at fr) n -> lookup n (view pm (lf_store fr)) = Some (WPtr ptr) ->
  pm_lower pm n = HSlot d -> read_temp pm (lf_store fr) n P = Some (WPtr ptr) /\
  lower_on K m ro u (word_at u (get_reg S64 RBP u-d)) (ptr_cap ptr).
Proof.
  intros f pm Roots Member Unique Need Input Slot.
  assert (Inventory : pm_temps pm = function_temps f) by (unfold pm,layout_of; apply allocated_inventory).
  assert (Read : read_temp pm (lf_store fr) n P = Some (WPtr ptr)).
  { rewrite <- Input. symmetry. apply view_read.
    - rewrite Inventory. exact (in_map fst _ _ Member).
    - intros k Kind. rewrite Inventory in Kind. now rewrite (Unique _ Kind). }
  split; [exact Read|].
  exact (proj1 (home_evidence _ _ _ _ _ _ _ (Roots n ptr Member Need ltac:(simpl; tauto) Read d Slot))).
Qed.

(** A pointer load needs the original lower in RCX even when it reads
    a field farther into the object. The addition changes RAX and the
    flags but leaves RCX and all the allocated homes alone. *)
Lemma adjust_address_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep c l u pc base off tail :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let next := (pc + List.length (offset_lines off))%nat in
  fits_signed S32 off = true -> get_reg S64 RAX u = base ->
  placed_at code pc (offset_lines off ++ tail) -> cut next = false ->
  (forall v, placed_at code next tail -> unchanged u v RAX -> get_reg S64 RAX v = raw_address base off ->
    get_reg S64 RCX v = get_reg S64 RCX u -> run false l next v) -> run false l pc u.
Proof.
  intros run next Fits <- Here Open Next. unfold next,offset_lines in *. destruct (off =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. subst off. cbn [List.length] in Next. rewrite Nat.add_0_r in Next.
    apply (Next u); [exact Here|now repeat split| |reflexivity].
    unfold raw_address. rewrite Z.add_0_r,Z.mod_small by apply get_reg_range. reflexivity.
  - cbn [List.length] in Next,Open. rewrite Nat.add_1_r in Next,Open.
    destruct (placed_tail _ _ _ _ Here) as [At Rest].
    assert (Decode : audit_decode (ins "add" "q" [imm off;reg "rax"]) = Some (Ordinary (IBinary BAdd S64 (SImm off) RAX))).
    { lazy -[fits_signed]. now rewrite Fits. }
    eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
    + exists (Basic (Ordinary (IBinary BAdd S64 (SImm off) RAX))). split.
      * exact (f_equal (option_map Basic) Decode).
      * intros p n r T. rewrite file_attempted_basic in T. discriminate.
    + intro h. unfold ins in Decode. unfold file_step. cbn [app ins local_call extra_decode helper_form is_ret].
      rewrite (audit_decode_sound rt h _ _ u Decode).
      cbn [imm reg audit_step Amd64Step.step binary_writes advance_file next_pc resume_pc option_map].
      exists l. split; [apply rt_refl|]. rewrite Open. apply Next; [exact Rest| | |].
      * split; [reflexivity|]. split; [reflexivity|]. intros r _ Ne. now rewrite get_reg_set_flags,get_set_reg_other.
      * cbn [source_value binary_value]. rewrite get_reg_set_flags,get_set_reg_same by reflexivity.
        now rewrite wrap_wrap,wrap_add_r.
      * now rewrite get_reg_set_flags,get_set_reg_other by discriminate.
Qed.

(** A register supplies the base and the processor adds the offset in
    one instruction. A spilled base takes a separate load before the
    addition. Both sequences leave the address in RAX. *)
Definition scalar_address rc p off := match nm_find p (rc_reg rc) with
  | Some src => [ins "lea" "q" [Layout.mem off (hreg64 src);reg "rax"]]
  | None => rload rc (Tmp p) L "a" ++ offset_lines off end.

Lemma forward_move_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code} (a : addresses rt code) (mode : routing a) ge lo cut rep c l next u pc rc p base off tail :
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let lines := scalar_address rc p off ++ tail in
  fits_signed S32 off = true -> placed_at code pc lines -> lreachable ge lo l next -> tail <> [] ->
  (forall i, (pc < i < pc + List.length lines)%nat -> cut i = false) ->
  (forall src, nm_find p (rc_reg rc) = Some src -> get_reg S64 (home_register src) u = base) ->
  moves a c lo l u (rload rc (Tmp p) L "a") (set_reg S64 RAX base u) -> raw_address base 0 = base ->
  (forall i v, (pc < i)%nat -> (pc + List.length lines = i + List.length tail)%nat -> placed_at code i tail ->
    unchanged u v RAX -> get_reg S64 RAX v = raw_address base off -> run false next i v) ->
  run false l pc u.
Proof.
  intros run lines Fits Here Path More Inside Address Move Small Next.
  assert (Pos : (0 < List.length tail)%nat) by (destruct tail; [contradiction|simpl; lia]).
  unfold lines,scalar_address in *. destruct (nm_find p _) as [src|] eqn:Reg.
  - specialize (Address src eq_refl). subst base.
    destruct (displaced_move a c lo l u src off Fits) as (op & suf & args & Line & Permit & Step).
    injection Line as <- <- <-. destruct (placed_tail _ _ _ _ Here) as [At Rest].
    eapply routed_line; [exact At|apply ordinary_here; discriminate|exact Permit|]. intro h. rewrite Step. exists next. split; [exact Path|].
    cbn [app List.length] in Inside,Next. rewrite Inside by lia. apply Next; [lia|lia|exact Rest| |].
    + split; [reflexivity|]. split; [reflexivity|]. intros. now rewrite get_set_reg_other.
    + rewrite get_set_reg_same by easy. apply wrap_wrap.
  - destruct Move as (op & suf & args & Line & Permit & Step). rewrite Line in Here,Inside,Next.
    pose proof (word_load_stays a mode rc (Tmp p) "a") as Local. rewrite Line in Local.
    cbn [app List.length] in Here,Inside,Next. rewrite length_app in Inside,Next.
    destruct (placed_tail _ _ _ _ Here) as [At Rest].
    eapply routed_line; [exact At|exact (Local _ (or_introl eq_refl) u)|exact Permit|]. intro h. rewrite Step. exists next. split; [exact Path|].
    rewrite Inside by lia. refine (adjust_address_by a mode ge lo cut rep c next _ (S pc) base off tail Fits _ Rest _ _).
    + rewrite get_set_reg_same by easy. unfold raw_address in Small. now rewrite Z.add_0_r in Small.
    + apply Inside. lia.
    + intros v Payload [Bytes [Map Keep]] Exact _. apply Next; [lia|lia|exact Payload| |exact Exact].
      split; [exact Bytes|]. split; [exact Map|]. intros r Obs Ne. now rewrite Keep,get_set_reg_other.
Qed.

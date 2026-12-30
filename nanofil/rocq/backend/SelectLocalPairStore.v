(** A local pointer store writes the [[lower]] before it reads
    the address. A spilled address must survive that first write. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Maps.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64File Amd64Flow Amd64Procedure Amd64AuditEffect Located SelectRep
  SelectTerms Amd64AllocatedHome SelectMoves SelectReturn SelectSpill SelectLet SelectFragment SelectLocalPayload.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition pair_stored u p q x lw :=
  let v := set_bytes (write_at S64 (bytes u) q lw) (set_reg S64 RCX lw u) in
  set_bytes (write_at S64 (bytes v) p (wrap S64 x)) (set_reg S64 RSI (wrap S64 x) v).

Lemma write_pair {rt code} (a : addresses rt code) c lo l rc s u p q src x lw :
  within c s ->
  exit_area rc s u -> get_reg S64 RBP u = stack s - 8 -> pair_input rc s u src x lw ->
  (forall n d, src = Tmp n -> nm_find n (rc_reg rc) = None -> slot (rc_cx rc) (KTmp n) = Some d ->
    at_slot s d + 8 <= q \/ q + 8 <= at_slot s d) ->
  get_reg S64 RAX u = p -> get_reg S64 RDX u = q ->
  accessible S64 p u = true -> accessible S64 q u = true ->
  (forall v, FileCall.owned c (lc_mem l) v p 8 Write) -> (forall v, FileCall.owned c (lc_mem l) v q 8 Write) ->
  trace a c lo l (flat_map (local_store_eff_lines rc src) [LowerWrite;AddressWrite]) u
    (eq (pair_stored u p q x lw)).
Proof.
  intros Bounds Area BP Input Apart P Q A B OwnP OwnQ.
  set (t := set_reg S64 RCX lw u). set (v := set_bytes (write_at S64 (bytes u) q lw) t).
  set (z := set_reg S64 RSI (wrap S64 x) v).
  assert (Lower : moves a c lo l u (rlower_load rc src "rcx") t /\ wrap S64 lw = lw).
  { destruct src as [n|num|]; [| |contradiction].
    - destruct Input as [_ (d & Slot & Range & Cell)]. unfold rlower_load,lower_load,slot_load,with_slot. rewrite Slot.
      split; [exact (read_saved_at a c lo l rc s u Bounds Area u d "rcx" RCX lw Range eq_refl BP eq_refl (eq_sym Cell))|].
      rewrite Cell. apply wrap_small,read_at_range.
    - destruct Input as [_ ->]. split; [|reflexivity]. eapply decoded_move with (i:=IMov S64 (SImm 0) RCX);
        [auto|reflexivity|intros; discriminate|reflexivity]. }
  destruct Lower as [Load Small].
  assert (First : moves a c lo l t [ins "mov" "q" [reg "rcx";mem 0 "rdx"]] v).
  { assert (At : effective_address (mkAddress RDX 0) t = q).
    { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range. exact Q. }
    eapply decoded_move with (i:=IStore S64 RCX (mkAddress RDX 0)); [auto|reflexivity| |].
    - intros addr n r Touch. injection Touch as <- <- <-. rewrite At. apply OwnQ.
    - intro h. cbn [Amd64Step.step]. rewrite At. change (accessible S64 q t) with (accessible S64 q u). rewrite B.
      unfold t. rewrite get_set_reg_same,Small by reflexivity. reflexivity. }
  assert (Address : moves a c lo l v (rload rc src L "si") z).
  { destruct src as [n|num|]; [| |contradiction].
    - destruct Input as [Addr _]. cbn [rload class_half]. destruct (nm_find _ _) as [r|] eqn:Place.
      + unfold z. rewrite Addr. eapply decoded_move with (i:=IMov S64 (SReg (home_register r)) RSI);
          [auto|destruct r; reflexivity|intros; discriminate|].
        intro h. unfold get_reg. rewrite wrap_wrap. destruct r; reflexivity.
      + destruct Addr as (d & Slot & Range & Cell). unfold with_slot,z. rewrite Slot,Cell.
        rewrite wrap_small by apply read_at_range. apply (read_saved_at a c lo l rc s u Bounds Area v d "rsi" RSI _ Range eq_refl BP eq_refl).
        apply bytes_agree. intros i I. change (0 <= i < 8) in I. specialize (Apart n d eq_refl Place Slot).
        unfold v,write_at. cbn [bytes set_bytes]. rewrite write_bytes_outside; [reflexivity|].
        change (at_slot s d+i < q \/ q+8 <= at_slot s d+i). lia.
    - destruct Input as [-> _]. exact (constant a c lo l v num false "rsi" "esi" RSI eq_refl eq_refl). }
  assert (Last : moves a c lo l z [ins "mov" "q" [reg "rsi";mem 0 "rax"]] (pair_stored u p q x lw)).
  { assert (At : effective_address (mkAddress RAX 0) z = p).
    { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range. exact P. }
    eapply decoded_move with (i:=IStore S64 RSI (mkAddress RAX 0)); [auto|reflexivity| |].
    - intros addr n r Touch. injection Touch as <- <- <-. rewrite At. apply OwnP.
    - intro h. cbn [Amd64Step.step]. rewrite At. change (accessible S64 p z) with (accessible S64 p u). rewrite A.
      unfold z. rewrite get_set_reg_same,wrap_wrap by reflexivity. reflexivity. }
  cbn [flat_map local_store_eff_lines]. rewrite app_nil_r,<- app_assoc.
  eapply trace_app with (mid:=eq t); [eapply trace_move; [exact Load|reflexivity]|]. intros y <-.
  eapply trace_app with (mid:=eq v); [eapply trace_move; [exact First|reflexivity]|]. intros y <-.
  eapply trace_app with (mid:=eq z); [eapply trace_move; [exact Address|reflexivity]|]. intros y <-.
  eapply trace_move; [exact Last|reflexivity].
Qed.

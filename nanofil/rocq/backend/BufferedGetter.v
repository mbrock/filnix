(** A [[getter]] can initialize a global while its caller is running
    on arguments from a packet. The helpers borrow no stack arguments,
    but the collector must still find the caller's original roots. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectFootprint Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Amd64AuditRegisters Amd64AuditTransfer
  Located Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectHelper SelectCold Amd64GetterCold
  SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require SelectGetter BufferedOrigin BufferedEvent PacketTransfer ImageOrigin PacketRoot.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Getter.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.

(** The helpers preserve the physical loan. The caller still owns the
    roots that the collector traced before publishing the address. *)
Definition result w i c l K ro u g flag t :=
  SelectCold.intact w (PacketTransfer.physical c) u t /\ frame_unchanged (registered_frame w) u t /\
  word_at t (top u + 8) = SelectHelper.passed u /\ lock_state w (bytes t) (tls (call_machine c)) = released /\
  SelectRuntime.published t g /\ reg64_at t RAX = payload_base g /\ reg64_at t RDX = payload_base g /\
  exists K' ro' arrays', SelectGetter.growth (lc_mem l) K K' ro ro' /\
    retained_on w (program (files i)) c l t K' ro' arrays' /\ K' (global_id (payload_base g)) /\
    ro' (global_id (payload_base g)) = flag.

(** The caller supplies the binding saved at entry. An object with a
    relocation could call another getter, so this rule excludes it. *)
Definition request w c how i j n u receive :=
  BufferedOrigin.buffered c = true /\ BufferedOrigin.source w (program (files i)) c how /\
  exists l K ro arrays g flag,
    data_binding files w i j n g /\ imported_data w n = Some (g,flag) /\
    FunctionImage.no_relocations files j n flag /\ miss u g /\ FunctionImage.room c u /\
    retained_on w (program (files i)) c l u K ro arrays /\ SelectCold.entry_roots w c l K u /\
    receive = result w i c l K ro u g flag.

(** When the fixed adapter is excluded, only a variadic adapter can have received
    a packet. The original rule already uses its physical loan. *)
Lemma ordinary w c i j n u receive : BufferedOrigin.fixed_buffer c = false -> request w c BufferedOrigin.ordinary i j n u receive ->
  getter_request files w c i j n (ins0 "call" [plt (getter_symbol (name_text n))]) u receive.
Proof.
  intros PlainEntry (Buf & Src & l & K & ro & arr & g & flag & Data & Import & Plain & Miss & Room & State & Roots & ->).
  cbn [BufferedOrigin.source] in Src. rewrite PlainEntry in Src.
  assert (Adapter : PacketRoot.adapter c = true).
  { destruct (PacketRoot.adapter c); [reflexivity|].
    rewrite (BufferedEvent.fixed _ _ _ Src) in Buf. discriminate. }
  replace (result w i c l K ro u g flag) with (cold_result files w i c l K ro u g flag).
  - eapply getter_cold_request; [reflexivity|exact Src|eassumption..].
  - unfold cold_result, ImageOrigin.lender. rewrite Adapter. reflexivity.
Qed.
End Getter.

(** A function pointer can pass the fast signature test even when the
    caller and callee use different integer widths. We show that the
    register values represent the converted arguments and use the
    machine step to record the actual call in the image history. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine Steps.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
 Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectContext
 SelectFramedSafety SelectImport SelectCrossEdge FunctionImage ImageViews Amd64LoopGuard SelectReservation
 SelectRetained SelectInstall SelectStack SelectCall SelectReturn ImageExtended HitMachine.
From Backend Require SelectCrossMap SelectCrossCaller SelectMixed SelectMixedWire SelectIndirectWords
 SelectMap LinkedIR BufferedOrigin FastEvent Hit.
Import ListNotations SelectImport SelectContext.
Local Open Scope Z_scope.

(** Each pointer argument must refer to a root that survives the call. *)
Definition roots_at w F v m := home_lower w (SelectCrossMap.live w (kept F) v m) m (readonly F) v.

(** The caller protects its frame before the callee binds its arguments. *)
Definition protected w F m v := let base := outer F in
 limit v - stack_slack + 8 <= stack v /\ stack v mod 16 = 8 /\
 (forall x, loan F x -> mapped v x = mapped base x) /\ limit v = limit base /\ tls v = tls base /\
 stack v < stack base /\ SelectContext.retained w base m v (kept F) (readonly F) (arrays F) /\
 lock_state w (bytes v) (tls v) = released /\ linked_prefix v (top_link base base) (top_link base v) (links F) /\
 typed (saved F) w (kept F) m (readonly F) v /\ separated (saved F) (kept F) m (arrays F) v /\
 LocatedMemory.canonical_memory m /\ Runtime.objects_fit (m_regions m) /\ Runtime.freed_empty (m_regions m).

(** The packet starts above the saved return address. Each stack input
    must fit below the original caller's stack pointer. *)
Lemma packet w F s b m u k rc parent before e xs zs :
 let v := push_address u k in let R := roots_at w F v m in let f := callee b in
 Hit.good s f -> protected w F m v -> caller_pc v = continuation F -> wire F = args_of f ->
 stack v + 8 + SelectReservation.reservation (Abi.fast_params (fn_params f)) <= stack (outer F) ->
 SelectMixed.mixed rc parent before e R (site_args s) xs zs ->
 SelectMixedWire.packet (Abi.fast_args (site_args s)) zs v (stack v+8) ->
 exists ys, let c := invoke b ys m u k in
 indirect_call_conv f (site_result s) (site_args s) xs = Some (Converted ys None) /\
 SelectCrossMap.argument_sources w F c /\ entered F w c.
Proof.
 intros v R f Good
  (Low & Align & Back & Limit & TLS & Strict & Heap & Lock & Prefix & Typed & Sep & Canon & Fit & Freed) PC Wire Space Given Send.
 pose proof (Hit.words _ _ Good) as Match.
 destruct (SelectIndirectWords.fast_values _ _ _ _ _ _ _ _ _ _ Given (Hit.supported _ _ Good)
   (Hit.returns _ _ Good) (Hit.compatible _ _ Good) Match) as (ys & Conv & Sent).
 exists ys. split;[exact Conv|].
 set (a := Amd64AuditWorld.World v m (readonly F) (fun _ => CNone)).
 assert (Wide : Forall (fun z => wrap S64 z = z) zs).
 { clear -Given. induction Given; constructor;try assumption;[apply wrap_wider;destruct half;cbn;lia|apply wrap_wrap|now constructor]. }
 pose proof (SelectIndirectWords.packet_words a _ _ _ _ _ _ _ _ f Given Match Send) as Read.
 pose proof (SelectIndirectWords.entry_words a _ R _ _ _ Sent (fun _ _ H => H) Wide Read) as [Classes Paired].
 split;[apply SelectCrossCaller.paired_sources;exact Paired|].
 split;[exact PC|]. split;[exact Low|]. split;[exact Align|]. split;[exact Back|]. split.
 { right. intros idx Stack. destruct (SelectMixedWire.wire_layout (Abi.fast_params (fn_params f))) as (_ & _ & _ & _ & Slots).
   specialize (Slots idx Stack).
   change (limit v - stack_slack <= stack v + 8 + 8*idx /\ stack v + 16 + 8*idx <= stack (outer F)). lia. }
 split;[exact Limit|]. split;[exact TLS|]. split;[exact (Z.lt_le_incl _ _ Strict)|]. split;[exact Heap|].
 split;[exact Lock|]. split;[exact Prefix|]. split;[exact Typed|]. split;[exact Sep|]. split;[exact Canon|].
 split;[exact Fit|]. split;[exact Freed|]. split;[exact Classes|].
 assert (More:forall lw cap, R lw cap -> home_lower w (kept F) m (readonly F) v lw cap).
 { intros lw cap Root. eapply home_change;[exact Root|reflexivity|intros b0 [H _];auto|intros h i [H _];exact H|auto|intros x _;auto]. }
 unfold packet_at. cbn zeta. rewrite Wire. exact (proj2 (SelectIndirectWords.entry_words a _ _ _ _ _ Sent More Wide Read)).
Qed.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable owner : name -> option id.
Variable V : @views count.
Variable locate : Z -> option (id * nat).
Variable rel : id -> string -> option Z.
Variable L : LinkedIR.links.
Variable i : id.
Let A := files i.

(** The chosen binding fixes the callee and the return address. The
    saved caller keeps its original arguments and its entry convention. *)
Theorem produce exact names D origin how p u h j q v s cfg tag K ro F thread B rc parent before xs zs :
 let w := active_world V i D in let m := c_mem cfg in let k := address_of (addr A) (S p) in
 let n := site_name s in let args := site_args s in
 built A -> built (files j) -> Hit.agreement files owner V i L -> Hit.complete V i names ->
 Hit.check files owner V locate i exact names (site_result s) args = true ->
 honest w (rt A) -> image_zero locate i w -> represents_memory w u m -> home_lower w K m ro u (get_reg S64 RSI u) (Fn n) ->
 BufferedOrigin.source w (program A) origin how -> BufferedOrigin.reaches_from how (LinkedIR.E_link L) (env A) origin cfg ->
 indirect_site (env A) cfg s -> Abi.call_signature (site_result s) args = Some tag ->
 word_at u (get_reg S64 RSI u + function_object_signature) = tag ->
 nth_error (code A) p = Some fast_line -> FastEvent.result_guard (code A) p args ->
 step files locate rel i p h fast_line u = Some (next j q (Some (into i p u j q)),v) ->
 SelectMixed.mixed rc parent before (fr_env (c_frame cfg)) (roots_at w F v m) args xs zs ->
 SelectMixedWire.packet (Abi.fast_args args) zs v (stack v+8) ->
 continuation F = k -> outer F = call_machine origin -> loan F = BufferedOrigin.lent origin ->
 protected w F m v -> surviving (outer F) v -> SelectCrossMap.rows w (program A) (outer F) v (top v) ->
 SelectMap.outer_mapped (outer F) v ->
 (forall b, table A n = Some b -> wire F = args_of (callee b) /\
   stack v + 8 + SelectReservation.reservation (Abi.fast_params (fn_params (callee b))) <= stack (outer F) /\ forall ys, let c := invoke b ys m u k in
   valid_context w F c /\ registered_at w thread c F B) ->
 globals files V m -> (forall f, In (IFunc f) (program (files j)) -> local_objects f = []) ->
 exists b ys, let c := invoke b ys m u k in table A n = Some b /\ call_machine c = v /\
 indirect_call_conv (callee b) (site_result s) args xs = Some (Converted ys None) /\
 compatible_result (fn_ret (callee b)) (Abi.result_ret (site_result s)) /\
 FastEvent.fast_ask L w A (files j) origin how s b xs ys m p u F thread B q /\
 FastEvent.fast files locate rel V L i p u j q D origin how B c (FastEvent.fast_receives L A (files j) w B F c k s xs m) /\
 entry_facts files V j c.
Proof.
 intros w m k n args Built Dest Agree Complete Check Honest Zero Rep Root Source Reach Site Sig Match Line Code Step Given Send Cont Out Loan Protected Past Rows Pages Register G Flat.
 destruct (HitMachine.target files locate rel i owner L V exact names D p u h j q v s tag K ro m
   Agree Complete Check Honest Zero Rep Root Sig Match Step)
   as (Foreign & Bound & Push & Ne & Pin & Obj & Access & b & Table & Found & Route & Symbol & Addr & Good).
 destruct (Register b Table) as (Wire & Space & Reg). change (v = push_address u k) in Push. subst v.
 destruct (packet w F s b m u k _ _ _ _ _ _ Good Protected ltac:(rewrite Cont;apply saved_address;exact Bound) Wire Space Given Send)
  as (ys & Conv & Sources & Entry).
 destruct (Reg ys) as [Context Registered].
 exists b,ys. split;[exact Table|]. split;[reflexivity|]. split;[exact Conv|]. split;[exact (Hit.compatible _ _ Good)|].
 assert (Ask : FastEvent.fast_ask L w A (files j) origin how s b xs ys m p u F thread B q).
 {
   split;[exact (Hit.matched _ _ Good)|]. split;[exact (Hit.named _ _ Good)|]. split;[exact (Hit.not_free _ _ Good)|].
   split;[exists cfg;split;[exact Reach|];split;[reflexivity|];split;[exact Site|exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ (env A) Given)]|].
   split;[exact Table|]. split;[exact Found|]. split;[exact Route|].
   rewrite Addr in Obj.
   split;[exists tag;split;[exact Sig|];split;[exact Symbol|];split;[exact Pin|];split;[exact Obj|exact Match]|].
   split;[exact Access|]. split;[exact Addr|]. split;[exact Conv|]. split.
   + split;[exact Cont|]. split;[exact Bound|]. split;[exact Context|]. split.
     * split;[|exact Sources]. split;[exact (proj1 Built)|]. split;[exact Source|]. split;[exact Out|]. split;[exact Loan|].
       rewrite <- Out. split;[exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Protected))))))|]. exact (conj Past (conj Rows Pages)).
     * exact (conj Line (conj Wire Entry)).
   + exact (conj Code (conj Registered (Hit.scalar _ _ Good))).
 }
 split;[exact Ask|]. split;[exact (FastEvent.fast_push files locate rel V L i D origin how p u j q s b xs ys m F thread B Foreign Ask)|].
 split;[|exact G]. apply room_of_requirements with (D:=B). apply flat_locals;[|exact Flat]. apply Flat.
   rewrite <- (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 Dest))))). exact (find_fn_in _ _ _ Found).
Qed.
End Image.

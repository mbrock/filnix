(** The [[phi]] scheduler treats stack slots as independent words.
    The processor sees bytes instead. We check that every slot belongs
    to the current frame and that a store leaves all other aligned
    words intact. This lets us follow a cycle through RCX even when
    the processor uses RAX to copy between slots. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Maps Syntax Semantics.
From Backend Require Import Asm Layout Emit Regs RegsProof Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64StaticUsesLines Amd64File
  Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectMoves SelectStack SelectSpill SelectCarry
  SelectGoto SelectPhiLiteral SelectMemoryALU SelectFlightInputs SelectLet.
From Backend Require SelectHomes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive transfer :=
| Copy (half : bool) (src dst : pm_reg_id)
| Load (half : bool) (off : Z) (dst : pm_reg_id)
| SetInt (half absolute : bool) (n : Z) (dst : pm_reg_id)
| Save (src : pm_reg_id) (off : Z)
| SetSlot (n off : Z).

Definition instruction t := match t with
  | Copy h r q => ins "mov" (class_suffix h) [reg (spelling h r);reg (spelling h q)]
  | Load h d q => ins "mov" (class_suffix h) [Layout.mem (-d) "rbp";reg (spelling h q)]
  | SetInt h abs n q => ins (if abs then "movabs" else "mov") (class_suffix h) [imm n;reg (spelling h q)]
  | Save r d => ins "mov" "q" [reg (spelling false r);Layout.mem (-d) "rbp"]
  | SetSlot n d => ins "mov" "q" [imm n;Layout.mem (-d) "rbp"] end.

Definition parse ln := match ln with
  | Ins op (Some suf) [src;OReg dst] =>
    let h := String.eqb suf "l" in
    match pm_reg_id_at h dst with
    | Some q => match src with
      | OReg r => option_map (fun x => Copy h x q) (pm_reg_id_at h r)
      | OMem (LInt d) _ => Some (Load h (-d) q)
      | OImm (ELit (LInt n)) => Some (SetInt h (String.eqb op "movabs") n q)
      | _ => None end
    | _ => None end
  | Ins _ _ [src;OMem (LInt d) _] => match src with
    | OReg r => option_map (fun x => Save x (-d)) (pm_reg_id_at false r)
    | OImm (ELit (LInt n)) => Some (SetSlot n (-d))
    | _ => None end
  | _ => None end.

Definition present pm h := match h with HGhost _ _ => false | _ =>
  existsb (fun nk => SelectHomes.same_home (pm_home pm (fst nk)) h ||
    (class_eqb (snd nk) P && SelectHomes.same_home (pm_lower pm (fst nk)) h)) (pm_temps pm) end.

Lemma present_ok sy f pl rc s u : let pm := allocated_placement f pl rc in
  allocated_context sy f pl = Some rc -> frame_slots pm rc s u ->
  forall h, present pm h = true -> available rc s u h.
Proof.
  intros pm Ctx Free h H. assert (Owner : exists n k, In (n,k) (pm_temps pm) /\ occupies pm n k h).
  { unfold present in H. destruct h; try discriminate.
    all: apply existsb_exists in H as ([n k] & T & Hit); exists n,k; split; [exact T|];
      apply orb_true_iff in Hit as [Home|Low]; [left;symmetry;now apply SelectHomes.same_home_eq|];
      apply andb_true_iff in Low as [K L]; right; split; [destruct k;discriminate || reflexivity|symmetry;now apply SelectHomes.same_home_eq]. }
  destruct Owner as (n & k & T & Occ). destruct h as [r|off|]; [|exact (Free n k off T Occ)|discriminate].
  destruct Occ as [E|[_ E]].
  - cbn [pm allocated_placement pm_home] in E. unfold temp_home,key_pm_loc in E. destruct (has_home _ _ _); [|discriminate].
    destruct (nm_find n _) as [q|] eqn:R; [injection E as <-; exact (saved_destination _ _ _ _ _ _ Ctx R)|].
    destruct (slot _ _); discriminate.
  - cbn [pm allocated_placement pm_lower] in E. unfold lower_home in E. destruct (has_home _ _ _); [|discriminate].
    destruct (slot _ _); discriminate.
Qed.
Definition writable pm r := match r with PrHReg q => present pm (HReg q) | _ => true end.
Definition check pm t := match t with
  | Copy _ _ q => writable pm q
  | Load _ d q => present pm (HSlot d) && writable pm q
  | SetInt h abs n q => negb (h && abs) && (if abs then wide_immediate_fits n else immediate_fits (width h) n) && writable pm q
  | Save _ d => present pm (HSlot d)
  | SetSlot n d => immediate_fits S64 n && present pm (HSlot d) end.
Definition checked pm ln := match parse ln with
  | Some t => if same_lines [ln] [instruction t] then check pm t else false
  | None => false end.

Definition follows s m u := tracks m u /\ forall d, d mod 8 = 0 -> pm_slot m d = contents s u d.

Section Transfer.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (pm : placement) (rc : rctx) (s : machine) (Bounds : within c s).

Definition done u m v := frame rc s v /\ mapped v = mapped u /\ local_bytes s u v /\ follows s m v.

Lemma put_reg u m h r x : frame rc s u -> follows s m u ->
  (forall q, r = PrHReg q -> available rc s u (HReg q)) ->
  done u (pm_set_reg m r (wrap (width h) x)) (set_reg S64 (physical r) (wrap (width h) x) u).
Proof.
  intros Frame [Regs Slots] Saved. destruct (update_tracks m u r h x Regs) as [Same New].
  rewrite zero_upper in Same,New. destruct Same as (_ & _ & BP & SP).
  split.
  - destruct Frame as (Base & Stack & Thread & Keep & Words). unfold frame.
    split; [congruence|]. split; [congruence|]. split; [exact Thread|]. split; [|exact Words].
    intros q Callee Free. rewrite get_set_reg_other; [now apply Keep|].
    destruct r as [p| |]; [|destruct q; discriminate|destruct q; discriminate].
    cbn [physical]. intro E. apply home_register_injective in E. subst p.
    destruct (Saved q eq_refl Callee) as [d D]. exact (Free d D).
  - split; [reflexivity|]. split; [intros p _;reflexivity|]. split; [exact New|now destruct r].
Qed.

Lemma put_slot u m d x : frame rc s u -> follows s m u -> slot_ok rc s u d ->
  done u (pm_set_slot m d (wrap S64 x)) (set_bytes (write_at S64 (bytes u) (at_slot s d) x) u).
Proof.
  intros Frame [Regs Slots] Slot. split; [apply frame_store; [exact Frame|exact (slot_clear _ _ _ _ Slot)]|].
  split; [reflexivity|]. split; [exact (private_slot _ _ _ _ x Slot Frame)|]. split.
  - intros [q| |]; [exact (Regs (PrHReg q))|exact (Regs PrRcx)|exact (Regs PrRax)].
  - intros e Al. cbn [pm_set_slot pm_slot]. destruct (Z.eqb_spec e d) as [->|Ne].
    + unfold contents. cbn [bytes set_bytes]. now rewrite read_write_at_same.
    + rewrite spill_other by (auto;exact (slot_align _ _ _ _ Slot)). now apply Slots.
Qed.

Definition update m t := match t with
  | Copy h r q => pm_set_reg m q (wrap (width h) (pm_get_reg m r))
  | Load h d q => pm_set_reg m q (wrap (width h) (pm_slot m d))
  | SetInt h _ n q => pm_set_reg m q (wrap (width h) n)
  | Save r d => pm_set_slot m d (wrap S64 (pm_get_reg m r))
  | SetSlot n d => pm_set_slot m d (wrap S64 n) end.

Lemma evaluate m t : check pm t = true -> pm_exec_line (fun _ => 0) m (instruction t) = Some (update m t).
Proof.
  destruct t as [h r q|h d q|h abs n q|r d|n d]; intro Ok.
  - destruct h,r as [p| |],q as [z| |]; try destruct p; try destruct z; reflexivity.
  - destruct h,q as [z| |]; try destruct z; lazy -[Z.opp Z.modulo]; now rewrite Z.opp_involutive.
  - destruct h,abs,q as [z| |]; try discriminate; try destruct z; reflexivity.
  - destruct r as [z| |]; try destruct z; lazy -[Z.opp Z.modulo]; now rewrite Z.opp_involutive.
  - lazy -[Z.opp Z.modulo]; now rewrite Z.opp_involutive.
Qed.

Lemma transfer_step m u t : frame rc s u -> follows s m u ->
  (forall h, present pm h = true -> available rc s u h) -> check pm t = true ->
  exists v, moves a c lo l u [instruction t] v /\ done u (update m t) v.
Proof.
  intros Frame Follow Free Ok. pose proof (proj1 Frame) as BP. destruct Follow as [Regs Slots].
  assert (Dest : forall r, writable pm r = true -> forall q, r = PrHReg q -> available rc s u (HReg q))
    by (intros r H q ->; now apply Free).
  destruct t as [h r q|h d q|h abs n q|r d|n d]; cbn [check] in Ok; cbn [instruction update]; rewrite ?Regs.
  - eexists. split; [|apply put_reg; [exact Frame|now split|now apply Dest]].
    eapply decoded_move with (i:=IMov (width h) (SReg (physical r)) (physical q));
      [auto|destruct h,r as [p| |],q as [z| |]; try destruct p; try destruct z; reflexivity|intros;discriminate|].
    intro k. unfold get_reg. rewrite wrap_narrower by (destruct h;cbn;lia). now rewrite <- zero_upper.
  - apply andb_true_iff in Ok as [D Q]. specialize (Free _ D). rewrite Slots by exact (slot_align _ _ _ _ Free).
    eexists. split; [|apply put_reg; [exact Frame|now split|now apply Dest]].
    replace (spelling h q) with (if h then spelling true q else spelling false q) by now destruct h.
    apply (reload a c lo l s Bounds rc); [exact Free|exact BP|destruct q as [z| |];try destruct z;reflexivity|destruct q as [z| |];try destruct z;reflexivity].
  - rewrite !andb_true_iff in Ok. destruct Ok as [[Valid Fit] Q].
    eexists. split; [|apply put_reg; [exact Frame|now split|now apply Dest]].
    apply immediate; [destruct abs;auto|]. destruct h,abs; try discriminate.
    all: unfold width in Fit; destruct q as [z| |]; try destruct z; lazy -[wide_immediate_fits immediate_fits]; now rewrite Fit.
  - eexists. split; [|apply put_slot; [exact Frame|now split|exact (Free _ Ok)]].
    apply (save_slot a c lo l s Bounds rc); [destruct r as [z| |];try destruct z;reflexivity|exact (Free _ Ok)|exact BP].
  - apply andb_true_iff in Ok as [Fit D]. eexists. split; [|apply put_slot; [exact Frame|now split|exact (Free _ D)]].
    apply (direct_store a c lo l rc s Bounds); [exact (Free _ D)|exact BP|exact Fit].
Qed.

Lemma transfer_lines lines m u last : frame rc s u -> follows s m u ->
  (forall h, present pm h = true -> available rc s u h) -> forallb (checked pm) lines = true ->
  pm_exec_lines (fun _ => 0) m lines = Some last -> trace a c lo l lines u (done u last).
Proof.
  revert m u. induction lines as [|ln rest IH]; intros m u Frame Follow Free Check Run.
  - injection Run as <-. split; [exact Frame|]. split; [reflexivity|]. split; [intros p _;reflexivity|exact Follow].
  - apply andb_true_iff in Check as [Ok More]. unfold checked in Ok. destruct (parse ln) as [t|]; [|discriminate].
    destruct (same_lines _ _) as [Eq|]; [|discriminate]. injection Eq as ->.
    cbn [pm_exec_lines] in Run. rewrite (evaluate m t Ok) in Run.
    destruct (transfer_step m u t Frame Follow Free Ok) as (v & Step & Mid & Map & Private & Next).
    change (trace a c lo l ([instruction t] ++ rest) u (done u last)).
    eapply trace_app with (mid:=eq v); [eapply trace_move; [exact Step|reflexivity]|]. intros y <-.
    rewrite <- (app_nil_r rest). eapply trace_app; [refine (IH _ v Mid Next _ More Run)|].
    + intros h H. specialize (Free h H). destruct h; try exact Free. now apply slot_still with u.
    + intros z (Final & Map' & Private' & End). split; [exact Final|]. split; [congruence|]. split; [|exact End].
      intros p Away. rewrite (Private' p), (Private p Away); [reflexivity|].
      rewrite (frame_top _ _ _ Mid). now rewrite (frame_top _ _ _ Frame) in Away.
Qed.
End Transfer.

(** A function can reuse an argument register for a temporary. We
    check which registers and stack slots hold arguments when the
    function starts. For every other location we keep the bits that
    the machine left there. *)
From Stdlib Require Import String List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64AuditWorld Located Gimso SelectRep SelectInstall Amd64Flow Amd64ProcedureLoop Amd64Labels
  Amd64Survives Amd64StaticUsesLines Amd64EmitListing Amd64EmitSetup Amd64AuditInterface
  Amd64File Amd64Compiled Amd64AuditCompiler LocatedAllocation SelectEntry SelectMoves SelectNames SelectDriver SelectReturn.
From Backend Require SelectMapEntry.
Import ListNotations.
Local Open Scope Z_scope.

Definition same_home h g := match h,g with
  | HReg r,HReg q => hreg_eqb r q
  | HSlot d,HSlot e => d =? e
  | HGhost n b,HGhost m a => name_eqb n m && Bool.eqb b a
  | _,_ => false end.

Lemma same_home_eq h g : same_home h g = true -> h = g.
Proof.
  destruct h as [r|d|n b],g as [q|e|m a]; cbn [same_home]; try discriminate.
  - destruct r,q; discriminate || reflexivity.
  - intros H%Z.eqb_eq. now subst.
  - rewrite andb_true_iff,name_eqb_true,Bool.eqb_true_iff. now intros [-> ->].
Qed.

Definition physical im h := match h with
  | HReg r => registers im (home_register r)
  | HSlot d => slots im d
  | HGhost _ _ => Zero end.

Definition claims pm (src : list (name * argument)) h (nk : name * class) :=
  let '(n,k) := nk in match lookup n src with
  | None => false
  | Some _ => same_home h (pm_home pm n) || match k with P => same_home h (pm_lower pm n) | _ => false end end.

Definition owner pm src h := find (claims pm src h) (pm_temps pm).
Definition assigned pm src h n lower := match owner pm src h with
  | Some (m,_) => name_eqb n m && Bool.eqb (same_home h (pm_home pm m)) (negb lower)
  | None => false end.

Definition take_cell arg (primary : bool) (x : Values.word) := match x,arg with
  | WPtr p,_ => if primary then CWord (WInt (ptr_addr p)) else CCap (ptr_cap p)
  | WInt i,Some (Integer W _) => CNarrow i
  | _,_ => CWord x end.

Definition seed rt c im pm src (e : env) : store := fun h =>
  let bits := CWord (WInt (value_of rt c (physical im h))) in
  match owner pm src h with
  | None => bits
  | Some (n,_) => match lookup n e with
    | Some x => take_cell (lookup n src) (same_home h (pm_home pm n)) x
    | None => bits end end.

Lemma assigned_seed rt c im pm src e h n lower x : assigned pm src h n lower = true -> lookup n e = Some x ->
  seed rt c im pm src e h = take_cell (lookup n src) (negb lower) x.
Proof.
  unfold assigned,seed. destruct (owner _ _ _) as [[m k]|]; [|discriminate].
  rewrite andb_true_iff,name_eqb_true,Bool.eqb_true_iff. intros [-> Eq] Read. now rewrite Read,Eq.
Qed.

Lemma claimed pm src h n k : owner pm src h = Some (n,k) ->
  In (n,k) (pm_temps pm) /\ occupies pm n k h /\ exists arg, lookup n src = Some arg.
Proof.
  unfold owner. intros H%find_some. destruct H as [InT Test]. unfold claims in Test.
  destruct (lookup n src) as [arg|]; [|discriminate]. split; [assumption|]. split; [|now exists arg].
  apply orb_true_iff in Test as [Eq|Eq]; [left; now apply same_home_eq|].
  destruct k; try discriminate. right. split; [reflexivity|now apply same_home_eq].
Qed.

(** The prologue copies each argument into its assigned register or
    stack slot. It stores a pointer's [[lower]] separately. The machine
    need not copy a value that only the IR uses. *)
Definition delivered im h loc := match h with
  | HGhost _ _ => true
  | _ => match from_location loc with
         | None => false | Some s => same_source (physical im h) s end end.

(** An incoming W may keep the high bits of a register or pass
    through a move that clears them. Both paths preserve the low half. *)
Fixpoint full_source s := match s with Low t => full_source t | _ => s end.
Definition delivered_half im h loc := match h with
  | HGhost _ _ => true
  | _ => match from_location loc with
         | None => false | Some s => same_source (full_source (physical im h)) s end end.

(** Unlike a W argument, a Single occupies a full word after the
    prologue. The move into EAX must clear the high half of that word. *)
Definition float_source loc := match loc with
  | LocXmm x => option_map Lane (Amd64Xmm.xmm_register x)
  | LocStack _ => from_location loc
  | LocReg _ => None end.

Definition delivered_float im h z loc := match h with
  | HGhost _ _ => true
  | _ => match float_source loc with
         | None => false | Some s => same_source (physical im h) (narrow z s) end end.

Definition check_parameter im pm src roots n k :=
  let h := pm_home pm n in let low := pm_lower pm n in
  match lookup n src with
  | None => true
  | Some arg => assigned pm src h n false && match k,arg with
    | W,Integer W loc => delivered_half im h loc
    | L,Integer L loc => delivered im h loc
    | Single,Integer Single loc => delivered_float im h S32 loc
    | Double,Integer Double loc => delivered_float im h S64 loc
    | P,Pointer addr lower => delivered im h addr && assigned pm src low n true &&
        delivered im low lower && lower_ok roots lower
    | _,_ => false end end.

Definition parameters im pm src roots := forallb (fun nk => check_parameter im pm src roots (fst nk) (snd nk)) (pm_temps pm).

Definition rooted (R : cap -> Z -> Prop) cell bits := match cell with
  | CCap c => R c bits | _ => encodes cell bits end.

Definition installed_bits R pm s (st : store) v := forall n d, In (n,P) (pm_temps pm) ->
  pm_lower pm n = HSlot d -> rooted R (st (HSlot d)) (contents s v d).

Section Binding.
Context (rt : Amd64Flow.linkage) (c : function_call) (im : image) (pm : placement) (src : list (name * argument))
  (e : env) (w : world) (bounds : call_bounds).
Let st := seed rt c im pm src e.
Hypothesis Init : initial w = call_machine c.
Context (root : location -> cap -> Prop).
Hypothesis Pair : paired w root src e.
Hypothesis Test : parameters im pm src (root_registers bounds) = true.
Section Encoding.
Context (R : cap -> Z -> Prop).
Definition delivers := forall loc cap s, from_location loc = Some s -> lower_ok (root_registers bounds) loc = true ->
  root loc cap -> R cap (value_of rt c s).

Definition encoded h := match h with HGhost _ _ => True | _ =>
  rooted R (st h) (value_of rt c (physical im h)) end.

Lemma delivered_value h loc x : delivered im h loc = true -> incoming w loc = Some x ->
  st h = CWord (WInt x) -> encoded h.
Proof.
  intros Sent Inp Cell. destruct h; [| |exact I]; cbn [delivered] in Sent;
    destruct (from_location loc) as [s|] eqn:S; try discriminate;
    rewrite (location_value rt c w loc s Init S) in Inp; injection Inp as <-;
    apply same_source_eq in Sent; unfold encoded; rewrite Cell,Sent; reflexivity.
Qed.

Lemma low_source s : wrap S32 (value_of rt c (full_source s)) = wrap S32 (value_of rt c s).
Proof. induction s; try reflexivity. cbn [full_source value_of]. now rewrite wrap_wrap. Qed.

Lemma delivered_narrow h loc x : delivered_half im h loc = true -> option_map (wrap S32) (incoming w loc) = Some x ->
  st h = CNarrow x -> encoded h.
Proof.
  intros Sent Inp Cell. destruct h; [| |exact I]; cbn [delivered_half] in Sent;
    destruct (from_location loc) as [s|] eqn:S; try discriminate;
    rewrite (location_value rt c w loc s Init S) in Inp; injection Inp as <-;
    apply same_source_eq in Sent; unfold encoded; rewrite Cell, <- Sent,low_source; reflexivity.
Qed.

Lemma float_value z loc s : transfer_size z = true -> float_source loc = Some s ->
  incoming_float w z loc = Some (value_of rt c (narrow z s)).
Proof.
  intros Size Source. unfold incoming_float. destruct loc as [r|x|i]; [discriminate| |].
  - cbn [float_source] in Source. destruct (Amd64Xmm.xmm_register x); [|discriminate].
    injection Source as <-. rewrite Init. destruct z; try discriminate; [|reflexivity].
    cbn [option_map value_of narrow]. now rewrite wrap_narrower by easy.
  - rewrite (location_value rt c w _ _ Init Source). destruct z; try discriminate; [reflexivity|].
    cbn [option_map narrow]. now rewrite fits_word.
Qed.

Lemma float_home h loc z x : transfer_size z = true -> delivered_float im h z loc = true ->
  incoming_float w z loc = Some x -> st h = CWord (WInt x) -> encoded h.
Proof.
  intros Size Sent Inp Cell. destruct h; [| |exact I]; cbn [delivered_float] in Sent;
    destruct (float_source loc) as [s|] eqn:S; try discriminate;
    rewrite (float_value z loc s Size S) in Inp; injection Inp as <-;
    apply same_source_eq in Sent; unfold encoded; rewrite Cell,Sent; reflexivity.
Qed.

Lemma delivered_root h loc cap : delivers -> delivered im h loc = true -> lower_ok (root_registers bounds) loc = true ->
  root loc cap -> st h = CCap cap -> encoded h.
Proof.
  intros Well Sent Root Inp Cell. destruct h; [| |exact I]; cbn [delivered] in Sent;
    destruct (from_location loc) as [s|] eqn:S; try discriminate;
    apply same_source_eq in Sent; unfold encoded; rewrite Cell,Sent;
    exact (Well loc cap s S Root Inp).
Qed.

Lemma parameter_correct n k x : In (n,k) (pm_temps pm) -> lookup n e = Some x ->
  read_temp pm st n k = Some x /\ (delivers -> forall h, occupies pm n k h -> encoded h).
Proof.
  intros Member Read. pose proof Test as T. unfold parameters in T.
  apply forallb_forall with (x:=(n,k)) in T; [|assumption]. unfold check_parameter in T. cbn [fst snd] in T.
  pose proof (Pair n) as A. rewrite Read in A. destruct (lookup n src) as [arg|] eqn:S; [|contradiction].
  apply andb_true_iff in T as [Claim Check].
  pose proof (assigned_seed rt c im _ _ _ _ _ _ _ Claim Read) as Cell. fold st in Cell.
  rewrite S in Cell. destruct arg as [kind loc|addr low].
  - destruct k,kind; try discriminate; destruct x; try contradiction; split; try (cbn [read_temp]; now rewrite Cell).
    + intros _ h [->|[Bad _]]; [eapply delivered_narrow; eassumption|discriminate].
    + intros _ h [->|[Bad _]]; [eapply delivered_value; eassumption|discriminate].
    + intros _ h [->|[Bad _]]; [eapply float_home; [|exact Check|exact A|exact Cell]; reflexivity|discriminate].
    + intros _ h [->|[Bad _]]; [eapply float_home; [|exact Check|exact A|exact Cell]; reflexivity|discriminate].
  - destruct k; try discriminate. destruct x as [|p|]; try contradiction. destruct A as [Addr Cap].
    rewrite !andb_true_iff in Check. destruct Check as [[[D Lower] Lw] Root].
    pose proof (assigned_seed rt c im _ _ _ _ _ _ _ Lower Read) as Other. fold st in Other.
    split; [cbn [read_temp]; rewrite Cell,Other; now destruct p|].
    intros Well h [->|[_ ->]]; [eapply delivered_value|eapply delivered_root]; eassumption.
Qed.

Hypothesis Well : delivers.

Lemma encoded_home h : encoded h.
Proof.
  destruct (owner pm src h) as [[n k]|] eqn:E.
  - destruct (claimed _ _ _ _ _ E) as (InT & Occ & arg & Found).
    pose proof (Pair n) as A. rewrite Found in A. destruct (lookup n e) as [x|] eqn:X; [|contradiction].
    exact (proj2 (parameter_correct n k x InT X) Well h Occ).
  - unfold encoded,st,seed. rewrite E. destruct h; easy.
Qed.

Theorem seed_homes rc u : agrees rt rc c im u ->
  (forall n k h, In (n,k) (pm_temps pm) -> occupies pm n k h ->
    match h with HGhost _ _ => True | HReg _ => k = P \/ k = W \/ k = L
    | HSlot d => (k = P \/ k = W \/ k = L \/ k = Single \/ k = Double) /\
      8 <= d <= depth rc /\ d mod 8 = 0 end) ->
  homes pm rc (call_machine c) st u /\ installed_bits R pm (call_machine c) st u.
Proof.
  intros A Valid. split.
  2: { intros n d Member Slot.
       destruct (Valid n P (HSlot d) Member (or_intror (conj eq_refl (eq_sym Slot)))) as (_ & D & Al).
       rewrite (slot_at _ _ _ _ _ A d ltac:(lia) Al). exact (encoded_home (HSlot d)). }
  intros n k h Member Occ. specialize (Valid _ _ _ Member Occ). pose proof (encoded_home h) as Enc.
  destruct h as [r|d|]; [| |exact I]; split; [tauto| |tauto|].
  - rewrite (regs_at _ _ _ _ _ A (home_register r) ltac:(destruct r; reflexivity)).
    cbn [encoded physical] in Enc. destruct (st (HReg r)); easy.
  - destruct Valid as [_ [D Align]]. split; [exact D|]. split; [exact Align|].
    rewrite (slot_at _ _ _ _ _ A d ltac:(lia) Align).
    cbn [encoded physical] in Enc. destruct (st (HSlot d)); easy.
Qed.
End Encoding.

(** The IR binds the arguments at the call, before the machine
    checks the stack limit. Only the proof about physical homes
    needs to know that the frame fits. *)
Theorem seed_loaded : loaded pm e st.
Proof. intros n k x Member Read. exact (proj1 (parameter_correct (fun _ _ => True) n k x Member Read)). Qed.
End Binding.

(** ## Spills must leave saved words intact

    The current frame can grow beyond the thread slot. A spill must
    miss the words used by the epilogue and the frame link that the
    collector follows. *)
Definition apart d q := (d + 8 <=? q) || (q + 8 <=? d).
Definition spare rc d := slot_test rc d && fits_signed S32 (-d) &&
  match slot (rc_cx rc) KThread with Some q => apart d q | None => false end &&
  match slot (rc_cx rc) KRetbuf with Some q => apart d q | None => true end &&
  forallb (fun rd => apart d (snd rd)) (rc_saves rc) &&
  (negb (rc_framed rc) || (apart d (cx_base (rc_cx rc)) && apart d (cx_base (rc_cx rc) - 8))).

Definition free_home rc k h := match h with
  | HGhost _ _ => true
  | HReg _ => match k with W | L | P => true | _ => false end
  | HSlot d => match k with W | L | P | Single | Double => true | _ => false end && spare rc d end.

Definition free_homes rc pm := forallb (fun nk => let '(n,k) := nk in
  free_home rc k (pm_home pm n) && match k with
  | P => free_home rc P (pm_lower pm n) | _ => true end) (pm_temps pm).

Lemma free_at rc pm n k h : free_homes rc pm = true -> In (n,k) (pm_temps pm) ->
  occupies pm n k h -> free_home rc k h = true.
Proof.
  unfold free_homes. intros T Member Occ. apply forallb_forall with (x:=(n,k)) in T; [|assumption].
  apply andb_true_iff in T as [Primary Lower]. destruct Occ as [->|[-> ->]]; assumption.
Qed.

Definition stack_words f := snd (fst (typed_locations (Abi.fast_params (fn_params f)) Registers)).

Theorem spare_ok {table} rc c w roots u d : spare rc d = true -> 0 <= stack_words (call_function c) ->
  call_machine c = initial w -> frame_space table (CallBounds (depth rc + 8 + 16) roots) w -> backed c u ->
  slot_ok rc (call_machine c) u d.
Proof.
  unfold spare,slot_test,apart. destruct (slot _ _) as [q|] eqn:Slot; [|now rewrite !andb_false_r].
  rewrite !andb_true_iff,!orb_true_iff,andb_true_iff,!orb_true_iff,negb_true_iff,!Z.leb_le,Z.eqb_eq.
  intros [[[[[[[D Hi] Align] Fits] Thread] BufferSlot] Saves] Link] Words Machine (Layout & Room & _ & Apart & Mapped) Map.
  pose proof (call_extent _ _ Layout) as Extent. cbn [stack_depth] in Extent,Room,Mapped.
  unfold stack_words in Words. constructor; try assumption; try lia.
  - unfold at_slot,stack. rewrite Machine. fold (Amd64AuditWorld.sp w). lia.
  - unfold at_slot,stack. rewrite Machine. fold (Amd64AuditWorld.sp w). lia.
  - apply all_mapped_spec. intros i I. change (0 <= i < 8) in I. unfold at_slot. rewrite Map.
    + rewrite Machine. apply Mapped. left. change (limit (initial w) - stack_slack <=
        Amd64AuditWorld.sp w - 8 - d + i < Amd64AuditWorld.sp w + 8). unfold stack_slack. lia.
    + left. rewrite Machine. unfold stack. fold (Amd64AuditWorld.sp w). unfold stack_slack. lia.
  - intros p x Saved. unfold saved in Saved. rewrite Slot in Saved. unfold at_slot in *.
    assert (Sep : tls (call_machine c) + 24 <= stack (call_machine c) - (depth rc + 8 + 16) \/
      stack (call_machine c) + 8 <= tls (call_machine c)) by (rewrite Machine; exact (call_apart _ _ Layout)).
    destruct Saved as [[-> _]|[[-> _]|[(a & Eq & -> & _)|[(r & a & InS & -> & _)|[(a & Eq & _ & -> & _)|Last]]]]]; try lia.
    + injection Eq as <-. lia.
    + apply forallb_forall with (x:=(r,a)) in Saves; [|assumption]. cbn [snd] in Saves.
      rewrite orb_true_iff,!Z.leb_le in Saves. lia.
    + rewrite Eq,orb_true_iff,!Z.leb_le in BufferSlot. lia.
    + destruct (rc_framed rc); [destruct Last as [[-> _]|[-> _]]|destruct Last as [-> _]]; intuition discriminate || lia.
  - intros F. rewrite F in Link. unfold frame_link,at_slot. intuition discriminate || lia.
Qed.

(** ## Checking the prologue

    The first five instructions open the frame and check the stack
    limit. The rest install the argument homes and saved words. Each
    origin address must name a label in the function's own listing. *)
Definition transfers f pl rc := skipn 5 (rentry_lines rc (entry_plan f pl)).
Definition final_image f pl rc := match shim_regs f Original (shim f pl rc) with
  | Some rs => compute rc f (symbolic_labels (allocated_tail f pl rc)) (start_image rs) (transfers f pl rc)
  | None => None end.

(** The adapter appends the snapshot address and its [[lower]] to the
    fixed arguments. Either word can arrive on the stack. We check
    stack loads against that longer packet while reading the emitted
    instructions from the original function. *)
Definition private_body f := mkFunc (fn_name f) (fn_linkage f) (fn_ret f) (Abi.body_params f) (fn_blocks f).
Definition body_image f pl rc := match shim_regs (private_body f) Original (shim f pl rc) with
  | Some rs => compute rc (private_body f) (symbolic_labels (allocated_tail f pl rc)) (start_image rs) (transfers f pl rc)
  | None => None end.

Definition origin_image f rc im :=
  let d := cx_base (rc_cx rc) - 8 in
  negb (rc_framed rc) || (String.eqb (cx_name (rc_cx rc)) (name_text (fn_name f)) &&
    slot_test rc d && same_source (slots im d) (Origin (origin_label (cx_name (rc_cx rc)) "c"%string))).
Definition checked_image f pl rc := match final_image f pl rc with
  | Some im => saved_image rc im && (origin_image f rc im && (SelectMapEntry.check_entry_slots rc pl im (args_of f) &&
      parameters im (allocated_placement f pl rc) (args_of f) (incoming_registers pl)))
  | None => false end.

Definition initial_store rt sy c e : store :=
  let f := call_function c in let fallback : store := fun _ => CWord (WInt 0) in
  match Abi.lower_function sy f with
  | Some pl => match allocated_context sy f pl with
    | Some rc => match final_image f pl rc with
      | Some im => seed rt c im (allocated_placement f pl rc) (args_of f) e
      | None => fallback end
    | None => fallback end
  | None => fallback end.

Lemma label_defined code name : In name (symbolic_labels code) -> exists pc, label_pc code name = Some pc.
Proof.
  induction code as [|l rest IH]; [contradiction|]. cbn [label_pc].
  destruct (seek name l) eqn:E; [|now exists 1%nat].
  intros InL. assert (In name (symbolic_labels rest)).
  { destruct l as [sym| | |]; try exact InL. destruct sym; try exact InL.
    destruct InL as [->|Here]; [cbn [seek] in E; now rewrite String.eqb_refl in E|exact Here]. }
  destruct (IH H) as [pc At]. rewrite At. now exists (S pc).
Qed.

Lemma linked_tail md os rt (a : addresses rt (output_lines os)) f pl rc :
  force_pieces (module_code_allocated md) = Some os -> In (IFunc f) md -> setjmp_func f = false ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  forall name, In name (symbolic_labels (allocated_tail f pl rc)) -> exists p, symbol_address rt name = Some p.
Proof.
  intros Built Member Plain P R name Here. assert (In name (symbolic_labels (output_lines os))).
  { rewrite (file_names _ _ _ _ Built). apply in_or_app. left. apply in_flat_map. exists (IFunc f).
    split; [assumption|]. cbn [item_names]. rewrite P,R. apply in_or_app. right. apply in_or_app. now right. }
  destruct (label_defined _ _ H) as [pc At]. exists (address_of a pc). exact (linked _ _ a _ _ At).
Qed.

Lemma image_range {table} rc c w roots : initial w = call_machine c ->
  placed_call table (CallBounds (depth rc + 8 + 16) roots) w ->
  let s := call_machine c in depth rc + 24 <= stack s /\ stack s + 8 <= size_modulus S64 /\
  tls s + 24 <= size_modulus S64 /\ (tls s + 24 <= stack s - depth rc - 24 \/ stack s + 8 <= tls s).
Proof.
  intros Init Well. rewrite <- Init. pose proof (call_extent _ _ Well) as Extent.
  pose proof (call_apart _ _ Well) as Sep. cbn [stack_depth] in Extent,Sep.
  unfold stack,tls. fold (Amd64AuditWorld.sp w) (Amd64AuditWorld.thread w).
  split; [lia|]. split; [exact (call_top _ _ Well)|]. split; [exact (call_thread_top _ _ Well)|lia].
Qed.

(** The prologue certificate locates every saved register. The
    mapping promise lasts until the callee reads those words back. *)
Lemma exit_image {table} rc c w roots u im : 0 <= depth rc -> fits_signed S32 (depth rc) = true ->
  saved_image rc im = true -> 0 <= stack_words (call_function c) ->
  call_machine c = initial w -> frame_space table (CallBounds (depth rc + 8 + 16) roots) w -> backed c u ->
  exit_area rc (call_machine c) u.
Proof.
  intros Nonneg Fit Image Words Machine (Layout & Room & _ & _ & Mapped) Map.
  pose proof (image_range rc c w roots (eq_sym Machine) Layout) as (Low & High & Thread & Apart).
  change (limit (initial w) < stack (initial w) - (depth rc + 8 + 16) + 16) in Room.
  unfold saved_image in Image. destruct (slot _ _) as [d|] eqn:Slot; [|now rewrite !andb_false_r in Image].
  rewrite !andb_true_iff in Image. destruct Image as [[[[[ _ T] _] Saves] _] Link].
  constructor; try assumption.
  - unfold at_slot. rewrite Machine. lia.
  - unfold at_slot. lia.
  - intros p Range. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
    unfold at_slot in Range. rewrite Machine in Range. unfold stack_words in Words. rewrite Map.
    + rewrite Machine. apply Mapped. change (limit (initial w) - stack_slack <= p+i < stack (initial w)+8 \/
        tls (initial w) <= p+i < tls (initial w)+24). unfold stack_slack. lia.
    + unfold lent. rewrite Machine. unfold stack_slack. lia.
  - intros r off Member. apply forallb_forall with (x:=(r,off)) in Saves; [|exact Member].
    exact (proj1 (saved_slot_spec _ _ _ _ Saves)).
  - intro F. rewrite F in Link. unfold slot_test in Link. rewrite !andb_true_iff,!Z.leb_le in Link.
    split; [lia|]. exists d. split; [exact Slot|exact (proj1 (saved_slot_spec _ _ _ _ T))].
Qed.

Theorem install_image {table} rt rc c f pl im w u rs pre roots root R src checked {body} : call_function c = body -> initial w = call_machine c ->
  0 <= depth rc -> placed_call table (CallBounds (depth rc + 8 + 16) roots) w ->
  paired w root src (bindings body (call_arguments c)) ->
  delivers rt c checked root R ->
  (forall i, In (LocStack i) (inputs body) -> let p := stack (call_machine c) + 8 + 8*i in
    0 <= i /\ p+8 <= size_modulus S64 /\ forall x, p <= x < p+8 -> ~ reserved (call_machine c) x) ->
  (forall name, In name (symbolic_labels (allocated_tail f pl rc)) -> exists p, symbol_address rt name = Some p) ->
  free_homes rc (allocated_placement f pl rc) = true ->
  compute rc body (symbolic_labels (allocated_tail f pl rc)) (start_image rs) (transfers f pl rc) = Some im ->
  saved_image rc im = true -> origin_image f rc im = true ->
  (exists p, symbol_address rt (origin_label (cx_name (rc_cx rc)) "c"%string) = Some p /\ 0 <= p < size_modulus S64) ->
  parameters im (allocated_placement f pl rc) src (root_registers checked) = true ->
  before_setup rt c rs pre -> opened rc pre u ->
  let st := seed rt c im (allocated_placement f pl rc) src (bindings body (call_arguments c)) in
  installs rt rc c (fun v => origin_set rt f rc (call_machine c) v /\ frame rc (call_machine c) v /\
    homes (allocated_placement f pl rc) rc (call_machine c) st v /\
    (installed_bits R (allocated_placement f pl rc) (call_machine c) st v /\ agrees rt rc c im v)) (transfers f pl rc) u.
Proof.
  intros Fn Init Pos Well Args Sent Stack Names Free Run Saved OriginTest (p & Symbol & Bound) Params Before Open st.
  pose proof (image_range rc c w roots Init Well) as Range.
  rewrite <- Fn in Stack. refine (compute_correct rt rc c Pos Range Stack _ _ (start_image rs) im u _ Names _ _ _).
  - now rewrite Fn.
  - eapply opened_agrees; eassumption.
  - intros v A. split; [|split].
    + intro Framed. unfold origin_image,slot_test in OriginTest. rewrite Framed in OriginTest.
      cbn [negb orb] in OriginTest. rewrite !andb_true_iff,String.eqb_eq,!Z.leb_le,Z.eqb_eq in OriginTest.
      destruct OriginTest as [[Name [[Lo Hi] Al]] Src]. apply same_source_eq in Src.
      pose proof (slot_at _ _ _ _ _ A (cx_base (rc_cx rc) - 8) ltac:(lia) Al) as Eq.
      rewrite Src in Eq. cbn [value_of] in Eq. rewrite Symbol,wrap_small in Eq by assumption.
      rewrite <- Name,Symbol. unfold contents,at_slot in Eq. unfold frame_link,at_slot.
      replace (stack (call_machine c) - 8 - cx_base (rc_cx rc) + 8) with
        (stack (call_machine c) - 8 - (cx_base (rc_cx rc) - 8)) by lia. now rewrite Eq.
    + destruct Range as (Low & High & _ & Sep). exact (proj2 (saved_correct rt rc c im Saved Low High Sep) v A).
    + destruct (seed_homes rt c im _ _ _ _ checked Init root Args Params R Sent rc v A) as [Homes Bits].
      2: { exact (conj Homes (conj Bits A)). }
      intros n k h Member Occ. pose proof (free_at _ _ _ _ _ Free Member Occ) as T.
      destruct h; [| |exact I]; cbn [free_home] in T; [destruct k; discriminate || auto|].
      apply andb_true_iff in T as [Kind Spare]. split; [destruct k; discriminate || auto 6|].
      unfold spare,slot_test in Spare. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Spare. tauto.
Qed.

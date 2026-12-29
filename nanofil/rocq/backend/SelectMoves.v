(** A copy reads one word into a register. If the destination is a
    spill, the compiler uses RAX and writes the whole register to the
    stack. Both moves must finish before the located store changes. *)

From Stdlib Require Import List String Bool ZArith Relations Lia.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines Amd64ByteFamily
  Amd64EmitStack Amd64EmitIntegerLoad Amd64File.
From Backend Require Amd64ReadbackByte Amd64EmitOperand.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Located LocatedAllocation Gimso SelectHeap SelectRep SelectFile
  SelectFragment SelectCopy SelectStack.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Frame addresses

    A slot must stay within the mapped frame, and its displacement
    must fit in the instruction. A spill may reuse an operand slot
    but must leave the words that restore the caller intact. *)
Record slot_ok rc s u d : Prop := {
  slot_range : 8 <= d <= depth rc;
  slot_align : d mod 8 = 0;
  slot_disp : fits_signed S32 (-d) = true;
  slot_low : 0 <= at_slot s d;
  slot_limit : limit s - 16 <= at_slot s d;
  slot_backed : accessible S64 (at_slot s d) u = true;
  slot_clear : forall p x, saved rc s p x -> p+8 <= at_slot s d \/ at_slot s d+8 <= p;
  slot_origin : rc_framed rc = true -> frame_link rc s+16 <= at_slot s d \/ at_slot s d <= frame_link rc s
}.

Lemma slot_pointer rc s u d : slot_ok rc s u d -> get_reg S64 RBP u = stack s - 8 ->
  effective_address (mkAddress RBP (-d)) u = at_slot s d.
Proof.
  intros [Range _ _ Low _ _ _] BP. unfold effective_address. cbn [address_base address_displacement].
  pose proof (get_reg_range S64 RBP u). rewrite BP, wrap_small; unfold at_slot in *; lia.
Qed.

Definition width (half : bool) := if half then S32 else S64.

Lemma slot_mapped rc s u d half : slot_ok rc s u d -> accessible (width half) (at_slot s d) u = true.
Proof.
  intro Slot. eapply all_mapped_prefix; [|exact (slot_backed _ _ _ _ Slot)]. destruct half; cbn; lia.
Qed.

(** ## One machine move

    The first line can use either an allocated register or RAX.
    We record its effect without choosing the located step yet.
    A second line, when present, consumes the value in RAX. *)
Section Moves.
Context {rt code} (addrs : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Definition moves u lines v := exists op suf args, lines = [Ins op suf args] /\
  permitted FileCall.owned addrs lo c l u (Ins op suf args) /\
  forall h pc, file_step addrs h pc (Ins op suf args) u = Some (Go (S pc),v).

Lemma decoded_move u v op suf args i : (op = "mov" \/ op = "movabs") ->
  audit_decode (ins op suf args) = Some (Ordinary i) ->
  (forall p n r, attempted (Basic (Ordinary i)) u = Some (p,n,r) -> FileCall.owned c (lc_mem l) u p n r) ->
  (forall h, Amd64Step.step h i u = Amd64Step.Next v) -> moves u [ins op suf args] v.
Proof.
  intros Form Decode Access Run. exists op,(Some suf),args. split; [reflexivity|].
  assert (Call : local_call code (Ins op (Some suf) args) = None) by (destruct Form as [->| ->]; reflexivity).
  pose proof (ordinary_move_excludes_extra op suf args i Form Decode) as Extra.
  assert (Normal : helper_form (Ins op (Some suf) args) = ins op suf args) by (destruct Form as [->| ->]; reflexivity).
  assert (Ret : is_ret (Ins op (Some suf) args) = false) by (destruct Form as [->| ->]; reflexivity).
  split.
  - exists (Basic (Ordinary i)). split.
    + unfold file_decode. now rewrite Call, Extra, Normal, Decode.
    + intros p n r Touch. rewrite file_attempted_basic in Touch. left. now apply Access.
  - intros h pc. unfold file_step.
    rewrite Call, Extra, Ret, Normal.
    rewrite (audit_decode_sound _ _ _ _ _ Decode). cbn [audit_step]. now rewrite Run.
Qed.

Lemma zero_upper half r x u : set_reg (width half) r (wrap (width half) x) u =
  set_reg S64 r (wrap (width half) x) u.
Proof.
  destruct half; [|reflexivity]. unfold set_reg, width. cbn [merge_reg].
  rewrite wrap_wrap, wrap_wider by (cbn; lia). reflexivity.
Qed.

Lemma immediate u op suf name half n r : (op = "mov" \/ op = "movabs") ->
  audit_decode (ins op suf [imm n;reg name]) = Some (Ordinary (IMov (width half) (SImm n) r)) ->
  moves u [ins op suf [imm n;reg name]] (set_reg S64 r (wrap (width half) n) u).
Proof.
  intros Form Decode. eapply decoded_move; [exact Form|exact Decode|intros; discriminate|].
  intro h. rewrite <- zero_upper. reflexivity.
Qed.

Lemma small_constant u n low r : 0 <= n < two32 -> register low = Some (S32,r) ->
  moves u [ins "mov" "l" [imm n;reg low]] (set_reg S64 r n u).
Proof.
  intros Bound Low. assert (Fits : immediate_fits S32 n = true).
  { change ((-2147483648 <=? n) && (n <? two32) = true). rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia. }
  replace (set_reg S64 r n u) with (set_reg S64 r (wrap (width true) n) u) by (rewrite wrap_small; [easy|exact Bound]).
  apply immediate; [auto|]. lazy -[register immediate_fits]. now rewrite Low, Fits.
Qed.

Lemma constant u n half full low r : spells full r -> register low = Some (S32,r) ->
  moves u (load_const_reg n half full low) (set_reg S64 r (wrap (width half) n) u).
Proof.
  intros Full Low. unfold spells in Full. unfold load_const_reg. destruct half.
  - apply (small_constant u (n mod two32)); [apply Z.mod_pos_bound; reflexivity|exact Low].
  - fold (signed_literal n). change (width false) with S64. rewrite <- Amd64ReadbackByte.signed_word.
    pose proof (signed_literal_range n) as Range. set (v := signed_literal n) in *. clearbody v.
    destruct ((0 <=? v) && (v <? two31)) eqn:Small.
    + rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Small. rewrite wrap_small.
      * apply small_constant; [unfold two31,two32 in *; lia|exact Low].
      * change (0 <= v < two64). unfold two31,two64 in *. lia.
    + destruct ((-two31 <=? v) && (v <? 0)) eqn:Signed.
      * apply (immediate _ _ _ _ false); [auto|]. assert (Fits : immediate_fits S64 v = true).
        { change ((-two31 <=? v) && (v <? two31) = true).
          rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Signed |- *. unfold two31 in *. lia. }
        lazy -[register immediate_fits]. now rewrite Full, Fits.
      * apply (immediate _ _ _ _ false); [auto|]. assert (Fits : wide_immediate_fits v = true).
        { change ((-two63 <=? v) && (v <? two64) = true).
          rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. unfold two63,two64 in *. lia. }
        lazy -[register wide_immediate_fits]. now rewrite Full, Fits.
Qed.

(** A reload reads four or eight bytes. Either width fits in the
    same mapped slot. The upper half of a four-byte result is zero. *)
Lemma reload s (Bounds : within c s) rc u d half full low r : slot_ok rc s u d ->
  get_reg S64 RBP u = stack s - 8 -> spells full r -> register low = Some (S32,r) ->
  moves u [ins "mov" (class_suffix half) [Layout.mem (-d) "rbp";reg (if half then low else full)]]
    (set_reg S64 r (wrap (width half) (contents s u d)) u).
Proof.
  destruct Bounds as [Upper Lower]. intros Slot BP Full Low. pose proof (slot_pointer _ _ _ _ Slot BP) as Addr.
  pose proof (slot_disp _ _ _ _ Slot) as Fit.
  eapply decoded_move with (i:=ILoad (width half) (mkAddress RBP (-d)) r); [auto| | |].
  - destruct half; [now apply decode_stack_read32|now apply decode_stack_load].
  - intros p n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. left.
    destruct Slot as [Range Align Disp LowAddr Limit Backed Clear].
    assert (Bound : operand_size (width half) <= 8) by (destruct half; vm_compute; discriminate).
    unfold at_slot in *. unfold stack_slack. split; [lia|]. split; [lia|discriminate].
  - intro h. cbn [Amd64Step.step]. rewrite Addr, (slot_mapped _ _ _ _ half Slot).
    rewrite (read_at_narrower _ S64) by (destruct half; cbn; lia). now rewrite zero_upper.
Qed.

(** A store writes all eight bytes, including the zero high bits of
    a narrow result. The address still uses the original frame base. *)
Lemma save_slot s (Bounds : within c s) rc u d name src : spells name src -> slot_ok rc s u d ->
  get_reg S64 RBP u = stack s - 8 ->
  moves u [ins "mov" "q" [reg name;Layout.mem (-d) "rbp"]]
    (set_bytes (write_at S64 (bytes u) (at_slot s d) (get_reg S64 src u)) u).
Proof.
  destruct Bounds as [Upper Lower]. intros Src Slot BP. pose proof (slot_pointer _ _ _ _ Slot BP) as Addr.
  eapply decoded_move; [auto|exact (decode_stack_store _ name src (slot_disp _ _ _ _ Slot) Src)| |].
  - intros p n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. left.
    pose proof (slot_limit _ _ _ _ Slot). pose proof (slot_range _ _ _ _ Slot).
    change (operand_size S64) with 8. unfold at_slot in *. unfold stack_slack. lia.
  - intro h. cbn [Amd64Step.step]. now rewrite Addr, (slot_backed _ _ _ _ Slot).
Qed.

(** The emitter can skip a register move only when it already has
    the destination register. No allocated home names RAX. *)
Lemma to_scratch u half a :
  moves u [ins "mov" (class_suffix half) [reg (hreg_at a half);reg (if half then "eax" else "rax")]]
    (set_reg S64 RAX (wrap (width half) (get_reg S64 (home_register a) u)) u).
Proof.
  eapply decoded_move with (i:=IMov (width half) (SReg (home_register a)) RAX);
    [auto|destruct a,half; reflexivity|intros; discriminate|].
  intro h. unfold get_reg. rewrite wrap_narrower by (destruct half; cbn; lia).
  rewrite <- zero_upper. reflexivity.
Qed.
End Moves.

(** ## Live integer operands

    Only the next instruction's operands inherit the values of the
    corresponding IR names. In particular a dead W name may share a
    register with a live L name. We ask for canonical operands along
    the run, separately from the representation of physical homes. *)
Section Operands.
Context (ge : genv) (lo : layout) (start : lconfig).
Hypothesis operand_canonical : forall l, lreachable ge lo start l ->
  let lf := lc_frame l in let pm := lo_place lo (lf_fn lf) in
  forall n k, In n (next_uses (lf_at lf)) -> In (n,k) (pm_temps pm) ->
  exists x, lookup n (view pm (lf_store lf)) = Some x /\
    read_temp pm (lf_store lf) n k = Some x /\ word_at_class k x = Some x.

Definition bits s u h := match h with
  | HReg r => get_reg S64 (home_register r) u
  | HSlot d => contents s u d
  | HGhost _ _ => 0
  end.

Lemma live_integer l n k rc s u :
  let lf := lc_frame l in let pm := lo_place lo (lf_fn lf) in let h := pm_home pm n in
  lreachable ge lo start l -> In n (next_uses (lf_at lf)) -> In (n,k) (pm_temps pm) ->
  (k = W \/ k = L) -> (forall a b, h <> HGhost a b) ->
  body pm rc s (lf_store lf) u ->
  let i := integer_bits k (bits s u h) in
  lookup n (view pm (lf_store lf)) = Some (WInt i) /\
  lf_store lf h = integer_cell k i /\ word_at_class k (WInt i) = Some (WInt i).
Proof.
  intros lf pm h Path Use Member Kind Physical Body.
  destruct (operand_canonical _ Path _ _ Use Member) as (x & Lookup & Read & Canonical).
  change (read_temp pm (lf_store lf) n k = Some x) in Read.
  pose proof (body_homes _ _ _ _ _ Body n k h Member (or_introl eq_refl)) as Home.
  assert (Encoded : encodes (lf_store lf h) (bits s u h)).
  { destruct h as [r|d|a b]; [exact (proj2 Home)|exact (proj2 (proj2 (proj2 Home)))|].
    exact (False_rect _ (Physical a b eq_refl)). }
  pose proof (integer_read _ _ _ _ _ _ Kind Read Encoded) as E. subst x.
  split; [exact Lookup|]. split; [|exact Canonical].
  unfold h in Read |- *. destruct Kind as [->| ->]; unfold read_temp in Read;
    destruct (lf_store lf (pm_home pm n)); cbn [integer_cell]; congruence.
Qed.
End Operands.

(** Neither RAX nor RCX stores a temporary between instructions. The
    intermediate move preserves all homes, including the source slot. *)
Lemma scratch_body pm rc s st u x reg : body pm rc s st u ->
  (reg = RAX \/ reg = RCX) -> body pm rc s st (set_reg S64 reg x u).
Proof.
  intros [Homes (BP & SP & TP & Rest & Words)] Scratch. constructor.
  - intros n k h Member Here. specialize (Homes _ _ _ Member Here).
    destruct h as [r| |]; try exact Homes. rewrite get_set_reg_other; [exact Homes|destruct Scratch as [->| ->],r; discriminate].
  - split; [rewrite get_set_reg_other; [exact BP|destruct Scratch; congruence]|].
    split; [unfold stack; rewrite get_set_reg_other; [exact SP|destruct Scratch; congruence]|]. split; [exact TP|]. split; [|exact Words].
    intros r CS Miss. rewrite get_set_reg_other; [now apply Rest|destruct Scratch as [->| ->],r; discriminate].
Qed.

(** ## Source and destination choices

    The allocator chooses a home for each temporary. The proof uses
    that choice to identify the input word and to update exactly one
    cell, even when several names occupy it. *)
Definition input_word (half : bool) rc s u e src x := match src with
  | Const n => x = n
  | Global _ => False
  | Tmp n => (forall ge, value_x ge e (if half then W else L) (Tmp n) = Some (WInt (wrap (width half) x))) /\
      match nm_find n (rc_reg rc) with
      | Some a => x = get_reg S64 (home_register a) u
      | None => exists d, slot (rc_cx rc) (KTmp n) = Some d /\ slot_ok rc s u d /\ x = contents s u d
      end
  end.

Definition output_home pm rc s u d := match nm_find d (rc_reg rc) with
  | Some r => pm_home pm d = HReg r /\ (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc))
  | None => exists off, slot (rc_cx rc) (KTmp d) = Some off /\ pm_home pm d = HSlot off /\ slot_ok rc s u off
  end.

Lemma input_value rc s u ge e src x (half : bool) : input_word half rc s u e src x ->
  value_x ge e (if half then W else L) src = Some (WInt (wrap (width half) x)).
Proof.
  destruct src as [n|v|]; [intros [Read _]; apply Read|intros ->|contradiction].
  destruct half; reflexivity.
Qed.

(** A long operand supplies all 64 bits. The IR and a 32-bit move
    both discard its high half before writing the destination. *)
Lemma narrow_input rc s u e src x : input_word false rc s u e src x -> input_word true rc s u e src x.
Proof.
  destruct src as [n| |]; [|auto|auto]. intros [Read Place]. split; [|exact Place].
  intro ge. specialize (Read ge). unfold value_x in *. destruct (lookup n e) as [[i| |]|]; try discriminate.
  change (Some (WInt (wrap S64 i)) = Some (WInt (wrap S64 x))) in Read. injection Read as E.
  change (Some (WInt (wrap S32 i)) = Some (WInt (wrap S32 x))).
  now rewrite <- (wrap_narrower S32 S64 i), E, wrap_narrower by (cbn; lia).
Qed.

Lemma replace_cell st h x : exists st', changes st st' h /\ st' h = x.
Proof.
  exists (fun q => if home_dec q h then x else st q). split.
  - intros q Ne. destruct (home_dec q h); congruence.
  - destruct (home_dec h h); congruence.
Qed.

Lemma private_slot rc s u d x : slot_ok rc s u d -> frame rc s u ->
  local_bytes s u (set_bytes (write_at S64 (bytes u) (at_slot s d) x) u).
Proof.
  intros [Range _ _ _ Limit _ _ Sep] Frame p Outside.
  rewrite (frame_top _ _ _ Frame) in Outside. apply write_bytes_outside. cbn.
  unfold stack_slack in Outside. destruct (rc_framed rc); unfold at_slot in *; [specialize (Sep eq_refl)|]; lia.
Qed.

(** A register destination takes one instruction. A spilled destination
    takes two, and the first leaves the located instruction pending. *)
Section Transfer.
Context {rt code} (addrs : addresses rt code) (c : function_call) (ge : genv) (lo : layout).

Lemma complete_move {functions : FileCall.table} l u lines v l' post pc : moves addrs c lo l u lines v ->
  lreachable ge lo l l' -> post None l' v -> fragment (FileCall.result functions) addrs c ge lo post lines pc l u.
Proof.
  intros (op & suf & args & -> & Safe & Step) Reach Done.
  split; [exact Safe|]. intro h. rewrite Step. exists l'. split; [exact Reach|]. now left.
Qed.

Lemma scratch_load s (Bounds : within c s) rc u e src x half l : input_word half rc s u e src x ->
  get_reg S64 RBP u = stack s - 8 ->
  moves addrs c lo l u (rload_into rc src half "rax" "eax") (set_reg S64 RAX (wrap (width half) x) u).
Proof.
  intros Input BP. destruct src as [n|v|]; [|unfold input_word in Input; subst; now apply constant|contradiction].
  destruct Input as [_ Loc]. unfold rload_into. destruct (nm_find n (rc_reg rc)) as [a|].
  - subst x. assert (Ne : String.eqb (hreg64 a) "rax" = false) by (destruct a; reflexivity).
    rewrite Ne. apply to_scratch.
  - destruct Loc as (d & At & Slot & ->). unfold with_slot. rewrite At.
    exact (reload addrs c lo l s Bounds rc u d half "rax" "eax" RAX Slot BP eq_refl eq_refl).
Qed.

Lemma spill_moves {functions : FileCall.table} s (Bounds : within c s) rc u e src x half d off l post pc :
  input_word half rc s u e src x -> get_reg S64 RBP u = stack s - 8 ->
  slot (rc_cx rc) (KTmp d) = Some off -> slot_ok rc s u off ->
  let y := wrap (width half) x in let t := set_reg S64 RAX y u in
  let v := set_bytes (write_at S64 (bytes t) (at_slot s off) y) t in
  (exists l', lreachable ge lo l l' /\ post None l' v) ->
  fragment (FileCall.result functions) addrs c ge lo post (rload_into rc src half "rax" "eax" ++ slot_store (rc_cx rc) "rax" (KTmp d)) pc l u.
Proof.
  intros Input BP At Slot y t v (l' & Reach & Done).
  destruct (scratch_load s Bounds _ _ _ _ _ half l Input BP) as (op & suf & args & -> & Safe & Step).
  split; [exact Safe|]. intro h. rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  assert (Slot' : slot_ok rc s t off) by (destruct Slot; constructor; assumption).
  pose proof (save_slot addrs c lo l s Bounds rc t off "rax" RAX eq_refl Slot' BP) as Store.
  assert (Value : get_reg S64 RAX t = y).
  { unfold t, y. rewrite get_set_reg_same by easy. apply wrap_wider. destruct half; cbn; lia. }
  rewrite Value in Store. unfold slot_store, with_slot. rewrite At. eapply complete_move; eassumption.
Qed.
End Transfer.

(** The register-to-register cases use [register_copy] and
    [coalesced_copy]. All other scalar copies either read an immediate
    or involve a slot. When both homes are slots, the input can even
    come from the slot that the last line overwrites. *)
Theorem memory_copy {functions : FileCall.table} md c s {rt code} (addrs : addresses rt code) ge pl rc idx f st locals cs b rest j m fuel
    d (half : bool) src u x :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let pm := lo_place lo f in
  let k := if half then W else L in
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  input_word half rc s u (view pm st) src x -> output_home pm rc s u d ->
  (forall n r, src = Tmp n -> nm_find d (rc_reg rc) = Some r -> nm_find n (rc_reg rc) = None) ->
  let i := Let d k Copy [src] in
  private_impl functions md c s addrs ge lo (reinst_lines rc b (EPlain idx (PInst (FPlain i))))
    (at_inst f st locals cs b (i::rest) j m fuel) u
    (fun dst l => dst = None /\ exists st', l = at_inst f st' locals cs b rest j m fuel).
Proof.
  intros sy lo pm k Plan Context Member Unique Input Output Source i.
  set (before := at_inst f st locals cs b (i::rest) j m fuel).
  set (y := wrap (width half) x).
  destruct (replace_cell st (pm_home pm d) (integer_cell k y)) as (st' & Other & Cell).
  set (after := at_inst f st' locals cs b rest j m fuel).
  assert (Step : lstep ge lo before after).
  { apply copy_step with (x:=y); [unfold k; destruct half; auto| |exact Member|exact Unique| |exact Other].
    - exact (input_value _ _ _ ge _ _ _ half Input).
    - change (read_temp pm st' d k = Some (WInt y)). unfold k. destruct half; unfold read_temp; now rewrite Cell. }
  pose proof (rt_step _ _ _ _ Step) as Reach.
  assert (Width : encodes (integer_cell k y) (wrap S64 y)).
  { apply integer_write. unfold k,y. destruct half; apply wrap_wrap. }
  assert (Lines : reinst_lines rc b (EPlain idx (PInst (FPlain i))) =
    match nm_find d (rc_reg rc) with
    | Some r => rload_into rc src half (hreg64 r) (hreg32 r)
    | None => rload_into rc src half "rax" "eax" ++ slot_store (rc_cx rc) "rax" (KTmp d)
    end).
  { unfold i,k. destruct half; unfold reinst_lines, rpinst_lines, rlet_lines;
      destruct (nm_find d (rc_reg rc)); reflexivity. }
  rewrite Lines. intros Bounds (pl' & rc' & Plan' & Context' & Body) post.
  change (Abi.lower_function sy f = Some pl') in Plan'. rewrite Plan in Plan'. injection Plan' as <-.
  change (allocated_context sy f pl = Some rc') in Context'. rewrite Context in Context'. injection Context' as <-.
  change (body pm rc s st u) in Body.
  pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
  assert (Finish : forall v, mapped v = mapped u -> local_bytes s u v ->
    untouched_words pm s u v -> slot_flow lo s before u st' v [] -> body pm rc s st' v -> post None after v).
  { intros v Map Private Words Flow New. split.
    2: { split.
         2: { exists []. split; [eapply scalar_local; [exact Step|reflexivity|reflexivity|reflexivity|exact Unique|unfold k; destruct half; discriminate]|].
              exact (conj (conj eq_refl (conj eq_refl Words)) Flow). }
         split; [reflexivity|]. split; [reflexivity|]. split; [exact (integer_inherits _ _ _ _ _ Other Cell)|auto]. }
    split; [split; [reflexivity|now exists st']|].
    exists pl, rc. auto. }
  unfold output_home in Output. destruct (nm_find d (rc_reg rc)) as [r|] eqn:Dest.
  - destruct Output as [Home Saved]. rewrite Home in Other, Cell.
    assert (Load : moves addrs c lo before u (rload_into rc src half (hreg64 r) (hreg32 r))
                                      (set_reg S64 (home_register r) y u)).
    { unfold y. destruct src as [n|v|]; [|unfold input_word in Input; subst x; apply constant; destruct r; reflexivity|contradiction].
      destruct Input as [_ Loc]. specialize (Source n r eq_refl eq_refl). rewrite Source in Loc.
      destruct Loc as (off & At & Slot & ->). unfold rload_into, with_slot. rewrite Source, At.
      eapply reload; [exact Bounds|exact Slot|exact BP|destruct r; reflexivity|destruct r; reflexivity]. }
    destruct (rload_into rc src half (hreg64 r) (hreg32 r)) eqn:E.
    + destruct Load as (? & ? & ? & Bad & _). discriminate.
    + intros pc Here. eapply complete_move; [exact Load|exact Reach|]. apply Finish; [reflexivity|intros p Outside; reflexivity|now apply unchanged_words|now apply fixed_slots|].
      eapply register_write; [exact Body|exact Other|rewrite Cell; apply Width|exact Saved].
  - destruct Output as (off & At & Home & Slot). rewrite Home in Other, Cell.
    assert (Nonempty : rload_into rc src half "rax" "eax" ++ slot_store (rc_cx rc) "rax" (KTmp d) <> []).
    { intro E. apply app_eq_nil in E. unfold slot_store, with_slot in E. rewrite At in E. discriminate (proj2 E). }
    assert (Done : forall pc, fragment (FileCall.result functions) addrs c ge lo post
      (rload_into rc src half "rax" "eax" ++ slot_store (rc_cx rc) "rax" (KTmp d)) pc before u).
    { intro pc. apply (spill_moves addrs c ge lo s Bounds rc u _ src x half d off before post pc Input BP At Slot).
      exists after. split; [exact Reach|]. apply Finish; [reflexivity|exact (private_slot _ _ _ _ y Slot (body_frame _ _ _ _ _ Body))| | |].
      { eapply spill_words; [reflexivity|exact (slot_align _ _ _ _ Slot)|exact Member|exact Home]. }
      { eapply spilled_slots; [reflexivity|exact (slot_align _ _ _ _ Slot)|exact Cell|].
        exists d. exact (conj Member Home). }
      apply spill with (st:=st); [apply scratch_body; auto|exact Other| |exact (slot_range _ _ _ _ Slot)|
        exact (slot_align _ _ _ _ Slot)|exact (slot_clear _ _ _ _ Slot)].
      change (encodes (st' (HSlot off)) (wrap S64 y)). rewrite Cell. apply Width. }
    destruct (rload_into rc src half "rax" "eax" ++ slot_store (rc_cx rc) "rax" (KTmp d));
      [contradiction|intros; apply Done].
Qed.

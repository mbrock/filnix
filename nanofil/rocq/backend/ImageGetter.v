(** A function [[getter]] computes a payload address in two registers.
    A warm data getter loads the same address from two cache words.
    The provider owns both words. The caller owns the eight bytes
    that either getter reads when it returns. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditRegisters Amd64AuditTransfer Gimso SelectTerms
  SelectRep SelectRuntime SelectStack SelectReturn SelectCrossEdge SelectFunctionGet FunctionImage FileCuts.
From Backend Require Import Amd64GetterLayout Amd64GetterCache.
From Backend Require SelectCall SelectGetter SelectRetained Amd64GetterLeaf ColdVisit ImageCold.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma popped u k b : 8 <= stack u -> wrap S64 b = b -> limit u - stack_slack <= stack u - 8 ->
  let v := push_address u k in let y := set_reg S64 RDX b (set_reg S64 RAX b v) in
  let t := set_reg S64 RSP (stack u) y in
  mapped t = mapped u /\ (forall x, ~ (limit u - stack_slack <= x < stack u) -> bytes t x = bytes u x) /\
  kept_regs u t caller_saved /\ reg64_at t RAX = b /\ reg64_at t RDX = b.
Proof.
  intros Bound Small Low v y t. split; [reflexivity|]. split.
  - intros x X. unfold t,y,v,push_address. cbn [bytes set_reg set_bytes].
    rewrite wrap_small by (unfold stack in *; pose proof (get_reg_range S64 RSP u); lia).
    apply write_bytes_outside. cbn. lia.
  - split.
    + intros r Safe. unfold t,y,v,push_address. assert (Dec : {r = RSP} + {r <> RSP}) by decide equality.
      destruct Dec as [->|Ne].
      * rewrite get_set_reg_same by reflexivity. apply wrap_small,get_reg_range.
      * repeat rewrite get_set_reg_other by (assumption || (intro Eq; subst r; apply Safe; simpl; auto)). reflexivity.
    + unfold reg64_at,t,y. split; repeat rewrite get_set_reg_other by discriminate;
        rewrite get_set_reg_same by reflexivity; exact Small.
Qed.

Section Getter.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.

(** The file machine decodes the first two loads separately. The four
    tests and branches follow the ordinary procedure machine. *)
Lemma advance j d gp b v r h first last k l :
  let B := files j in let state := Amd64GetterLeaf.cache_state b v in
  warm_cache d (rt B) gp b v -> (k < 6)%nat -> nth_error (warm_lines d) k = Some l ->
  step files locate relocate j r h l (state first last k) =
    Some (next j (S r) None,state (if Nat.eqb k 2 then h else first) (if Nat.eqb k 4 then h else last) (S k)).
Proof.
  intros B state Warm Bound At.
  pose proof (Amd64GetterLeaf.cache_advance _ _ _ _ _ first last h _ _ Warm Bound At) as Run.
  assert (Here : foreign files locate relocate j l (state first last k) = None).
  { destruct k as [|[|[|[|[|[|k]]]]]]; try lia; injection At as <-; reflexivity. }
  assert (Plain : routed_line files locate relocate j l = l).
  { destruct k as [|[|[|[|[|[|k]]]]]]; try lia; injection At as <-; reflexivity. }
  unfold step. rewrite Here,Plain. fold B.
  destruct k as [|[|k]].
  - injection At as <-. destruct Warm as [Sym _ Range _ Map _ Read _].
    change (file_step _ _ _ _ _) with (extra_step (addr B) h r (LoadLinked (local_cache d) 0 RAX) v).
    unfold extra_step,linked_word. rewrite Sym.
    assert (Check : ((0 <=? gp) && (0 <=? 0) && (gp+0+8 <=? size_modulus S64))%bool = true)
      by (rewrite !Bool.andb_true_iff, !Z.leb_le; lia).
    now rewrite Check,Z.add_0_r,Map,Read.
  - injection At as <-. destruct Warm as [Sym _ Range _ _ Map _ Read].
    change (file_step _ _ _ _ _) with (extra_step (addr B) h r (LoadLinked (local_cache d) 8 RDX) (set_reg S64 RAX b v)).
    unfold extra_step,linked_word. rewrite Sym.
    assert (Check : ((0 <=? gp) && (0 <=? 8) && (gp+8+8 <=? size_modulus S64))%bool = true)
      by (rewrite !Bool.andb_true_iff, !Z.leb_le; lia).
    change (accessible S64 (gp+8) (set_reg S64 RAX b v) = true) in Map.
    rewrite Check,Map. cbn [bytes set_reg]. now rewrite Read.
  - assert (Form : helper_form l = l /\ local_call (code B) l = None /\ is_ret l = false /\ extra_decode l = None).
    { destruct k as [|[|[|[|k]]]]; try lia; injection At as <-; repeat split. }
    destruct Form as (Form & Local & Ret & Extra). unfold file_step. rewrite Local,Extra,Ret,Form.
    unfold state. rewrite Run. reflexivity.
Qed.

(** A published pair needs no helper. The packet example can therefore
    replay a warm call without a history of helper permissions. *)
Lemma warm j q n p u m b : let B := files j in built B -> honest (ImageViews.active_world V j D) (rt B) ->
  (forall key g flag, data_cache w key = Some (g,flag) -> forall x, address g <= x < address g + 16 ->
    ~ (limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8)) ->
  getter_route files locate i j q n -> provider_row files w (ImageViews.at_file V j) i j n ->
  represents_memory w u m -> (function_binding files w i j n b \/
    exists g, data_binding files w i j n g /\ published u g /\ b = payload_base g) ->
  unique_line files locate i (S p) -> pushable files i p u -> limit u = limit (call_machine c) ->
  limit u - stack_slack <= stack u - 8 -> stack u <= stack (call_machine c) ->
  exists state : nat -> machine -> Prop, state q (push_address u (address_of (addr A) (S p))) /\
    forall r t, state r t -> recognised (code B) r /\ progress files locate relocate j r t /\
      (forall ir access, amd64_attempts (addr B) r t access -> owns PacketRoot.image_owned (rt B) (code B) c ir t access) /\
      (exists op suf args, nth_error (code B) r = Some (Ins op suf args)) /\
      forall l h action v, nth_error (code B) r = Some l -> step files locate relocate j r h l t = Some (action,v) ->
        (exists k, action = next j k None /\ state k v) \/
        (action = next i (S p) (Some (back j i (S p) v)) /\ mapped v = mapped u /\
         (forall x, ~ (limit u - stack_slack <= x < stack u) -> bytes v x = bytes u x) /\
         kept_regs u v caller_saved /\ reg64_at v RAX = b /\ reg64_at v RDX = b).
Proof.
  intros B (_ & _ & (os & Built & Code & Unique) & _) Honest Ready (Ne & Label & _) Provider History Pair
    [Hit Apart] (Bound & Room & Map) Limit Low High.
  destruct Pair as [(Outside & Test & Import & Row & Symbol')|(g & Data & Published & ->)].
  2: {
    pose proof Data as (_ & flag & (lk & a & items & fs & Member & Flags & Flag) & Entry & Sym & Obj & _).
    destruct (Provider g flag Data Entry) as [Cache Local].
    pose proof (linked_data _ _ Honest _ _ _ Cache) as Links.
    change (existsb (name_eqb n) (imported_data_names (ImageViews.active_world V j D)) = false) in Local.
    cbv zeta in Links. rewrite Local in Links.
    destruct Links as (_ & Link & _ & Range).
    fold B in Sym. unfold linked_word in Link. rewrite Sym in Link.
    destruct (_ && _)%bool eqn:Bounds; [|discriminate]. rewrite !Bool.andb_true_iff, !Z.leb_le in Bounds.
    unfold imported_data in Entry. destruct (existsb _ _) eqn:Imported; [|discriminate].
    pose proof (Ready _ _ _ Entry) as Away.
    destruct (In_nth_error _ _ Member) as [idx At]. fold B in Label,At. rewrite Code in Label,Unique.
    destruct (SelectGetter.getter_position _ _ _ _ _ _ _ _ _ Built Unique At Flags)
      as (dst & Where & Lines & _ & _ & _ & before & after & Defined).
    change (label_pc (Amd64AuditCompiler.output_lines os) (getter_symbol (name_text n)) = Some dst) in Where.
    rewrite Label in Where. injection Where as <-. rewrite <- Code in Lines,Defined.
    set (d := LocalData (name_text n) (EmitData.has_readonly fs) a items) in *.
    set (b := payload_base g) in *. set (k := address_of (addr A) (S p)). set (v := push_address u k).
    assert (Keep : forall x, address g <= x <= address g + 8 -> word_at v x = word_at u x).
    { intros x X. apply read_at_agree. intros t T. cbn in T. unfold v,push_address. cbn [bytes set_bytes set_reg].
      rewrite wrap_small by (unfold stack in *; pose proof (get_reg_range S64 RSP u); lia).
      apply write_bytes_outside. cbn. specialize (Away (x+t) ltac:(lia)). lia. }
    destruct Published as (Left & Right & ReadL & ReadR).
    assert (Warm : warm_cache d (rt B) (address g) b v).
    { constructor; [exact Sym|exact Obj|lia|exact Range|exact Left|exact Right| |].
      - change (word_at v (address g) = b). rewrite Keep by lia. exact ReadL.
      - change (word_at v (address g+8) = b). rewrite Keep by lia. exact ReadR. }
    set (state := Amd64GetterLeaf.cache_state b v).
    assert (SP : forall first last, stack (state first last 6%nat) = stack u - 8).
    { intros. change (stack (set_reg S64 RDX b (set_reg S64 RAX b v)) = stack u - 8).
      unfold stack. rewrite !get_set_reg_other by discriminate. now apply pushed_stack. }
    assert (Ret : forall first last h, let y := state first last 6%nat in
      let t := set_reg S64 RSP (stack u) y in
      step files locate relocate j (q+6)%nat h (ins0 "ret" []) y =
        Some (next i (S p) (Some (back j i (S p) t)),t)).
    { intros first last h y t. assert (Read : accessible S64 (stack y) y = true) by (unfold y; rewrite SP; exact Map).
      assert (PC : caller_pc y = k).
      { change (caller_pc (set_reg S64 RDX b (set_reg S64 RAX b v)) = k).
        unfold caller_pc,stack. rewrite !get_set_reg_other by discriminate. exact (SelectCall.saved_address (addr A) u (S p) Bound). }
      unfold step. rewrite pop_address by exact Read. rewrite PC. unfold y. rewrite SP,Z.sub_add.
      unfold k,A. rewrite (Apart j Ne),Hit. reflexivity. }
    exists (fun r s => exists z first last, (z <= 6)%nat /\ r = (q+z)%nat /\ s = state first last z).
    split; [exists 0%nat,(fun _ => false),(fun _ => false); split; [lia|split; [lia|reflexivity]]|].
    intros r s (z & first & last & Z & -> & ->).
    assert (Line : exists op suf args, nth_error (warm_lines d) z = Some (Ins op suf args)).
    { destruct z as [|[|[|[|[|[|[|z]]]]]]]; try lia; do 3 eexists; reflexivity. }
    destruct Line as (op & suf & args & AtLine). pose proof (Lines _ _ AtLine) as Here.
    split.
    - intros o s a' Eq. rewrite Here in Eq. inversion Eq; subst.
      destruct z as [|[|[|[|[|[|[|z]]]]]]]; try lia; injection AtLine as <- <- <-; eexists; reflexivity.
    - split.
      + intros o s a' Eq h. fold B in Eq. rewrite Here in Eq. inversion Eq; subst.
        destruct (Nat.eq_dec z 6) as [->|Other].
        * injection AtLine as <- <- <-. eexists. eexists. apply Ret.
        * eexists. eexists. exact (advance j d _ _ _ _ h first last z _ Warm ltac:(lia) AtLine).
      + split.
        * intros ir access (o & s & a' & effect & Eq & Decode & Touch). rewrite Here in Eq. inversion Eq; subst.
          destruct z as [|[|[|[|[|[|[|z]]]]]]]; try lia; injection AtLine as <- <- <-;
            injection Decode as <-; try discriminate.
          1,2: destruct Touch as (AtWord & Size & Rights); right; left; left; split; [exact Rights|]; split; [exact Size|].
          -- exists (name_text n),0,before,after. split; [now left|now split].
          -- exists (name_text n),8,before,after. split; [now right|now split].
          -- set (y := state first last 6%nat) in *.
             change (Some (effective_address (mkAddress RSP 0) y,8,Syntax.Read) = Some (access_address access,access_size access,access_rights access)) in Touch.
             injection Touch as Address Size Rights. left. left. rewrite <- Address, <- Size, <- Rights.
             change (limit (call_machine c) - stack_slack <= wrap S64 (stack y + 0) /\
               wrap S64 (stack y + 0) + 8 <= stack (call_machine c) + 8 /\
               (Syntax.Read = Write -> wrap S64 (stack y + 0) + 8 <= stack (call_machine c))).
             rewrite Z.add_0_r,wrap_small by apply get_reg_range. unfold y. rewrite SP. lia.
        * split; [do 3 eexists; exact Here|]. intros l h action t Eq Run. rewrite Here in Eq. inversion Eq; subst l.
          destruct (Nat.eq_dec z 6) as [->|Other].
          -- injection AtLine as <- <- <-. rewrite Ret in Run. inversion Run; subst. right. split; [reflexivity|].
             assert (Small : wrap S64 b = b) by (apply wrap_small; cbn; lia).
             exact (popped u k b Room Small Low).
          -- rewrite (advance j d _ _ _ _ h first last z _ Warm ltac:(lia) AtLine) in Run.
             inversion Run; subst. left. exists (S (q+z))%nat. split; [reflexivity|].
             exists (S z),(if Nat.eqb z 2 then h else first),(if Nat.eqb z 4 then h else last).
             split; [lia|split; [lia|reflexivity]]. }
  destruct (linked_functions _ _ Honest _ _ Row) as [Symbol Header].
  pose proof (Header u m History) as (Range & _).
  assert (Small : wrap S64 b = b) by (apply wrap_small; cbn; lia).
  fold B in Label,Test. rewrite Code in Label,Unique.
  destruct (function_position _ _ _ Built Unique (local_definition _ _ Test)) as (dst & At & Lines & _).
  rewrite Label in At. inversion At; subst dst. rewrite <- Code in Lines.
  pose proof (Lines 0%nat _ eq_refl) as LeaAt. pose proof (Lines 1%nat _ eq_refl) as MovAt.
  pose proof (Lines 2%nat _ eq_refl) as RetAt. rewrite Nat.add_0_r in LeaAt.
  rewrite Nat.add_1_r in MovAt. replace (q+2)%nat with (S (S q)) in RetAt by lia.
  set (k := address_of (addr A) (S p)). set (v := push_address u k).
  set (x := set_reg S64 RAX b v). set (y := set_reg S64 RDX b x). set (t := set_reg S64 RSP (stack u) y).
  assert (SP : stack y = stack u - 8).
  { unfold y,x,stack. rewrite !get_set_reg_other by discriminate. now apply pushed_stack. }
  assert (PC : caller_pc y = k).
  { unfold caller_pc,y,x,stack. rewrite !get_set_reg_other by discriminate. exact (SelectCall.saved_address (addr A) u (S p) Bound). }
  assert (Read : accessible S64 (stack y) y = true) by (rewrite SP; exact Map).
  assert (Lea : forall h, step files locate relocate j q h
    (ins "lea" "q" [ORip (EmitObject.payload_of (function_object_symbol (name_text n)));reg "rax"]) v =
    Some (next j (S q) None,x)).
  { intro h. unfold step. change (foreign _ _ _ _ _ _) with (@None (id * nat)).
    match goal with |- context [file_step ?a ?h ?p ?l ?s] =>
      assert (Run : file_step a h p l s = Some (Go (S q),x)) end.
    { change (option_map (fun header => (Go (S q),set_reg S64 RAX (header+16) v))
        (symbol_address (rt B) (function_object_symbol (name_text n))) = Some (Go (S q),x)).
      rewrite Symbol. cbn [option_map]. now rewrite Z.sub_add. }
    now rewrite Run. }
  assert (Mov : forall h, step files locate relocate j (S q) h (ins "mov" "q" [reg "rax";reg "rdx"]) x =
    Some (next j (S (S q)) None,y)).
  { intro h. change (Some (next j (S (S q)) None,set_reg S64 RDX (get_reg S64 RAX x) x) = Some (next j (S (S q)) None,y)).
    unfold x. rewrite get_set_reg_same by reflexivity. now rewrite Small. }
  assert (Ret : forall h, step files locate relocate j (S (S q)) h (ins0 "ret" []) y =
    Some (next i (S p) (Some (back j i (S p) t)),t)).
  { intro h. unfold step. rewrite pop_address by exact Read. rewrite PC,SP,Z.sub_add.
    unfold k,A. rewrite (Apart j Ne),Hit. reflexivity. }
  exists (fun r s => (r = q /\ s = v) \/ (r = S q /\ s = x) \/ (r = S (S q) /\ s = y)).
  split; [left; now split|]. intros r s [[-> ->]|[[-> ->]|[-> ->]]].
  all: lazymatch goal with H : nth_error _ ?pc = Some _ |- recognised _ ?pc /\ _ =>
    split; [intros op suf args Eq; rewrite H in Eq; inversion Eq; subst; eexists; reflexivity|];
    split; [intros op suf args Eq h; fold B in Eq; rewrite H in Eq; inversion Eq; subst; eexists; eexists; first [apply Lea|apply Mov|apply Ret]|];
    split; [intros ir access (op & suf & args & effect & Eq & Decode & Touch); rewrite H in Eq; inversion Eq; subst;
      injection Decode as <-; try discriminate|split; [do 3 eexists; exact H|intros l h action z Eq Run; rewrite H in Eq; inversion Eq; subst l]] end.
  - rewrite Lea in Run. inversion Run; subst. left. exists (S q). split; [reflexivity|right; left; now split].
  - rewrite Mov in Run. inversion Run; subst. left. exists (S (S q)). split; [reflexivity|right; right; now split].
  - change (Some (effective_address (mkAddress RSP 0) y,8,Syntax.Read) = Some (access_address access,access_size access,access_rights access)) in Touch.
    injection Touch as Address Size Rights. left. left. rewrite <- Address, <- Size, <- Rights.
    change (limit (call_machine c) - stack_slack <= wrap S64 (stack y + 0) /\
      wrap S64 (stack y + 0) + 8 <= stack (call_machine c) + 8 /\
      (Syntax.Read = Write -> wrap S64 (stack y + 0) + 8 <= stack (call_machine c))).
    rewrite Z.add_0_r,wrap_small by apply get_reg_range. lia.
  - rewrite Ret in Run. inversion Run; subst. right. split; [reflexivity|exact (popped u k b Room Small Low)].
Qed.

Theorem getter : getter_structure files locate relocate V i D c.
Proof.
  intros j q n p line u m receive B Build Honest Ready Route _ Provider Sites AtCall Away Reach History Request Pc Push _ Limit Low High.
  destruct Request as [b Pair|l K ro arrays g flag -> Fixed Data Import Plain Miss Space State Roots].
  - destruct (warm j q n p u m b Build Honest Ready Route Provider History Pair Pc Push Limit Low High) as (state & Start & Visit).
    exists state. split; [exact Start|]. intros r t Here.
    destruct (Visit r t Here) as (Rec & Prog & Own & Form & Next).
    split; [exact Rec|]. split; [exact Prog|]. split; [exact Own|]. split; [now left|].
    intros op suf args h action v x At Step. destruct (Next _ _ _ _ At Step); [now left|right; now left].
  - pose proof (Sites p u g flag AtCall Away Data Import Plain Miss) as Helpers.
    destruct (ColdVisit.visit files locate relocate V D i c j p u q n l K ro arrays g flag
      (cold_result files w i c l K ro u g flag) ltac:(unfold ImageCold.request; repeat first [assumption|reflexivity|split]))
      as (state & Visit & Start).
    exists state. split; [exact Start|]. intros r t Here.
    destruct (Visit r t Here) as (Rec & Prog & Line & Own & _ & Next).
    split; [exact Rec|]. split; [exact Prog|]. split; [exact Own|]. split; [exact Line|exact Next].
Qed.
End Getter.

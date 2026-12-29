(** A caller writes one pair of words per argument, even for an
    integer. Clearing the second word prevents an old [[lower]] from
    becoming part of a pointer when the callee expects one. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectReturn SelectPacket SelectALU SelectSpill SelectDivide SelectInline.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition line_cell i k src := Cell i (Abi.payload_class k) (CellValue src)
  (match k with P => Some (CellValue src) | _ => None end).

Definition untouched u v := mapped v = mapped u /\
  forall r, r <> RAX -> r <> RCX -> r <> RDX -> get_reg S64 r v = get_reg S64 r u.

Definition cell_at s v i data aux :=
  read_at S64 (bytes v) (tls s + offset false i) = data /\
  read_at S64 (bytes v) (tls s + offset true i) = aux.

Section Send.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (rc : rctx) (u : machine).
Let s := call_machine c.
Hypothesis Area : exit_area rc s u.
Hypothesis Frame : frame rc s u.
Hypothesis Framed : rc_framed rc = true.
Variable outer : function_call.
Hypothesis Bounds : within outer s.
Hypothesis TLS : tls s = tls (call_machine outer).
Hypothesis Space : inline_space outer.
Hypothesis Back : backed outer u.

Lemma cell_tail v i data aux : 0 <= i < 32 -> sources_intact rc s u v ->
  get_reg S64 RAX v = data -> get_reg S64 RCX v = aux ->
  trace a c lo l (slot_load (rc_cx rc) KThread "rdx" ++ cell_stores i "rdx") v (fun t =>
    untouched v t /\ cell_at s t i data aux /\
    forall x, (forall shadow, x < tls s + offset shadow i \/ tls s + offset shadow i + 8 <= x) ->
      bytes t x = bytes v x).
Proof.
  intros Index (Slots & Map & BP & _) A C.
  destruct (exit_link _ _ _ Area Framed) as [_ (d & Slot & Range)].
  assert (Word : contents s v d = tls s).
  { rewrite Slots by assumption. apply (proj2 (proj2 (proj2 (proj2 Frame)))). right. right. left. now exists d. }
  unfold slot_load,with_slot. rewrite Slot.
  set (w := set_reg S64 RDX (tls s) v).
  eapply trace_app with (mid:=eq w).
  { eapply trace_move; [exact (read_saved a c lo l rc u Area v d "rdx" RDX _ Range eq_refl
      (eq_trans BP (proj1 Frame)) Map Word)|reflexivity]. }
  intros t <-. assert (Mapped : backed outer w) by (unfold backed,w; cbn [mapped set_reg]; rewrite Map; exact Back).
  assert (Base : get_reg S64 RDX w = tls s).
  { unfold w. rewrite get_set_reg_same by reflexivity. apply wrap_small,get_reg_range. }
  rewrite <- (app_nil_r (cell_stores i "rdx")). eapply trace_app; [exact (store_cell a c lo l w i outer TLS Space Mapped Index Base)|].
  intros t (Regs & Equal & X & Y & Same). split.
  - split; [exact Equal|]. intros r _ _ Other. rewrite Regs. now apply get_set_reg_other.
  - split; [exact (conj (eq_trans X A) (eq_trans Y C))|exact Same].
Qed.

Definition loaded v data aux t := untouched v t /\ bytes t = bytes v /\
  get_reg S64 RAX t = data /\ get_reg S64 RCX t = aux.

Lemma load_integer v e src x half : sources_intact rc s u v -> input_word half rc s u e src x ->
  trace a c lo l (rload rc src (if half then W else L) "a" ++ [ins "xor" "l" [reg "ecx";reg "ecx"]]) v
    (loaded v (wrap (width half) x) 0).
Proof.
  intros Same Inp. set (z := wrap (width half) x). set (w := set_reg S64 RAX z v).
  eapply trace_app with (mid:=eq w).
  { eapply trace_move; [apply (load_arg a c lo l rc u Area (proj1 Frame) v ("a",RAX) half src x
      (or_intror (or_introl eq_refl)) Same)|reflexivity].
    destruct src; try exact Inp. destruct Inp as [_ Where]. destruct (Maps.nm_find _ _); [exact Where|].
    destruct Where as (d & Slot & Ok & Eq). exists d. split; [exact Slot|]. split;
      [destruct half; [exact Ok|now apply slot_range in Ok]|exact Eq]. }
  intros t <-. eapply trace_ordinary with (insts:=[IBinary BXor S32 (SReg RCX) RCX]); [repeat constructor|].
  intros out Run. destruct (runs_cons_inv _ _ _ _ Run) as (h & [(v' & Step & End)|(fault & Bad & _)]); [|discriminate].
  destruct (final_step Toggle true (SReg RCX) RCX w h) as [eff Eq].
  cbn [instruction_for width answer source_value] in Eq. rewrite Z.lxor_nilpotent in Eq.
  rewrite Eq in Step. injection Step as <-. eexists. split; [exact (runs_nil_inv _ _ End)|].
  split.
  - split; [reflexivity|]. intros r A C _. transitivity (get_reg S64 r w);
      [exact (get_set_reg_other S64 S32 RCX r 0 w C)|now apply get_set_reg_other].
  - split; [reflexivity|]. split; [|reflexivity]. change (get_reg S64 RAX w = z).
    unfold w. rewrite get_set_reg_same by reflexivity. apply wrap_small. unfold z.
    pose proof (wrap_range (width half) x). destruct half; cbn in *; lia.
Qed.

Lemma intact v t : sources_intact rc s u v -> untouched v t ->
  (forall x, ~ cc s x -> bytes t x = bytes v x) -> sources_intact rc s u t.
Proof.
  intros (Slots & Map & BP & Homes) [M G] Same. split.
  - intros d D. rewrite <- Slots by assumption. unfold contents. apply read_at_agree.
    intros j J. change (0 <= j < 8) in J. apply Same. intro X.
    pose proof (exit_limit _ _ _ Area). unfold cc in X. rewrite TLS in X. apply (proj2 (proj2 Space _ X)).
    destruct Bounds. unfold at_slot,stack_slack in *. lia.
  - split; [now rewrite M|]. split; [now rewrite G by discriminate|].
    intro g. rewrite G by (destruct g; discriminate). apply Homes.
Qed.

Lemma load_pointer v src x lw : sources_intact rc s u v -> pair_input rc s u src x lw ->
  wrap S64 lw = lw ->
  trace a c lo l (rload rc src L "a" ++ rlower_load rc src "rcx") v (loaded v (wrap S64 x) lw).
Proof.
  intros Same Pair Fits. set (w := set_reg S64 RAX (wrap S64 x) v).
  eapply trace_app with (mid:=eq w).
  { eapply trace_move; [apply (load_arg a c lo l rc u Area (proj1 Frame) v ("a",RAX) false src x
      (or_intror (or_introl eq_refl)) Same)|reflexivity].
    destruct src; [exact (proj1 Pair)|exact (proj1 Pair)|contradiction]. }
  intros t <-. assert (Next : sources_intact rc s u w).
  { apply (intact v w Same); [split; [reflexivity|intros; now apply get_set_reg_other]|reflexivity]. }
  eapply trace_move; [exact (load_lower a c lo l rc u Area (proj1 Frame) w ("c",RCX) src x lw
    (or_intror (or_intror (or_intror (or_introl eq_refl)))) Next Pair)|].
  split.
  - split; [reflexivity|]. intros r A C _. unfold w. now rewrite !get_set_reg_other by assumption.
  - split; [reflexivity|]. split; [unfold w; rewrite get_set_reg_other by discriminate|];
      rewrite get_set_reg_same by reflexivity; [apply wrap_wrap|exact Fits].
Qed.

Definition preserved i v t := untouched v t /\
  forall x, (forall j shadow, i <= j < 32 -> x < tls s + offset shadow j \/ tls s + offset shadow j + 8 <= x) ->
    bytes t x = bytes v x.

Lemma keep v t i : sources_intact rc s u v -> 0 <= i -> preserved i v t -> sources_intact rc s u t.
Proof.
  intros Same Low [Regs Equal]. apply (intact v t Same Regs). intros x Out. apply Equal.
  intros j shadow J. unfold cc,cc_at,offset,thread_cc_inline_buffer,thread_cc_inline_aux_buffer in *.
  destruct shadow; lia.
Qed.

Lemma send_cell v i data aux lines : sources_intact rc s u v -> 0 <= i < 32 ->
  trace a c lo l lines v (loaded v data aux) ->
  trace a c lo l (lines ++ slot_load (rc_cx rc) KThread "rdx" ++ cell_stores i "rdx") v
    (fun t => preserved i v t /\ cell_at s t i data aux).
Proof.
  intros Same I Run. eapply trace_app; [exact Run|]. intros w (Regs & B & A & C).
  pose proof (intact v w Same Regs ltac:(intros; now rewrite B)) as Next.
  rewrite <- (app_nil_r (_ ++ cell_stores i "rdx")).
  eapply trace_app; [exact (cell_tail w i data aux I Next A C)|].
  intros t ([M G] & Cell & Equal). split; [|exact Cell]. split.
  - destruct Regs as [Map Read]. split; [now rewrite M|]. intros. rewrite G by assumption. now apply Read.
  - intros x Out. rewrite Equal; [now rewrite B|intros; apply Out; lia].
Qed.

Definition lines_at i args := flat_map (rgeneric_call_arg rc)
  (map (fun ia => match snd ia with Arg k src => line_cell (fst ia) k src end) (Abi.indexed i args)).

Definition describes (R : Z -> cap -> Prop) k (x : Values.word) data aux :=
  match k,x with
  | W,WInt z => data = z /\ aux = 0 /\ wrap S32 z = z
  | L,WInt z => data = z /\ aux = 0 /\ wrap S64 z = z
  | P,WPtr p => data = ptr_addr p /\ R aux (ptr_cap p)
  | _,_ => False end.

Fixpoint packet_at R v i args xs := match args,xs with
  | [],[] => True
  | Arg k _ :: rest,x :: more =>
    (exists data aux, cell_at s v i data aux /\ describes R k x data aux) /\ packet_at R v (i+1) rest more
  | _,_ => False end.

Lemma earlier i v t data aux : 0 <= i < 32 -> preserved (i+1) v t ->
  cell_at s v i data aux -> cell_at s t i data aux.
Proof.
  intros I [_ Equal] [A B]. split; [rewrite <- A|rewrite <- B]; apply read_at_agree;
    intros k K; change (0 <= k < 8) in K; apply Equal; intros j shadow J;
    unfold offset,thread_cc_inline_buffer,thread_cc_inline_aux_buffer; destruct shadow; lia.
Qed.

Lemma send_more R v i k src x data aux args xs : sources_intact rc s u v ->
  0 <= i -> i + Z.of_nat (List.length (Arg k src::args)) <= 32 -> describes R k x data aux ->
  trace a c lo l (rgeneric_call_arg rc (line_cell i k src)) v
    (fun t => preserved i v t /\ cell_at s t i data aux) ->
  (forall w, sources_intact rc s u w -> 0 <= i+1 -> i+1 + Z.of_nat (List.length args) <= 32 ->
    trace a c lo l (lines_at (i+1) args) w (fun t => preserved (i+1) w t /\ packet_at R t (i+1) args xs)) ->
  trace a c lo l (lines_at i (Arg k src::args)) v
    (fun t => preserved i v t /\ packet_at R t i (Arg k src::args) (x::xs)).
Proof.
  intros Same Low High Desc Head Tail. cbn [List.length] in High. rewrite Nat2Z.inj_succ in High.
  unfold lines_at at 1. cbn [Abi.indexed map snd fst flat_map]. eapply trace_app; [exact Head|].
  intros w [First Cell]. fold (lines_at (i+1) args). rewrite <- (app_nil_r (lines_at (i+1) args)).
  eapply trace_app; [exact (Tail w (keep _ _ _ Same Low First) ltac:(lia) ltac:(lia))|].
  intros t [Rest Packet]. split.
  - destruct First as [[M G] Keep],Rest as [[N H] Equal]. split.
    + split; [now rewrite N|]. intros. rewrite H by assumption. now apply G.
    + intros p Out. rewrite Equal; [now apply Keep|intros; apply Out; lia].
  - split; [exists data,aux; split; [eapply earlier; [lia|exact Rest|exact Cell]|exact Desc]|exact Packet].
Qed.

Lemma send_at e R args xs zs : packed rc s u e R args xs zs ->
  forall i v, sources_intact rc s u v -> 0 <= i -> i + Z.of_nat (List.length args) <= 32 ->
    trace a c lo l (lines_at i args) v (fun t => preserved i v t /\ packet_at R t i args xs).
Proof.
  intro Given. induction Given; intros i v Same Low High.
  - repeat split; intros; reflexivity.
  - apply (send_more _ _ _ _ _ _ (wrap (width half) x) 0 _ _ Same Low High).
    + destruct half; repeat split; apply wrap_wrap.
    + assert (I : 0 <= i < 32) by (cbn [List.length] in High; lia).
      pose proof (send_cell _ _ _ _ _ Same I (load_integer _ _ _ _ _ Same H)) as Run.
      rewrite <- app_assoc in Run. destruct half; exact Run.
    + apply IHGiven.
  - apply (send_more _ _ _ _ _ _ (wrap S64 x) lw _ _ Same Low High).
    + exact (conj eq_refl H2).
    + assert (I : 0 <= i < 32) by (cbn [List.length] in High; lia).
      pose proof (send_cell _ _ _ _ _ Same I (load_pointer _ _ _ _ Same H H1)) as Run.
      rewrite <- app_assoc in Run. exact Run.
    + apply IHGiven.
Qed.

Theorem send_packet e R args xs zs : packed rc s u e R args xs zs -> (List.length args <= 32)%nat ->
  trace a c lo l (flat_map (rgeneric_call_arg rc) (Abi.generic_args args)) u
    (fun t => preserved 0 u t /\ packet_at R t 0 args xs).
Proof.
  intros Given Len. apply (send_at _ _ _ _ _ Given); [repeat split; reflexivity|lia|lia].
Qed.
End Send.

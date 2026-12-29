(** The adapter uses RBX to read the thread's argument buffer. Each
    load goes straight into an argument register, leaving RBX and the
    function address in RSI available for the call to the body. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectPacket SelectSpill SelectInline SelectGenericWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Read.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.
Hypothesis Space : inline_space c.

Lemma fetch_lane v u i shadow z r : In r bank -> backed c u -> get_reg S64 RBX u = tls s ->
  (forall x, cc s x -> bytes u x = bytes v x) -> 0 <= i < 32 ->
  read_at S64 (bytes v) (tls s + offset shadow i) = z ->
  moves a c lo l u [ins "mov" "q" [mem (offset shadow i) "rbx";reg (reg64 (fst r))]]
    (set_reg S64 (snd r) z u).
Proof.
  intros Lane Back Base Same Index Word.
  destruct (inline_word c u shadow i Space Back Index) as (Low & High & Map & Inside).
  fold s in Low,High,Map,Inside. set (p := tls s + offset shadow i) in *.
  assert (Fits : fits_signed S32 (offset shadow i) = true).
  { apply fits_signed_iff. change (-2147483648 <= offset shadow i < 2147483648).
    unfold offset,thread_cc_inline_buffer,thread_cc_inline_aux_buffer. destruct shadow; lia. }
  assert (Addr : effective_address (mkAddress RBX (offset shadow i)) u = p).
  { change (wrap S64 (get_reg S64 RBX u + offset shadow i) = p). rewrite Base. apply wrap_small. lia. }
  eapply decoded_move with (i:=ILoad S64 (mkAddress RBX (offset shadow i)) (snd r)); [auto| | |].
  - destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; lazy -[fits_signed offset]; now rewrite Fits.
  - intros x n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. do 5 right. split; [reflexivity|].
    exists i. split; [exact Index|]. unfold p,s,offset. destruct shadow; [right|left]; ring.
  - intro h. cbn [Amd64Step.step]. rewrite Addr,Map,<- Word.
    assert (Read : read_at S64 (bytes u) p = read_at S64 (bytes v) p).
    { apply read_at_agree. intros j J. change (0 <= j < 8) in J. apply Same. now apply (proj1 (Inside (p+j) ltac:(lia))). }
    now rewrite Read.
Qed.

Lemma read_bank v ws zs g : Forall2 (fetch s v) ws zs ->
  forall rs u, incl rs bank -> (List.length zs <= List.length rs)%nat -> backed c u ->
    get_reg S64 RBX u = tls s -> (forall x, cc s x -> bytes u x = bytes v x) ->
    let ts := map (adapter_word false) ws in let ls := map loc (firstn (List.length zs) rs) in
    adapter_stack ts ls g = [] /\
    trace a c lo l (adapter_registers ts ls g) u (eq (place rs zs u)).
Proof.
  intro Fetch. induction Fetch as [|w z ws zs (i & shadow & Index & Kind & Op & Word) Tail IH];
    intros rs u Sub Fits Back Base Same ts ls.
  - destruct rs; now split.
  - destruct rs as [|r rs]; [cbn in Fits; lia|]. pose proof (Sub r (or_introl eq_refl)) as Lane.
    set (t := set_reg S64 (snd r) z u).
    assert (B : get_reg S64 RBX t = tls s) by (destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; exact Base).
    destruct (IH rs t ltac:(intros q Q; apply Sub; now right) ltac:(cbn in Fits; lia) Back B Same) as [Stack Run].
    destruct (fetch_lane v u i shadow z r Lane Back Base Same Index Word) as (op & suf & args & Eq & Safe & Step).
    injection Eq as <- <- <-. unfold ts,ls. cbn [map firstn List.length loc]. rewrite Op.
    destruct Kind as [K|K]; rewrite K; split; try exact Stack.
    all: split; [exact Safe|]; intros h pc; exists t; split; [apply Step|exact Run].
Qed.

Theorem read_packet v u R f args xs g :
  let ps := fn_params f in let ws := Abi.generic_params (map fst ps) in
  let ts := map (adapter_word false) ws in let ls := fst (fst (typed_locations ws Plan.Registers)) in
  R 0 CNone -> Forall (fun p => In (fst p) [W;L;P]) ps ->
  (List.length ps <= List.length args <= 32)%nat -> (List.length ws <= List.length bank)%nat ->
  SelectGenericSend.packet_at c R v 0 args xs -> backed c u -> get_reg S64 RBX u = tls s ->
  (forall x, cc s x -> bytes u x = bytes v x) ->
  exists ys zs, convert ps args xs = Some ys /\ delivered R ps ys zs /\ Forall2 (fetch s v) ws zs /\
    (List.length zs <= List.length bank)%nat /\ snd (fst (typed_locations ws Plan.Registers)) = 0 /\
    adapter_stack ts ls g = [] /\ trace a c lo l (adapter_registers ts ls g) u (eq (place bank zs u)).
Proof.
  intros ps ws ts ls Zero Types [Enough Len] Fit Sent Back Base Same.
  destruct (converted c R v ps Zero Types 0 args xs ltac:(lia) ltac:(lia) Enough Sent) as (ys & zs & Eq & Given & Fetch).
  change (Forall2 (fetch s v) ws zs) in Fetch.
  assert (Size : (List.length zs <= List.length bank)%nat) by (rewrite <- (Forall2_length Fetch); exact Fit).
  exists ys,zs. split; [exact Eq|]. split; [exact Given|]. split; [exact Fetch|]. split; [exact Size|].
  destruct (proj2 (locations _ _ _ _ Given) 0 bank Size) as [_ Bank].
  change (bank_locations (map word_class ws) (form_short_regs Plan.Registers) 0 0 =
    (map loc (firstn (List.length zs) bank),0,0)) in Bank.
  unfold ls,typed_locations. rewrite Bank. split; [reflexivity|].
  exact (read_bank _ _ _ g Fetch bank u (incl_refl _) Size Back Base Same).
Qed.
End Read.

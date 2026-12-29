(** The variadic adapter saves the three registers it will use to
    hold the thread, the [[snapshot]] and its auxiliary array. It
    checks the byte count before it asks the runtime to copy anything. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Located
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectSpill SelectStubFrame SelectGenericEntry
  SelectInvoke SelectPacket SelectSpanGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma enough ps args : same_classes (map fst (ps : list (class * Term.term)))
    (firstn (List.length ps) (map SelectPacket.arg_class args)) = true ->
  (List.length ps <= List.length args)%nat.
Proof.
  intro Check. apply same_classes_eq in Check. apply (f_equal (@List.length _)) in Check.
  rewrite length_map,length_firstn,length_map in Check. lia.
Qed.

Definition saves := [ins "push" "q" [reg "rbx"]] ++ [ins "push" "q" [reg "r12"]] ++ [ins "push" "q" [reg "r13"]].
Definition check short need := saves ++ [ins "cmp" "q" [imm need;reg "rdx"];ins0 "jb" [sym short];
  ins "mov" "q" [reg "rdi";reg "rbx"];ins "mov" "q" [reg "rdx";reg "rsi"]].

Definition protected u v := let sp := stack u in
  stack v = sp-24 /\ mapped v = mapped u /\
  (forall p, p < sp-24 \/ sp <= p -> bytes v p = bytes u p) /\
  read_at S64 (bytes v) (sp-24) = get_reg S64 R13 u /\
  read_at S64 (bytes v) (sp-16) = get_reg S64 R12 u /\
  read_at S64 (bytes v) (sp-8) = get_reg S64 RBX u /\
  (forall r, In r [RBP;R14;R15] -> get_reg S64 r v = get_reg S64 r u).

Section Save.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.

Lemma save u : let sp := stack u in
  24 <= sp <= stack s -> limit s - stack_slack <= sp-24 ->
  (forall p, sp-24 <= p <= sp-8 -> accessible S64 p u = true) ->
  trace a c lo l saves u (fun v => protected u v /\ tls v = tls u /\ get_reg S64 RDX v = get_reg S64 RDX u).
Proof.
  intros sp Range Low Map. pose proof (get_reg_range S64 RSP u) as Bound. fold (stack u) sp in Bound.
  set (x := pushed u (sp-8) (get_reg S64 RBX u)).
  set (y := pushed x (sp-16) (get_reg S64 R12 u)).
  set (z := pushed y (sp-24) (get_reg S64 R13 u)).
  assert (X : stack x = sp-8) by (unfold x,pushed,stack; rewrite get_set_reg_same by easy; apply wrap_small; lia).
  assert (Y : stack y = sp-16) by (unfold y,pushed,stack; rewrite get_set_reg_same by easy; apply wrap_small; lia).
  assert (Z : stack z = sp-24) by (unfold z,pushed,stack; rewrite get_set_reg_same by easy; apply wrap_small; lia).
  unfold saves. eapply trace_app with (mid:=eq x).
  { eapply trace_move with (v:=x); [apply push with (r:=RBX); [reflexivity|fold sp; lia|reflexivity|lia|fold s; lia|fold s; lia|apply Map; lia]|reflexivity]. }
  intros t <-. eapply trace_app with (mid:=eq y).
  { eapply trace_move with (v:=y); [apply push with (r:=R12); [reflexivity|lia|reflexivity|lia|fold s; lia|fold s; lia|apply Map; lia]|reflexivity]. }
  intros t <-. eapply trace_move with (v:=z).
  { apply push with (r:=R13); [reflexivity|lia|reflexivity|lia|exact Low|fold s; lia|apply Map; lia]. }
  split; [|now split]. split; [exact Z|]. split; [reflexivity|]. fold sp.
  unfold z,y,x,pushed. cbn [set_reg set_bytes bytes]. split.
  - intros p P. unfold write_at. repeat rewrite write_bytes_outside by (cbn; lia). reflexivity.
  - repeat first [rewrite read_write_at_same | rewrite read_write_at_apart by (change (Z.of_nat (size_bytes S64)) with 8; lia)].
    repeat split; try apply wrap_small,get_reg_range.
    intros r [<-|[<-|[<-|[]]]]; reflexivity.
Qed.

Theorem checked {result : FileCall.exit_contract} ge u pc short dst need post :
  let sp := stack u in let size := get_reg S64 RDX u in
  24 <= sp <= stack s -> limit s - stack_slack <= sp-24 ->
  (forall p, sp-24 <= p <= sp-8 -> accessible S64 p u = true) ->
  0 <= need <= size -> size <= 256 -> label_pc code short = Some dst ->
  (forall v, protected u v -> tls v = tls u -> get_reg S64 RBX v = tls u ->
    get_reg S64 RSI v = size -> post None l v) ->
  fragment result a c ge lo post (check short need) pc l u.
Proof.
  intros sp size Range Floor Map Enough Small Label Next. unfold check.
  eapply prefix_trace; [exact (save u Range Floor Map)|]. intros x (Keep & Thread & Count).
  eapply compare_size; [lia|exact Label|]. intro h. cbn zeta. rewrite Count. fold size.
  rewrite (proj2 (Z.ltb_ge size need) ltac:(lia)).
  set (y := set_flags h (binary_flags BCmp S64 size need) x).
  set (z := set_reg S64 RBX (tls u) y). set (v := set_reg S64 RSI size z).
  eapply trace_fragment with (post:=eq v); [discriminate| |].
  - eapply trace_app with (prefix:=[ins "mov" "q" [reg "rdi";reg "rbx"]])
      (tail:=[ins "mov" "q" [reg "rdx";reg "rsi"]]) (mid:=eq z).
    + eapply trace_move; [|reflexivity]. eapply decoded_move with (i:=IMov S64 (SReg RDI) RBX); [auto|reflexivity|intros; discriminate|].
      intro k. change (Amd64Step.Next (set_reg S64 RBX (tls x) y) = Amd64Step.Next z). now rewrite Thread.
    + intros t <-. eapply trace_move; [|reflexivity]. eapply decoded_move with (i:=IMov S64 (SReg RDX) RSI); [auto|reflexivity|intros; discriminate|].
      intro k. change (Amd64Step.Next (set_reg S64 RSI (get_reg S64 RDX x) z) = Amd64Step.Next v). now rewrite Count.
  - intros t <-. exists l. split; [apply rt_refl|]. apply Next.
    + destruct Keep as (SP & M & B & A & D & E & G). split; [exact SP|]. split; [exact M|]. split; [exact B|].
      split; [exact A|]. split; [exact D|]. split; [exact E|]. intros r Member. rewrite <- (G r Member).
      destruct Member as [<-|[<-|[<-|[]]]]; reflexivity.
    + exact Thread.
    + change (get_reg S64 RBX z = tls u). unfold z. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
    + unfold v. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
Qed.
End Save.

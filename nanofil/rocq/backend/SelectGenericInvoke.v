(** The adapter reads the fast address after it saves RBX. The stack
    write cannot change that address because the loader keeps the
    whole function object outside the borrowed stack. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectPacket SelectFastCall SelectGenericWords SelectGenericEntry SelectGenericLines.
From Backend Require SelectGenericSend SelectTrace SelectRuntime SelectPoll.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem invoke {result : FileCall.exit_contract} w md {rt code} (a : addresses rt code) c ge lo l u pc name dst f args xs R n base tag entry target
    (post : option SelectFragment.target -> lconfig -> machine -> Prop) :
  let s := call_machine c in let ps := fn_params f in let ws := Abi.generic_params (map fst ps) in
  let need := 8 * Z.of_nat (List.length ps) in let pop := stack_bytes (SelectHomes.stack_words f) in
  let lines := prologue name need ws pop in
  let resume := (pc + List.length lines)%nat in let impl := impl_symbol tag (name_text n) in
  SelectRuntime.ready w md c -> SelectRuntime.honest w rt -> SelectRuntime.function_lower w n = Some base ->
  SelectRuntime.fast_object w n = Some (tag,entry) ->
  R 0 CNone -> (Forall (fun p => In (fst p) [W;L;P]) ps \/ map fst ps = [P;Double]) ->
  (List.length ps <= List.length args <= 32)%nat -> 0 <= pop ->
  inline_space c -> backed c u -> SelectGenericSend.packet_at c R u 0 args xs ->
  tls u = tls s -> get_reg S64 RDX u = 8 * Z.of_nat (List.length args) -> get_reg S64 RSI u = base ->
  pop + 16 <= stack u <= stack s -> limit s - stack_slack <= stack u - pop - 16 ->
  label_pc code (name ++ ".short")%string = Some dst -> label_pc code impl = Some target ->
  accessible S64 base u = true -> line_at a (read_at S64 (bytes u) base) = Some target ->
  (resume < List.length code)%nat ->
  (forall h ys zs t, convert ps args xs = Some ys -> List.length ys = List.length ps ->
    SelectGenericRead.receipt c R u ps ys zs t -> SelectGenericRead.installed (ready_bank c u need h) t pop zs ->
    exists next, lreachable ge lo l next /\ post (Some (Named impl)) next
      (push_address (place bank zs t) (address_of a resume))) ->
  fragment result a c ge lo post lines pc l u.
Proof.
  intros s ps ws need pop lines resume impl Ready Honest Pin Row Zero Types Len Fit Space Back Packet TLS Size Base
    Range Floor Short Label Map Target Bound Next.
  pose proof (proj1 (SelectRuntime.linked_functions _ _ Honest _ _ Pin)) as Link.
  assert (Push : accessible S64 (stack u - 8) u = true).
  { apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold s; lia. }
  assert (Return : resume = S (pc + 4 + List.length (reserve_stack pop ++ loads name ws))%nat).
  { unfold resume,lines,prologue,start. cbn [app List.length]. rewrite !length_app. cbn [List.length]. lia. }
  unfold lines,prologue. rewrite (app_assoc (reserve_stack pop)).
  refine (adapter_prefix a c ge lo l w md u pc name dst f args xs R [indirect_line] post
    Zero Types Len Ready Space Back Packet TLS Size Fit ltac:(fold s pop; lia) ltac:(fold s pop; lia) Push Short _).
  intros h ys zs t Convert Given Fetch Fits.
  destruct (Next h ys zs t Convert Given Fetch Fits) as (next & Steps & Done).
  set (v := place bank zs t) in *.
  destruct (placed t bank zs (incl_refl _)) as (Bytes & Mapped & Reg). fold v in Bytes,Mapped,Reg.
  destruct Fits as (_ & _ & Pos & Pages & Keep & Outside & _). fold ps need pop in Pos,Pages,Keep,Outside.
  assert (SP : stack (ready_bank c u need h) = stack u - 8).
  { change (wrap S64 (wrap S64 (stack u - 8)) = stack u - 8).
    rewrite wrap_wrap. apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  assert (At : stack v = stack t) by (apply Reg; cbn; intuition discriminate).
  rewrite Pages in Mapped. change (mapped v = mapped u) in Mapped.
  assert (Fast : read_at S64 (bytes v) base = read_at S64 (bytes u) base).
  { rewrite Bytes. apply read_at_agree. intros i I. change (0 <= i < 8) in I.
    assert (Owned : SelectRuntime.function_bytes w n base (base+i)) by (right; split; [eexists; exact Row|lia]).
    pose proof (SelectRuntime.function_space _ _ _ Ready _ _ (base+i) Pin Owned) as Apart.
    assert (~ (limit s - stack_slack <= base+i < stack s+8)) by (intro H; apply Apart,SelectPoll.lent_stack; exact H).
    rewrite Outside by lia. apply write_bytes_outside. change (base+i < stack u - 8 \/ stack u - 8 + 8 <= base+i). lia. }
  rewrite Return in Bound,Done. eapply indirect with (u:=v); [exact Label|exact Link| | | |exact Bound| | | |exact Steps|exact Done].
  - rewrite Reg,Keep by (cbn; intuition discriminate). exact Base.
  - unfold accessible. now rewrite Mapped.
  - now rewrite Fast.
  - fold s. lia.
  - fold s. lia.
  - unfold accessible. rewrite Mapped. apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold s; lia.
Qed.

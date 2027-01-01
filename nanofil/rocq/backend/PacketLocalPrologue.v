(** The adapter reads the fast address after it saves RBX. The stack
    write cannot change that address because the loader keeps the
    whole function object outside the borrowed stack. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Layout EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64ProcedureLoop Amd64File Located SelectRep SelectFragment SelectFastCall SelectGenericWords
  SelectGenericEntry SelectGenericLines SelectRouting.
From Backend Require SelectGenericSend SelectTrace SelectRuntime SelectPoll ImageLibraryLines.
From Backend Require BufferedBase BufferedBuffer PacketRoot BufferBody BufferEntry PacketLocalEntry BufferedSegment.
From Backend Require Import LocalPrologue SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem invoke {result : FileCall.exit_contract} public w md {rt code} (a : addresses rt code) (mode:routing a) c ge lo l u pc name dst f args xs R n base tag entry target
    (post : option SelectFragment.target -> lconfig -> machine -> Prop) :
  let s := call_machine c in let ps := fn_params f in let ws := Abi.generic_params (map fst ps) in
  let need := 8 * Z.of_nat (List.length ps) in let pop := stack_bytes (SelectHomes.stack_words f) in
  let lines := prologue name need ws pop in
  let resume := (pc + List.length lines)%nat in let impl := impl_symbol tag (name_text n) in
  SelectCall.local_exit result -> (exists apc, line_at a (caller_pc s) = Some apc) -> BufferedBase.setup w md public c -> SelectRuntime.honest w rt -> SelectRuntime.function_lower w n = Some base ->
  SelectRuntime.fast_object w n = Some (tag,entry) ->
  R 0 CNone -> Forall (fun p => In (fst p) [W;L;P;Double]) ps ->
  (List.length ps <= List.length args <= 32)%nat -> 0 <= pop ->
  inline_space c -> backed c u -> SelectGenericSend.packet_at c R u 0 args xs ->
  tls u = tls s -> get_reg S64 RDX u = 8 * Z.of_nat (List.length args) -> get_reg S64 RSI u = base ->
  pop + 16 <= stack u <= stack s -> limit s - stack_slack <= stack u - pop - 16 ->
  label_pc code (name ++ ".short")%string = Some dst -> label_pc code impl = Some target ->
  accessible S64 base u = true -> line_at a (read_at S64 (bytes u) base) = Some target ->
  (resume < List.length code)%nat ->
  (forall t, line_at a (SelectRuntime.word_at t (get_reg S64 RSI t)) = Some target -> stays mode indirect_line t) ->
  (forall h ys zs t, convert ps args xs = Some ys -> List.length ys = List.length ps ->
    SelectGenericRead.receipt R ps ys zs t -> SelectGenericRead.installed (ready_bank c u need h) t pop ->
    exists next, lreachable ge lo l next /\ post (Some (Named impl)) next
      (push_address t (address_of a resume))) ->
  let p := (pc + 4 + List.length (reserve_stack pop ++ loads name ws))%nat in
  fragment result a c ge lo (fun jump cfg t => jump = None /\ cfg = l /\ stays mode indirect_line t /\ fragment_with BufferEntry.owned result a public ge lo post [indirect_line] p cfg t) (prefix name need ws pop) pc l u.
Proof.
  intros s ps ws need pop lines resume impl Exit [apc PC] Ready Honest Pin Row Zero Types Len Fit Space Back Packet TLS Size Base
    Range Floor Short Label Map Target Bound Stay Next.
  pose proof (proj1 (SelectRuntime.linked_functions _ _ Honest _ _ Pin)) as Link.
  assert (Push : accessible S64 (stack u - 8) u = true).
  { apply (BufferedBuffer.word _ _ _ _ Ready _ _ Back); fold s; lia. }
  assert (Return : resume = S (pc + 4 + List.length (reserve_stack pop ++ loads name ws))%nat).
  { unfold resume,lines,prologue,start. cbn [app List.length]. rewrite !length_app. cbn [List.length]. lia. }
  unfold prefix. rewrite <- (app_nil_r (reserve_stack pop ++ loads name ws)).
  refine (PacketLocalEntry.adapter_prefix a c ge lo l public w md u pc name dst f args xs R [] _
    Zero Types Len Ready Space Back Packet TLS Size Fit ltac:(fold s pop; lia) ltac:(fold s pop; lia) Push Short _).
  intros h ys zs t Convert Given Fetch Fits.
  destruct (Next h ys zs t Convert Given Fetch Fits) as (next & Steps & Done).
  destruct Fits as (_ & _ & Pos & Mapped & Keep & Outside). fold ps need pop in Pos,Mapped,Keep,Outside.
  assert (SP : stack (ready_bank c u need h) = stack u - 8).
  { change (wrap S64 (wrap S64 (stack u - 8)) = stack u - 8).
    rewrite wrap_wrap. apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  change (mapped t = mapped u) in Mapped.
  assert (Fast : read_at S64 (bytes t) base = read_at S64 (bytes u) base).
  { apply read_at_agree. intros i I. change (0 <= i < 8) in I.
    assert (Owned : SelectRuntime.function_bytes w n base (base+i)) by (right; split; [eexists; exact Row|lia]).
    assert (~ (limit s - stack_slack <= base+i < stack s+8)).
    { intro H. destruct (BufferedBase.private_root _ _ _ _ Ready) as (Below & _ & _ & Lim & _). unfold s in H.
      destruct (BufferedBase.cases _ _ _ (BufferedBase.public _ _ _ _ Ready)) as [G|(how & _ & site & xs0 & (_ & _ & Label0 & Body & _) & _)].
      - apply (PacketRoot.Generic.function_space _ _ _ G _ _ _ Pin Owned). left. unfold PacketRoot.stack_end. destruct (PacketRoot.adapter public); lia.
      - apply (BufferBody.objects _ _ _ Body _ _ _ Pin Owned). apply (proj2 (BufferEntry.buffer_loan _ Label0 _)). left. lia. }
    rewrite Outside by lia. apply write_bytes_outside. change (base+i < stack u - 8 \/ stack u - 8 + 8 <= base+i). lia. }
  split; [reflexivity|]. split; [reflexivity|]. split.
  { apply Stay. assert (B : get_reg S64 RSI t = base) by (rewrite Keep by (cbn; intuition discriminate); exact Base). rewrite B. unfold SelectRuntime.word_at. now rewrite Fast. }
  rewrite app_nil_r. rewrite Return in Bound,Done. refine (BufferedSegment.adapter_fragment Exit public c a ge lo post _ _ _ _ apc (BufferedBase.private_root _ _ _ _ Ready) PC _). eapply indirect with (u:=t); [exact Label|exact Link| | | |exact Bound| | | |exact Steps|exact Done].
  - rewrite Keep by (cbn; intuition discriminate). exact Base.
  - unfold accessible. now rewrite Mapped.
  - now rewrite Fast.
  - fold s. lia.
  - fold s. lia.
  - unfold accessible. rewrite Mapped. apply (BufferedBuffer.word _ _ _ _ Ready _ _ Back); fold s; lia.
Qed.

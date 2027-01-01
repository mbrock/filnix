(** The receiver can enter the adapter even when its caller also
    received a packet. The call supplies the [[root]]s; the loader
    need only describe the image. *)
From Backend Require BufferedAccess.
From Backend Require PacketAdmission SelectLibrary SelectStack PacketRoot PacketTransfer
  BufferedChildFixed BufferedChildCore BufferedOrigin BufferedBase.
From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Steps.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEntry SelectCrossEdge FunctionImage ImageViews.
Import ListNotations.
Local Open Scope Z_scope.

Theorem ready {count:nat} (V : @views count) D i j A B c how site b xs m p u F thread D' L q :
  let w := active_world V i D in let W := active_world V j D' in
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  BufferedBase.ready w (program A) c -> BufferedOrigin.laws w (program A) c -> honest w (rt A) -> generic_static W B c child ->
  built B -> defines_packet B site -> generic_route L A B site b q ->
  fn_name (callee b) = site_name site -> fn_ret (callee b) = Abi.result_ret (site_result site) ->
  (SelectLibrary.generic_capable (site_result site) (site_args site) ||
   SelectLibrary.long_capable (site_result site) (site_args site)) = true ->
  BufferedOrigin.generic_ask w (program A) (addr A) (table A) c how site b xs m p u F thread D' ->
  PacketRoot.Generic.ready W (program B) child.
Proof.
  intros w W k child Ready Laws Honest (Static & Local & Values & Link & Locals & Fast & Imports) Built
    (g & Member & N & Var & NoLocal & Separate & Ok & Pre & pl & rc & Plan & Context & More)
    (_ & _ & Find & Symbol & _) Name Sig Eligible Ask.
  pose proof (PacketAdmission.same _ _ _ _ Built Find Member N Name) as Eq. subst g.
  destruct Ask as (_ & _ & _ & Lower & _ & _ & _ & _ & _ & Room & _ & _ & Valid &
    ((Validated & _ & Base & Loan & Less & Survive & Rows0 & Mapped) & Cells) & Enter & Reg).
  rewrite <- Name in Ok.
  assert (Adapter : PacketRoot.adapter child = true).
  { unfold PacketRoot.adapter. cbn [child invoke call_function call_label]. rewrite Var,Name,Symbol,String.eqb_refl. reflexivity. }
  assert (Ret : In (fn_ret (callee b)) [RVoid;RClass Syntax.W;RClass Syntax.L;RClass P]).
  { rewrite Sig. unfold SelectLibrary.generic_capable,SelectLibrary.long_capable in Eligible.
    destruct (Abi.call_symbol_signature _ _) as [[z|]|]; try discriminate;
    destruct (Abi.result_ret _) as [cl| |ks|]; try (destruct cl); try discriminate; cbn; auto. }
  assert (Same : limit (call_machine child) = limit u).
  { pose proof Enter as (_ & Low & _ & _ & Limit & Thread & _). rewrite Base in Limit,Thread.
    destruct (BufferedChildFixed.limits _ _ _ _ _ _ (BufferedAccess.ordinary _ _ _ Ready) Honest (PacketTransfer.enter _ _ _ _ Enter) Base Loan)
      as (_ & _ & _ & Apart & _).
    change (outer F = call_machine c) in Base. cbn [PacketTransfer.erase outer] in Apart. rewrite Base in Apart.
    change (limit (push_address u k) = limit u). unfold limit. rewrite SelectStack.pushed_tls.
    change (read_at S64 (write_at S64 (bytes u) (wrap S64 (stack u - 8)) k) (tls u) = read_at S64 (bytes u) (tls u)).
    apply read_write_at_apart. change (tls u + 8 <= wrap S64 (stack u - 8) \/ wrap S64 (stack u - 8) + 8 <= tls u).
    change (tls (push_address u k) = tls (call_machine c)) in Thread. rewrite SelectStack.pushed_tls in Thread.
    assert (SP : stack (call_machine child) = wrap S64 (stack u - 8)).
    { unfold child, invoke, stack, push_address. cbn [call_machine]. rewrite get_set_reg_same by easy. apply wrap_wrap. }
    fold k child in Low,Limit,Less. lia. }
  rewrite <- Same in Room.
  refine (BufferedChildCore.cross_packet V D i j (program A) (program B) c F child thread D' (rt A) (site_args site) pl rc
    Validated Ready Laws Honest _ Fast Imports Local Values _ Member Adapter NoLocal Ret Separate Ok _ Plan Context Room More Pre Base Loan Less Enter Survive Rows0 _ Cells Reg).
  - destruct Static. constructor; assumption.
  - destruct Locals. constructor; assumption.
  - change (function_lower w (fn_name (callee b)) = Some (get_reg S64 RSI u)). now rewrite Name.
  - split; [exact Mapped|]. destruct Valid as (_ & _ & _ & _ & Words). now rewrite Base in Words.
Qed.

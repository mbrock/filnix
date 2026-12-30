(** A call through a buffer can reach a variadic function in another
    file. We check that the function can start there and that its
    result lets the sender resume at the saved return address. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Steps.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEntry SelectCrossEdge FunctionImage ImageViews.
From Backend Require LinkedIR LinkedPacket LinkedRows SelectCrossMap ViewTransport PacketTransfer PacketCore Amd64EmitGlobals PacketRoot SelectLibrary SelectReturn SelectInv SelectStack.
Import ListNotations.
Local Open Scope Z_scope.
Lemma before md (g f:func) k l : validated md -> nth_error md k = Some (IFunc g) -> nth_error md l = Some (IFunc f) ->
  fn_name g = fn_name f -> (k < l)%nat -> False.
Proof.
  intros V G F E Lt. apply (Amd64EmitGlobals.validated_fresh md l _ (fn_name f) V F eq_refl (IFunc g)); [|exact (f_equal (@Some name) E)].
  apply nth_error_In with k. rewrite <- (firstn_skipn l md) in G at 1. rewrite nth_error_app1 in G; [assumption|].
  rewrite length_firstn. assert (l < List.length md)%nat by (apply nth_error_Some; congruence). lia.
Qed.
Lemma same B n f g : built B -> find_fn (env B) n = Some (Semantics.Defined f) -> In (IFunc g) (program B) -> fn_name g = n -> fn_name f = n -> g = f.
Proof.
  intros (V & _ & _ & Env) Found Member N M. pose proof (find_fn_in _ _ _ Found) as InF.
  rewrite (proj1 (environment_base _ _ _ Env)) in InF.
  destruct (In_nth_error _ _ Member) as [k G]. destruct (In_nth_error _ _ InF) as [l F].
  destruct (Nat.lt_trichotomy k l) as [Lt|[->|Gt]]; [exfalso; exact (before _ _ _ _ _ V G F ltac:(congruence) Lt)|congruence|exfalso; exact (before _ _ _ _ _ V F G ltac:(congruence) Gt)].
Qed.
Section Transfer.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable unit_of : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let E := LinkedIR.E_link L.
Theorem transfer site b xs m p u F thread D' j q r :
  let B := files j in let W := active_world V j D' in let caller := rebind w D' in
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  built B -> links_at files locate unit_of relocate V L i -> entry files locate relocate w i c ->
  LinkedRows.environments L ->
  SelectLibrary.generic_ask w (program A) (addr A) (table A) c site b xs m p u F thread D' ->
  getter_route files locate i j r (site_name site) -> defines_packet B site ->
  locate (SelectLibrary.target u) = Some (j,q) ->
  generic_route L A B site b q /\ PacketRoot.Generic.ready W (program B) child /\ entry files locate relocate W j child /\
  forall x v o t, PacketRoot.result E W (env B) child (Returned x) v o t ->
    x = k /\ PacketRoot.packet_delivery E (fun K => returned_slots caller F child v K t)
      F caller (env B) child k v o t /\ LinkedIR.accepted E (env A) site xs m o t.
Proof.
  intros B W caller k child Built Links Start Envs Ask Getter Def Hit.
  destruct (Links D c Start) as (((Rows & Calls) & Packets & _) & _ & Space & Overflow & _).
  destruct (Packets _ _ _ _ _ _ _ _ _ _ _ Ask Getter Def) as (q' & Found & Route & Unique & (Static & Local & Values & Link & Locals & Fast & Imports) & Runtime & Sites).
  rewrite Hit in Found. injection Found as <-. split; [exact Route|].
  destruct Route as (Route & Env & Find & Symbol & Label).
  destruct Ask as (Row & Zero & (f & block & Fun & Block & Site) & Lower & _ & _ & _ & _ & _ & Room & Cont & _ & Valid & Provenance & Enter & Reg).
  destruct (Rows _ _ Row) as (Outside & _ & _ & _ & _ & Name & _).
  destruct (Calls _ _ _ _ _ Outside Fun Block Site) as (b' & sig & Row' & Code & Sig & Capable).
  change (table A (site_name site) = Some b') in Row'. rewrite Row in Row'. injection Row' as <-.
  unfold w,active_world in Zero. rewrite Zero in Capable.
  destruct Def as (g & Member & N & Var & NoLocal & Separate & Ok & Pre & pl & rc & Plan & Context & Range).
  pose proof (same _ _ _ _ Built Find Member N Name) as Eq. subst g.
  assert (Adapter : PacketRoot.adapter child = true).
  { unfold PacketRoot.adapter. cbn [child invoke call_function call_label]. rewrite Var,Name,Symbol,String.eqb_refl. reflexivity. }
  assert (Ret : In (fn_ret (callee b)) [RVoid;RClass Syntax.W;RClass Syntax.L;RClass P]).
  { rewrite Sig. destruct Capable as [_ Eligible]. change (SelectLibrary.generic_capable (site_result site) (site_args site) = true) in Eligible.
    unfold SelectLibrary.generic_capable in Eligible. destruct (Abi.call_symbol_signature _ _) as [[z|]|]; try discriminate.
    destruct (Abi.result_ret _) as [cl| |ks|]; try (destruct cl); try discriminate; cbn; auto. }
  destruct Provenance as (Validated & Ready & Base & Loan & Less & Survive & Rows0 & Mapped & Cells).
  assert (Same : limit (call_machine child) = limit u).
  { pose proof Enter as (_ & Low & _ & _ & Limit & Thread & _). rewrite Base in Limit,Thread.
    pose proof (SelectInv.limit_apart _ _ _ _ u _ _ Ready (chain_nil _ _ _)) as Apart.
    change (limit (push_address u k) = limit u). unfold limit. rewrite SelectStack.pushed_tls.
    change (read_at S64 (write_at S64 (bytes u) (wrap S64 (stack u - 8)) k) (tls u) = read_at S64 (bytes u) (tls u)).
    apply read_write_at_apart. change (tls u + 8 <= wrap S64 (stack u - 8) \/ wrap S64 (stack u - 8) + 8 <= tls u).
    change (tls (push_address u k) = tls (call_machine c)) in Thread. rewrite SelectStack.pushed_tls in Thread.
    assert (SP : stack (call_machine child) = wrap S64 (stack u - 8)).
    { unfold child, invoke, stack, push_address. cbn [call_machine]. rewrite get_set_reg_same by easy. apply wrap_wrap. }
    fold k child in Low,Limit,Less. lia. }
  rewrite <- Same in Room.
  assert (Prepared : PacketRoot.Generic.ready W (program B) child).
  { refine (PacketCore.cross_packet V D i j (program A) (program B) c F child thread D' (rt A) (site_args site) pl rc
      Validated Ready (proj1 Start) _ Fast Imports Local Values _ Member Adapter NoLocal Ret Separate _ _ Plan Context Room Range Pre Base Loan Less Enter Survive Rows0 _ Cells Reg).
    - destruct Static. constructor; assumption.
    - destruct Locals. constructor; assumption.
    - change (SelectFunctionGet.function_ok (program B) (fn_name (callee b)) = true). now rewrite Name.
    - change (function_lower w (fn_name (callee b)) = Some (get_reg S64 RSI u)). now rewrite Name.
    - split; [exact Mapped|]. destruct Valid as (_ & _ & _ & _ & Words). now rewrite Base in Words. }
  split; [exact Prepared|]. split.
  { split; [exact Runtime|]. split; [right; exact Prepared|]. split; [|exact Sites].
    change (line_at (addr B) (SelectReturn.caller_pc (call_machine child)) = None).
    unfold child,k. rewrite (proj1 Enter),Cont. exact (proj2 Unique j (proj1 Getter)). }
  intros x v o t Result.
  pose proof (ViewTransport.packet_returned V D' j i _ _ _ _ _ _ _ Result) as Report.
  unfold PacketRoot.result in Report. rewrite Adapter in Report. pose proof Report as [_ [Fit Typed]].
  pose proof (initial_call _ _ _ Ready) as [[_ (spec & u0 & _ & _ & _ & _ & _ & Fixed)] _].
  unfold PacketRoot.stack_space,PacketRoot.overflow_backed,PacketRoot.stack_end,PacketRoot.adapter in Space,Overflow. rewrite Fixed in Space,Overflow.
  pose proof (PacketTransfer.restore E w (program A) c child F thread D' (env B) x v o t _ Ready Space Overflow Base Loan Valid Enter Survive Reg Adapter Report) as Whole.
  pose proof Whole as (fr & fuel & ir & K & ro & arr & First & Neg & Steps & End & Final & _ & Clean & _ & Address & _).
  rewrite Cont in Address. subst x. split; [reflexivity|]. split; [exact Whole|].
  destruct (Typed (site_result site) Sig) as [ys Packet].
  assert (Effect : LinkedIR.E_link L (env A) site xs m o t).
  { refine (LinkedIR.compiled_return _ _ _ _ _ _ _ _ _ Route Name Find _).
    apply (proj2 (LinkedPacket.buffer_prefix _ _ _ site xs _ _ _ _ _ _ sig Pre Cells Sig Code)).
    exists fr,fuel,ir,o. split; [exact First|]. split; [exact Neg|]. split; [exact Steps|].
    split; [exact End|]. split; [exact Final|]. split; [exact Clean|].
    destruct (site_result site),o; try contradiction; reflexivity. }
  split; [exact Effect|]. intros [_ Empty].
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canonical & _).
  exact (LinkedRows.E_link_boundary _ _ _ _ _ _ _ Envs Effect Canonical Empty Fit (ex_intro _ ys Packet)).
Qed.
End Transfer.

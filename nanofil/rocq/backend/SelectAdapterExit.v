(** The adapter returns one word even when the body returns void.
    It clears both halves for void and clears the [[lower]] for an
    integer or a double. Only a pointer supplies both halves. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditEffect Amd64AuditDecodeProof Amd64AllocatedHome Amd64StaticUsesLines Amd64File
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectCall
  SelectPanic SelectThunkExit SelectInline SelectRelease SelectReservation Amd64Xmm SelectMixed SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition source_arg (shadow zero : bool) :=
  if zero then imm 0 else reg (if shadow then "rcx" else "rdx").

Definition result_half (shadow zero : bool) v :=
  if zero then 0 else get_reg S64 (if shadow then RCX else RDX) v.

Definition save_half s v shadow zero := set_bytes
  (write_at S64 (bytes v) (tls s + offset shadow 0) (result_half shadow zero v)) v.

Section Exit.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig).
Let s := call_machine c.

(** The adapter writes a single through EDX. This clears the high half
    of RDX even when the body left those bits set in XMM0. *)
Lemma floating_word v k : Layout.float_class k = true ->
  moves a c lo l v (from_xmm k "xmm0" "d")
    (set_reg S64 RDX (wrap (width_of k) (xmm_bits v XMM0)) v).
Proof.
  intro Float. unfold from_xmm,ins0. do 3 eexists. split; [reflexivity|].
  assert (Decode : file_decode code (ins0 (Layout.xmm_move k)
    [reg "xmm0"; reg (reg_name "d" (match k with Single => true | _ => false end))]) =
    Some (Extra (Scalar (FromXmm (width_of k) XMM0 RDX)))) by (destruct k; easy).
  split; [eexists; split; [exact Decode|intros; discriminate]|].
  intros h pc. rewrite (proj1 (scalar_progress a h pc _ _ _ Decode)). cbn [xmm_step].
  destruct k; try discriminate; unfold set_reg; cbn [width_of merge_reg];
    rewrite ?wrap_wrap,?wrap_wider by (cbn; lia); reflexivity.
Qed.

Lemma save_result v shadow zero : inline_space c -> backed c v -> get_reg S64 RBX v = tls s ->
  moves a c lo l v [ins "mov" "q" [source_arg shadow zero; mem (offset shadow 0) "rbx"]]
    (save_half s v shadow zero).
Proof.
  intros Space Back Base.
  destruct (inline_word c v shadow 0 Space Back ltac:(lia)) as (Low & High & Map & _).
  fold s in Low,High,Map. set (p := tls s + offset shadow 0) in *.
  assert (Addr : effective_address (mkAddress RBX (offset shadow 0)) v = p).
  { change (wrap S64 (get_reg S64 RBX v + offset shadow 0) = p). rewrite Base. apply wrap_small. lia. }
  destruct zero.
  - eexists _,_,_. split; [reflexivity|]. split.
    + exists (Basic (Immediate S64 0 (mkAddress RBX (offset shadow 0)))). split; [destruct shadow; reflexivity|].
      intros x n need Touch. rewrite file_attempted_basic in Touch.
      change (Some (effective_address (mkAddress RBX (offset shadow 0)) v,8,Write) = Some (x,n,need)) in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. left. do 6 right. split; [reflexivity|].
      exists 0. split; [lia|]. unfold p,s,offset. destruct shadow; [right|left]; ring.
    + intros h pc. set (ln := Ins _ _ _).
      assert (Decode : audit_decode (helper_form ln) = Some (Immediate S64 0 (mkAddress RBX (offset shadow 0))))
        by (destruct shadow; reflexivity).
      unfold file_step. rewrite (audit_decode_sound _ _ _ _ _ Decode). cbn [audit_step].
      rewrite Addr,Map. destruct shadow; reflexivity.
  - eapply decoded_move with (i:=IStore S64 (if shadow then RCX else RDX) (mkAddress RBX (offset shadow 0)));
      [auto|destruct shadow; reflexivity| |].
    + intros x n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. do 6 right. split; [reflexivity|].
      exists 0. split; [lia|]. unfold p,s,offset. destruct shadow; [right|left]; ring.
    + intro h. cbn [Amd64Step.step]. now rewrite Addr,Map.
Qed.

Definition clear_half (r : ret_type) (shadow : bool) :=
  match r with RVoid => true | RClass P => false | _ => shadow end.

(** A double arrives in XMM0. After the exception test, the adapter
    moves all 64 bits to RDX and uses the same stores as for a long. *)
Definition double_result r := match r with RClass Double => true | _ => false end.
Definition staged r v := if double_result r then set_reg S64 RDX (wrap S64 (xmm_bits v XMM0)) v else v.
Definition stage_lines r := if double_result r then from_xmm Double "xmm0" "d" else [].

Lemma stage_result {result : FileCall.exit_contract} r v tail pc post :
  (forall i, fragment result a c ge lo post tail i l (staged r v)) ->
  fragment result a c ge lo post (stage_lines r ++ tail) pc l v.
Proof.
  unfold staged,stage_lines. destruct (double_result r); intro More; [|apply More].
  eapply before_report; [exact (floating_word v Double eq_refl)|apply More].
Qed.

Lemma exit_lines r res done n : In r [RVoid; RClass W; RClass L; RClass P; RClass Double] ->
  Abi.adapter_return r = Some res ->
  tl (generic_entry_call res n done) = release n ++
    [ins "test" "b" [imm 1;reg "al"]; ins0 "jnz" [sym done]] ++ stage_lines r ++
    [ins "mov" "q" [source_arg false (clear_half r false); mem (offset false 0) "rbx"];
     ins "mov" "q" [source_arg true (clear_half r true); mem (offset true 0) "rbx"];
     ins "mov" "l" [imm 8;reg "edx"];label done].
Proof. intros [<-|[<-|[<-|[<-|[<-|[]]]]]] H; injection H as <-; reflexivity. Qed.

Definition result_buffer r v := save_half s (save_half s v false (clear_half r false)) true (clear_half r true).

Lemma buffer_stack r v p : inline_space c -> backed c v ->
  limit s - stack_slack <= p <= stack s ->
  read_at S64 (bytes (result_buffer r v)) p = read_at S64 (bytes v) p.
Proof.
  intros Space Back Range.
  assert (Away : forall shadow, p+8 <= tls s + offset shadow 0 \/ tls s + offset shadow 0 + 8 <= p).
  { intro shadow. destruct (inline_word c v shadow 0 Space Back ltac:(lia)) as (_ & _ & _ & Apart).
    fold s in Apart. specialize (Apart (Z.max p (tls s + offset shadow 0))). lia. }
  unfold result_buffer,save_half. rewrite !bytes_set_bytes. now rewrite !read_write_at_apart by apply Away.
Qed.

(** Both adapters can pass arguments on the stack. Only the adapter
    that promotes the packet saves two extra registers. *)
Definition save_size (extra : bool) := if extra then 16 else 0.
Definition extra_pops (extra : bool) := if extra then
  [ins "pop" "q" [reg "r13"]; ins "pop" "q" [reg "r12"]] else [].

(** The adapter has already called the body. Only ordinary instructions
    and a label remain between the return and the caller's size check. *)
Lemma routed_exit {E : OpenIR.effect} {result : FileCall.exit_contract} (route : routing a)
    r res done drop extra post pc v :
  let lines := tl (generic_entry_call res drop done) ++ extra_pops extra ++
    [ins "pop" "q" [reg "rbx"]; ins0 "ret" []] in
  In r [RVoid; RClass W; RClass L; RClass P; RClass Double] -> Abi.adapter_return r = Some res ->
  fragment result a c ge lo post lines pc l v ->
  SelectRun.fragment_with a E (policy_of route) FileCall.owned result ge lo c post lines pc l v.
Proof.
  intros lines Kind Res. apply SelectRun.instruction_fragment_lift.
  unfold lines. rewrite (exit_lines _ _ _ _ Kind Res).
  apply Forall_forall. unfold release, stage_lines, extra_pops.
  destruct (drop >? 0), (double_result r), extra; intros i Member;
    repeat (destruct Member as [<-|Member]; [exact I || (intro u; apply (ordinary_here route); discriminate)|]); contradiction.
Qed.

Definition extra_words (extra : bool) before v p := if extra then
  read_at S64 (bytes v) p = get_reg S64 R13 before /\
  read_at S64 (bytes v) (p+8) = get_reg S64 R12 before else True.

Definition extra_restored (extra : bool) before p v := if extra then
  pop R12 (p+8) (get_reg S64 R12 before) (pop R13 p (get_reg S64 R13 before) v) else v.

Definition restored r v before extra h :=
  let u := set_reg S64 RDX 8 (result_buffer r (staged r (tested h v))) in
  let p := stack v + save_size extra in
  set_reg S64 RSP (p + 16) (pop RBX p (get_reg S64 RBX before) (extra_restored extra before (stack v) u)).

(** The body has already popped its own return address. The adapter
    releases any stack arguments before testing the exception bit.
    After copying the result it restores its registers in reverse order. *)
Theorem exit_adapter_by {result : FileCall.exit_contract} r res done pc v before drop extra post :
  let start := stack v + drop in let p := start + save_size extra in
  In r [RVoid; RClass W; RClass L; RClass P; RClass Double] -> Abi.adapter_return r = Some res ->
  inline_space c -> backed c v -> get_reg S64 RBX v = tls s -> get_reg S64 RAX v = 0 ->
  0 <= drop <= 496 -> limit s - stack_slack <= stack v -> p + 8 <= stack s ->
  (forall x, start <= x <= p+8 -> accessible S64 x v = true) -> extra_words extra before v start ->
  read_at S64 (bytes v) p = get_reg S64 RBX before ->
  (forall i z g h, stack z = p + 8 -> caller_pc z = read_at S64 (bytes v) (p+8) ->
    accessible S64 (stack z) z = true ->
    set_reg S64 RSP (stack z + 8) z = restored r (released drop g v) before extra h ->
    fragment result a c ge lo post [ins0 "ret" []] i l z) ->
  fragment result a c ge lo post
    (tl (generic_entry_call res drop done) ++ extra_pops extra ++
      [ins "pop" "q" [reg "rbx"]; ins0 "ret" []]) pc l v.
Proof.
  intros start p Kind Res Space Back Base Clear Drop Low High Map Extra BX ReturnStep.
  assert (Pos : 0 <= save_size extra) by (destruct extra; cbn; lia).
  pose proof (get_reg_range S64 RSP s) as Max. pose proof (get_reg_range S64 RSP v) as Min.
  fold (stack s) in Max. fold (stack v) in Min.
  rewrite (exit_lines r res done _ Kind Res), <- !app_assoc. apply release_step; [unfold stack_slack; lia|].
  intro g. set (w := released drop g v).
  assert (SP : stack w = start) by (unfold w; rewrite released_stack,wrap_small by lia; reflexivity).
  assert (Back' : backed c w) by (unfold backed,w; rewrite released_map; exact Back).
  assert (Base' : get_reg S64 RBX w = tls s) by (unfold w; rewrite released_reg by discriminate; exact Base).
  apply result_test; [apply clear_bit; unfold w; rewrite released_reg by discriminate; exact Clear|]. intro h.
  apply stage_result. intro ip.
  set (t := staged r (tested h w)). set (u := set_reg S64 RDX 8 (result_buffer r t)).
  assert (Bt : backed c t) by (unfold t,staged; destruct (double_result r); exact Back').
  assert (Xt : get_reg S64 RBX t = tls s) by (unfold t,staged; destruct (double_result r); exact Base').
  assert (Read : forall x, start <= x <= p+8 -> read_at S64 (bytes u) x = read_at S64 (bytes v) x).
  { intros x Span. change (read_at S64 (bytes (result_buffer r t)) x = read_at S64 (bytes v) x).
    rewrite buffer_stack by (try exact Space; try exact Bt; lia). unfold t,staged; destruct (double_result r);
      change (read_at S64 (bytes w) x = read_at S64 (bytes v) x); unfold w; now rewrite released_bytes. }
  assert (Maps : mapped u = mapped v) by (unfold u,t,staged; destruct (double_result r); exact (released_map drop g v)).
  eapply before_report; [apply save_result; [exact Space|exact Bt|exact Xt]|].
  eapply before_report; [apply save_result; [exact Space|exact Bt|exact Xt]|].
  eapply before_report with (v:=u); [apply small_constant; [unfold two32; lia|reflexivity]|].
  set (y := extra_restored extra before start u).
  assert (Stack : stack u = start) by (unfold u,t,staged; destruct (double_result r); exact SP).
  assert (Next : stack y = p).
  { unfold y,p. destruct extra; [|cbn [extra_restored save_size]; lia].
    unfold extra_restored,pop,stack. rewrite get_set_reg_other,get_set_reg_same by easy.
    cbn [save_size] in *. rewrite wrap_small by lia. lia. }
  enough (forall i, fragment result a c ge lo post
    [ins "pop" "q" [reg "rbx"]; ins0 "ret" []] i l y) as Finish.
  { unfold y in Finish. destruct extra; [|apply Finish]. cbn [extra_words] in Extra. destruct Extra as [R13val R12val].
    cbn [save_size] in *. set (q := pop R13 start (get_reg S64 R13 before) u).
    eapply before_report with (v:=q).
    { unfold q. apply pop_word; [reflexivity|eauto|exact Stack|fold s; lia| |].
      - unfold accessible. rewrite Maps. apply Map. lia.
      - rewrite Read by lia. exact R13val. }
    eapply before_report; [|apply Finish].
    apply pop_word; [reflexivity|eauto| |fold s; lia| |].
    - unfold q,pop,stack. rewrite get_set_reg_other,get_set_reg_same by easy. apply wrap_small. lia.
    - change (accessible S64 (start+8) u = true). unfold accessible. rewrite Maps. apply Map. lia.
    - change (read_at S64 (bytes u) (start+8) = get_reg S64 R12 before). rewrite Read by lia. exact R12val. }
  intro i. assert (Y : bytes y = bytes u /\ mapped y = mapped v) by (unfold y; destruct extra; now split).
  set (z := pop RBX p (get_reg S64 RBX before) y).
  assert (After : stack z = p + 8).
  { unfold z,pop,stack. rewrite get_set_reg_other,get_set_reg_same by easy. apply wrap_small. lia. }
  eapply before_report with (v:=z).
  { unfold z. apply pop_word; [reflexivity|eauto|exact Next|fold s; lia| |].
    - unfold accessible. rewrite (proj2 Y). apply Map. lia.
    - rewrite (proj1 Y),Read by lia. exact BX. }
  apply (ReturnStep _ z g h After).
  - unfold caller_pc. rewrite After. change (read_at S64 (bytes y) (p+8) = read_at S64 (bytes v) (p+8)).
    rewrite (proj1 Y). apply Read. lia.
  - rewrite After. change (accessible S64 (p+8) y = true). unfold accessible. rewrite (proj2 Y). apply Map. lia.
  - rewrite After.
    replace (p + 8 + 8) with (p + 16) by lia. unfold restored. fold w. rewrite SP. reflexivity.
Qed.

(** A return address inside this file resumes the suspended caller. *)
Theorem exit_adapter {result : FileCall.exit_contract} r res done pc v before last drop extra :
  let start := stack v + drop in let p := start + save_size extra in
  In r [RVoid; RClass W; RClass L; RClass P; RClass Double] -> Abi.adapter_return r = Some res ->
  inline_space c -> backed c v -> get_reg S64 RBX v = tls s -> get_reg S64 RAX v = 0 ->
  0 <= drop <= 496 -> limit s - stack_slack <= stack v -> p + 8 <= stack s ->
  (forall x, start <= x <= p+8 -> accessible S64 x v = true) -> extra_words extra before v start ->
  read_at S64 (bytes v) p = get_reg S64 RBX before ->
  line_at a (read_at S64 (bytes v) (p+8)) = Some last ->
  fragment result a c ge lo
    (fun dst next t => dst = Some (Resume last) /\ next = l /\
      exists g h, t = restored r (released drop g v) before extra h)
    (tl (generic_entry_call res drop done) ++ extra_pops extra ++
      [ins "pop" "q" [reg "rbx"]; ins0 "ret" []]) pc l v.
Proof.
  intros start p Kind Res Space Back Base Clear Drop Low High Map Extra BX Addr.
  refine (exit_adapter_by r res done pc v before drop extra _ Kind Res Space Back Base Clear Drop Low High Map Extra BX _).
  intros i z g h After Top OK Done.
  assert (Pos : 0 <= save_size extra) by (destruct extra; cbn; lia).
  eapply return_inside with (entry:=z) (resume:=last) (next:=l);
    [now rewrite Top|exact OK|reflexivity|fold s; lia|apply rt_refl|].
  split; [reflexivity|]. split; [reflexivity|]. now exists g,h.
Qed.

Lemma restored_word r v before extra h shadow :
  read_at S64 (bytes (restored r v before extra h)) (tls s + offset shadow 0) =
    result_half shadow (clear_half r shadow) (staged r v).
Proof.
  unfold restored,pop. cbn [bytes set_reg].
  replace (bytes (extra_restored extra before (stack v) (set_reg S64 RDX 8 (result_buffer r (staged r (tested h v))))))
    with (bytes (result_buffer r (staged r (tested h v)))) by (destruct extra; reflexivity).
  replace (result_half shadow (clear_half r shadow) (staged r v)) with
    (result_half shadow (clear_half r shadow) (staged r (tested h v))) by
    (unfold staged; destruct (double_result r),shadow; reflexivity).
  unfold result_buffer,save_half. rewrite !bytes_set_bytes. destruct shadow.
  - rewrite read_write_at_same. unfold result_half. destruct (clear_half r true);
      [reflexivity|apply wrap_small,get_reg_range].
  - rewrite read_write_at_apart by (left; change (tls s + 128 + 8 <= tls s + 384); lia).
    rewrite read_write_at_same. unfold result_half. destruct (clear_half r false);
      [reflexivity|apply wrap_small,get_reg_range].
Qed.
End Exit.

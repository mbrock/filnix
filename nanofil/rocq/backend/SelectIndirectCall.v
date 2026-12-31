(** An indirect call reads the selected entry from the function object.
    If that entry belongs to another file, the file runner applies
    the helper at the resolved address. The return must satisfy both
    the machine contract and the caller's IR effect. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Located Gimso
  SelectTerms SelectRep SelectFile SelectFragment SelectRuntime SelectImport SelectAdapterCall
  SelectFramedSafety OpenIR SelectIndirectLink SelectContext SelectIndirectExit SelectFreeDelivery SelectDriver.
From Backend Require SelectFreeLocated.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma nonzero_signature r args : Abi.call_signature r args <> Some 0.
Proof.
  assert (Digits : forall ks ds, Plan.all_some Abi.class_digit ks = Some ds -> 0 <= Abi.bijective_value ds).
  { induction ks as [|k ks IH]; intros ds H; cbn [Plan.all_some] in H.
    - injection H as <-. reflexivity.
    - destruct (Abi.class_digit k) as [d|] eqn:D; [|discriminate].
      destruct (Plan.all_some _ _) as [tail|]; [|discriminate]. injection H as <-.
      specialize (IH tail eq_refl). cbn [Abi.bijective_value]. destruct k; inversion D; lia. }
  unfold Abi.call_signature,Abi.signature,Abi.word_codes.
  destruct (Abi.ret_kinds _) as [ks|]; [|discriminate].
  destruct (Plan.all_some Abi.class_digit ks) eqn:R; [|discriminate].
  destruct (Plan.all_some Abi.class_digit (map Validate.arg_class args)) eqn:A; [|discriminate].
  pose proof (Digits _ _ R). pose proof (Digits _ _ A).
  cbn [fst snd]. destruct (andb _ _); [|discriminate].
  match goal with |- Some ?x <> _ => assert (Positive : 0 < x) by lia; generalize Positive; generalize x end.
  intros z Pos Eq. injection Eq as ->. lia.
Qed.

Section Transfer.
Context (w : SelectRuntime.world) (md : Syntax.module) {rt code} (a : addresses rt code)
  (ge : genv) (c : function_call).
Let lo := layout_of md.

Lemma resolved_entry site cfg b tag adapter base sig u f block q :
  let n := site_name site in let fast := sig =? tag in let p := if fast then base else base+8 in
  honest w rt -> function_lower w n = Some base -> indirect_row w md a ge n base b tag adapter ->
  represents_memory w u (c_mem cfg) -> In (IFunc f) md -> In block (fn_blocks f) ->
  In (RawCall (site_result site) (Tmp q) (site_args site)) (b_insts block) ->
  (List.length (site_args site) <= 32)%nat ->
  Abi.call_signature (site_result site) (site_args site) = Some sig -> get_reg S64 RSI u = base ->
  effective_address (mkAddress RSI (if fast then 0 else 8)) u = p /\ accessible S64 p u = true /\
  (if fast then entry_for a (word_at u p) (symbol_name b) else outside_entry a (word_at u p) adapter).
Proof.
  intros n fast p Honest Pin (_ & _ & _ & _ & _ & entry & generic & Outside & Row & Match)
    Hist F B I Width Sig Base.
  pose proof (get_reg_range S64 RSI u) as Range. rewrite Base in Range.
  destruct Row as [(Row & Tag & _ & Word)|(-> & _ & _ & _ & Bound & Read)].
  2: { destruct (Read _ _ Hist) as (_ & _ & Aux & Word).
       unfold p,fast. destruct (Z.eqb_spec sig 0) as [->|_]; [now apply nonzero_signature in Sig|].
       rewrite Word. split; [|now split].
       change (wrap S64 (get_reg S64 RSI u + 8) = base+8). rewrite Base. apply wrap_small. lia. }
  destruct (linked_fast _ _ Honest _ _ _ Row) as (addr & other & Lower & _ & Bound & Read).
  rewrite Pin in Lower. injection Lower as <-. destruct (Read _ _ Hist) as (Map & Fast & _ & _ & Aux & _).
  unfold p,fast. destruct (sig =? tag) eqn:E.
  - apply Z.eqb_eq in E. subst sig. rewrite Fast. split.
    + change (wrap S64 (get_reg S64 RSI u + 0) = base). rewrite Base,Z.add_0_r. now apply wrap_small.
    + split; [exact Map|]. exact (proj1 (proj2 (proj2 (Match _ _ _ _ _ F B I Width ltac:(lia) Sig)))).
  - rewrite (Word _ _ Hist). split; [|now split].
    change (wrap S64 (get_reg S64 RSI u + 8) = base+8). rewrite Base. apply wrap_small. lia.
Qed.

Theorem outside_step {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} l site xs ys b tag adapter base sig pc u f block q F thread D :
  let cfg := config_of lo l in let n := site_name site in let fast := sig =? tag in
  let symbol := if fast then symbol_name b else adapter in let k := address_of a (S pc) in
  let inner := mkFunctionCall symbol (callee b) ys (c_mem cfg) (push_address u k) in
  (if fast then indirect_call_conv (callee b) (site_result site) (site_args site) xs = Some (Converted ys None) else ys = xs) ->
  honest w rt -> function_lower w n = Some base -> indirect_row w md a ge n base b tag adapter ->
  promise OutsideStep w md a ge n base b tag adapter -> indirect_site ge cfg site ->
  (fast = true -> is_free_name n = false) -> (forall ds, site_result site <> CTuple ds) ->
  outer F = call_machine c -> top (call_machine inner) <> 0 ->
  represents_memory w u (c_mem cfg) -> In (IFunc f) md -> In block (fn_blocks f) ->
  In (RawCall (site_result site) (Tmp q) (site_args site)) (b_insts block) ->
  (List.length (site_args site) <= 32)%nat ->
  Abi.call_signature (site_result site) (site_args site) = Some sig -> get_reg S64 RSI u = base ->
  map_option (arg_x ge (fr_env (c_frame cfg))) (site_args site) = Some xs ->
  8 <= stack u <= stack (call_machine c) -> limit (call_machine c) - stack_slack <= stack u - 8 ->
  offered_indirect w md a c site inner pc F fast ->
  (if fast then registered_at w thread inner F D else registered_generic w thread inner F D) ->
  fragment result a c ge lo (fun dst last v =>
    dst = None /\ last = l /\ exists o m',
    returned_at F (rebind w D) inner k v site o m' fast /\
    (if is_free_name n then SelectFreeLocated.success ge l site xs m' /\ fn_ret (call_function inner) = RVoid
     else LinkedIR.accepted OutsideStep ge site xs (c_mem cfg) (if fast then observed (site_result site) o else o) m'))
    [if fast then fast_line else generic_line] pc l u.
Proof.
  intros cfg n fast symbol k inner Conversion H Pin Row Promise Site Ordinary Scalar Parent NZ Hist Fn Block At Width Sig Base Args Range Floor Offer Reg.
  destruct (resolved_entry site cfg b tag adapter base sig u f block q H Pin Row Hist Fn Block At Width Sig Base)
    as (Addr & Map & Target).
  specialize (Promise c site cfg xs pc u F thread D sig eq_refl Site
    (ex_intro _ f (ex_intro _ block (ex_intro _ q (conj Fn (conj eq_refl (conj Block At)))))) Args Sig Base Hist ys Conversion Offer Reg).
  fold fast in Addr,Map,Target,Promise. fold symbol in Promise.
  assert (Entry : entry_for a (word_at u (if fast then base else base+8)) symbol).
  { unfold symbol. destruct fast; [exact Target|now apply same_entry]. }
  destruct Entry as (Outside & key & Link & Reporter & NotCheck & Same).
  fold k inner in Promise. pose proof (proj1 (linked_functions _ _ H _ _ Pin)) as Object.
  set (line := ins "call" "q" [ind (Layout.mem (if fast then 0 else 8) "rsi")]).
  replace (if fast then fast_line else generic_line) with line by (unfold line; destruct fast; reflexivity).
  set (op := mkAddress RSI (if fast then 0 else 8)).
  assert (Decode : file_decode code line = Some (Extra (Indirect op))) by (unfold line,op; destruct fast; reflexivity).
  assert (Push : wrap S64 (stack u-8) = stack u-8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  fold op in Addr. split.
  { eexists. split; [exact Decode|]. intros p z r [Read|[_ Write]].
    - injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists n,(base-16). split; [exact Object|]. cbn [access_address]. rewrite Addr. destruct fast; intuition lia.
    - change (Some (wrap S64 (stack u-8),8,Syntax.Write) = Some (p,z,r)) in Write.
      rewrite Push in Write. injection Write as <- <- <-. left. left. intuition lia. }
  intro h. rewrite (indirect_external a h pc _ _ u key Decode ltac:(now rewrite Addr)
    ltac:(now rewrite Addr) ltac:(now rewrite Addr)),Reporter. apply String.eqb_neq in NotCheck. rewrite NotCheck.
  unfold helper_result. rewrite (proj1 (Same u)). destruct (Nat.ltb _ _) eqn:Short in Promise.
  { destruct Promise as (_ & No & Stop & _). rewrite No. unfold without_return,runtime_stop. rewrite (proj2 (Same u)),Stop. now left. }
  destruct (is_free_name n) eqn:IsFree.
  { assert (Generic : fast = false) by (destruct fast; [specialize (Ordinary eq_refl); discriminate|reflexivity]).
    destruct Row as (_ & _ & Row & _). rewrite IsFree in Row.
    destruct Row as (Name & Func & Tag & Adapter & _ & External & Linked & _).
    rewrite <- Name in External.
    rewrite Generic in Target,Link. rewrite (proj1 (proj2 Target)) in Link. injection Link as <-.
    rewrite Generic in Conversion,Promise,Offer,Reg |- *. subst ys. destruct Offer as (Cont & _ & Ctx & _ & _ & Entry).
    assert (Sym : symbol = "pizlonated2ET1065") by (unfold symbol; now rewrite Generic).
    assert (Void : fn_ret (call_function inner) = RVoid) by (change (fn_ret (callee b) = RVoid); now rewrite Func).
    destruct Promise as (p & words & Convert & [Data Aux] & Run).
    assert (Conv : indirect_call_conv (free_signature n) (site_result site) (site_args site) xs = Some (Converted [WPtr p] words))
      by (rewrite Name; exact Convert).
    rewrite Sym. destruct (call_helper rt "pizlonated2ET1065" u) as [v|].
    - destruct Run as [m Return].
      rewrite <- buffered_conversion in Convert.
      destruct (adapter_exit w c F D inner u p v m (buffer_args (site_args site)) thread site words Parent eq_refl NZ Ctx Entry Reg Void Scalar Convert Return)
        as [Bounds [o Done]]. rewrite Cont in Done.
      exists l. split; [apply rt_refl|]. left. do 3 (split; [reflexivity|]). exists o,m.
      split; [exact Done|]. split; [|exact Void]. split; [exact IsFree|]. split; [exact External|].
      split; [exists p,words; split; [exact Conv|exact (conj (Linked p _) (proj1 Return))]|exact Bounds].
    - destruct Run as (why & Stop & Allowed). unfold without_return,runtime_stop. rewrite Adapter,Stop.
      destruct Allowed as [->|(reason & Trap & Diagnosis)]; [now left|]. right. exists l,reason. split; [apply rt_refl|].
      split; [exact (SelectFreeLocated.failed md ge l site xs p words Site Args IsFree External Conv (Linked p _) reason Trap)|].
      destruct Diagnosis as [->|[-> Global]].
      + left. exists (fun _ => false),CNone. now left.
      + right. right. split; [reflexivity|]. split; [reflexivity|].
        rewrite <- Data in Global. exact Global. }
  destruct (call_helper rt symbol u) as [v|] eqn:Run.
  - exists l. split; [apply rt_refl|]. left. do 3 (split; [reflexivity|]).
    destruct Promise as (o & m & Delivery & Safe). exists o,m. split; [now apply ordinary_return with (environment b)|exact Safe].
  - destruct Promise as (why & Stop & Allowed). unfold without_return,runtime_stop. rewrite (proj2 (Same u)),Stop. now left.
Qed.
End Transfer.

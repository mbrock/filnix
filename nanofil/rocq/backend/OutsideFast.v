(** A named library function can have the tag that a pointer call
    tests. The caller then reads the first word of the function object.
    A missing binding for that word cannot send the call to the adapter. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Step Amd64Flow Amd64File
  Located Gimso SelectTerms SelectRep SelectFile SelectRuntime SelectImport OpenIR
  SelectCrossEdge FunctionImage SelectDriver SelectRouting.
From Backend Require OutsideRow LinkedPacket SelectFastGuard SelectSpill SelectALU ImagePolicy SelectRun.
Local Open Scope Z_scope.

(** The emitter omits the whole comparison for a long signature. A
    caller that does compare tags falls through on equality, even if
    the loader has no service for the address it will read. *)
Definition takes_fast tag actual := negb (tag =? Abi.never_signature) && (tag =? actual).

Lemma never actual : takes_fast Abi.never_signature actual = false.
Proof. reflexivity. Qed.

Section Image.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world).
Let A := files i.
Let a := addr A.

(** The named row and the actual object must agree. The caller may
    use an alias for the entry, so we recover its key from the address.
    The separate free proof must justify deallocation. *)
Definition resolve n tag :=
  match fast_object w n with
  | Some (actual,x) =>
      if takes_fast tag actual && negb (is_free_name n) && negb (x =? 0) then
        match FunctionImage.lookup files locate i x, external_at a x with
        | None, Some key =>
            match reporter_reason key with
            | None => if String.eqb key "filc_optimized_access_check_fail" then None else Some (x,key)
            | Some _ => None end
        | _,_ => None end
      else None
  | None => None end.

Lemma resolved n tag x key : resolve n tag = Some (x,key) ->
  tag <> Abi.never_signature /\ is_free_name n = false /\ fast_object w n = Some (tag,x) /\
  x <> 0 /\ FunctionImage.lookup files locate i x = None /\ outside_entry a x key.
Proof.
  unfold resolve. destruct (fast_object w n) as [[actual y]|]; [|discriminate].
  destruct (_ && _) eqn:Ok; [|discriminate].
  unfold takes_fast in Ok. rewrite !andb_true_iff,!negb_true_iff,!Z.eqb_neq,Z.eqb_eq in Ok.
  destruct Ok as [[ [Long Eq] Free] Nonzero]. subst actual.
  destruct (FunctionImage.lookup files locate i y) eqn:Away; [discriminate|].
  destruct (external_at a y) as [k|] eqn:Ext; [|discriminate].
  destruct (reporter_reason k) eqn:Report; [discriminate|].
  destruct (String.eqb _ _) eqn:Check; [discriminate|]. injection 1 as <- <-.
  apply String.eqb_neq in Check. unfold outside_entry. repeat split; try assumption.
  unfold FunctionImage.lookup in Away. fold A a in Away.
  destruct (line_at a y); [discriminate|reflexivity].
Qed.

(** The comparison runs before argument setup. Its proof needs the
    object header, not a service or equality of source types. *)
Lemma fall_through c lo l u n base tag actual x generic :
  honest w (rt A) -> function_lower w n = Some base -> fast_object w n = Some (actual,x) ->
  takes_fast tag actual = true -> represents_memory w u (lc_mem l) -> get_reg S64 RCX u = base ->
  SelectSpill.trace a c lo l (SelectFastGuard.compare_lines tag generic) u (fun v => SelectALU.unchanged u v RAX).
Proof.
  intros Honest Pin Obj Hit Mem Base. apply andb_true_iff in Hit as [_ Eq]. apply Z.eqb_eq in Eq. subst actual.
  destruct (linked_functions _ _ Honest _ _ Pin) as [Symbol Header].
  destruct (linked_fast _ _ Honest _ _ _ Obj) as (b & g & Lower & _ & _ & Words).
  rewrite Pin in Lower. injection Lower as <-. destruct (Words u _ Mem) as (_ & _ & Map & Tag & _).
  exact (SelectFastGuard.signature_equal a c lo l u n base tag generic Symbol (proj1 (Header u _ Mem)) Base Map Tag).
Qed.

(** For example, a caller may supply a W where the declaration says L.
    The service still needs the values converted for the declaration. *)
Definition bind s :=
  match OutsideRow.lookup w (site_name s), Abi.call_signature (site_result s) (site_args s) with
  | Some g, Some tag => if LinkedPacket.matched s g then
      option_map (fun dst => (g,tag,dst)) (resolve (site_name s) tag) else None
  | _,_ => None end.

Lemma binding s g tag dst : bind s = Some (g,tag,dst) ->
  OutsideRow.lookup w (site_name s) = Some g /\
  Abi.call_signature (site_result s) (site_args s) = Some tag /\
  LinkedPacket.matched s g = true /\ resolve (site_name s) tag = Some dst.
Proof.
  unfold bind. destruct (OutsideRow.lookup _ _) as [f|], (Abi.call_signature _ _) as [sig|]; try discriminate.
  destruct (LinkedPacket.matched s f) eqn:Hit; [|discriminate].
  destruct (resolve (site_name s) sig) as [target|] eqn:Target; [|discriminate].
  injection 1 as <- <- <-. repeat split; assumption.
Qed.

Lemma conversion s g tag dst xs ys : bind s = Some (g,tag,dst) ->
  (List.length (result_words (site_result s)) <= 2)%nat ->
  (List.length (return_words (fn_ret g)) <= 2)%nat ->
  SelectGenericWords.convert (fn_params g) (site_args s) xs = Some ys ->
  indirect_call_conv g (site_result s) (site_args s) xs = Some (Converted ys None).
Proof.
  intros H. destruct (binding _ _ _ _ H) as (_ & _ & Hit & _).
  exact (LinkedPacket.tag_hit s g xs ys Hit).
Qed.

Lemma address u : effective_address (mkAddress RSI 0) u = get_reg S64 RSI u.
Proof.
  unfold effective_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r. apply wrap_small,get_reg_range.
Qed.

Lemma outside relocate u x :
  word_at u (get_reg S64 RSI u) = x -> FunctionImage.lookup files locate i x = None ->
  FunctionImage.destination files locate relocate i fast_line u = None.
Proof.
  intros Word Away.
  change ((if accessible S64 (effective_address (mkAddress RSI 0) u) u then
    FunctionImage.lookup files locate i (word_at u (effective_address (mkAddress RSI 0) u)) else None) = None).
  rewrite address,Word,Away. now destruct (accessible _ _ _).
Qed.

(** A missing external binding is a stuck machine step. It is not a
    library refusal and does not select the second word instead. *)
Lemma unbound relocate p h u x :
  accessible S64 (get_reg S64 RSI u) u = true -> word_at u (get_reg S64 RSI u) = x ->
  FunctionImage.lookup files locate i x = None -> external_at a x = None ->
  FunctionImage.step files locate relocate i p h fast_line u = None.
Proof.
  intros Map Word Away Ext.
  unfold FunctionImage.step,foreign. rewrite (outside relocate u x Word Away).
  unfold FunctionImage.lookup in Away. fold A a in Away. destruct (line_at a x) eqn:Local; [discriminate|].
  assert (Stuck : file_step a h p fast_line u = None).
  { rewrite (extra_decoded a h p fast_line (Indirect (mkAddress RSI 0)) u eq_refl).
    cbn [extra_step]. unfold word_at in Word. now rewrite address,Map,Word,Local,Ext. }
  cbn beta iota zeta. fold A a.
  change (FunctionImage.routed_line files locate relocate i fast_line) with fast_line. now rewrite Stuck.
Qed.

(** The fast call reads the implementation at offset zero. The service
    must justify its answer or its stop at this key. The continuation
    takes responsibility for the result moves and the caller's IR step. *)
Theorem step (route:routing a) relocate
    (owned : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
    (result : FileCall.exit_contract) (E:OpenIR.effect) (cut:nat -> bool)
    (inv:function_call -> lconfig -> nat -> machine -> Prop) c l s g tag x key p u (accept:machine -> Prop) :
  let run := run_by route (OutsideStep:=E) owned result (env A) (layout_of (program A)) cut inv c in
  honest w (rt A) -> bind s = Some (g,tag,(x,key)) ->
  function_lower w (site_name s) = Some (get_reg S64 RSI u) -> represents_memory w u (lc_mem l) ->
  nth_error (code A) p = Some fast_line ->
  (forall z v, SelectRun.leaves (policy_of route) z v = ImagePolicy.leaves files locate relocate i z v) ->
  8 <= stack u -> owned c (lc_mem l) u (stack u-8) 8 Write ->
  (match call_helper (rt A) key u with Some v => accept v | None =>
    exists why, helper_stop (rt A) key u = Some why /\
      finished result (env A) (layout_of (program A)) c l (RuntimeStop key why) u end) ->
  (forall v, call_helper (rt A) key u = Some v -> accept v -> exists next,
    OpenLocated.open_lstep E (env A) (layout_of (program A)) l next /\ run (cut (S p)) next (S p) v) ->
  run false l p u.
Proof.
  intros run Honest Bound Pin Mem Line Policy Low Stack Answer Resume.
  destruct (binding _ _ _ _ Bound) as (_ & _ & _ & Hit).
  destruct (resolved _ _ _ _ Hit) as (_ & _ & Obj & _ & Away & Local & Ext & Reporter & Ne).
  destruct (linked_fast _ _ Honest _ _ _ Obj) as (b & generic & Lower & _ & _ & Words).
  rewrite Pin in Lower. injection Lower as <-. destruct (Words u _ Mem) as (Map & Word & _).
  pose proof (proj1 (linked_functions _ _ Honest _ _ Pin)) as Symbol.
  pose proof (address u) as Addr.
  assert (Decode : file_decode (code A) fast_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
  assert (Dispatch : forall h, file_step a h p fast_line u = helper_result (rt A) p key u).
  { intro h. unfold word_at in Word.
    rewrite (indirect_external a h p fast_line (mkAddress RSI 0) u key Decode ltac:(now rewrite Addr)
      ltac:(now rewrite Addr,Word) ltac:(now rewrite Addr,Word)),Reporter.
    apply String.eqb_neq in Ne. now rewrite Ne. }
  apply as_tree. eapply SelectRun.local_step; [exact Line| | | | |].
  { left. eexists. split; [exact Decode|]. intros y z r [Read|[_ Write]].
    + injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists (site_name s),(get_reg S64 RSI u-16). split; [exact Symbol|].
      right. right. left. cbn [access_address]. rewrite Addr. lia.
    + change (Some (wrap S64 (stack u-8),8,Syntax.Write) = Some (y,z,r)) in Write.
      pose proof (get_reg_range S64 RSP u) as Range. fold (stack u) in Range.
      rewrite wrap_small in Write by lia. injection Write as <- <- <-. left. exact Stack. }
  { rewrite Policy. change (ImagePolicy.leaves files locate relocate i fast_line u = false).
    unfold ImagePolicy.leaves,foreign. now rewrite (outside relocate u x Word Away). }
  all: unfold fast_line,ins in Dispatch; unfold helper_result in Dispatch;
    destruct (call_helper (rt A) key u) as [v|] eqn:H;
    [|destruct Answer as (why & Stop & Done); unfold without_return,runtime_stop in Dispatch; rewrite Stop in Dispatch].
  { intros h j t _ Go. rewrite Dispatch in Go. injection Go as <- <-.
    destruct (Resume v eq_refl Answer) as (next & Path & End).
    exists next. split; [now apply rt_step|now apply as_tree]. }
  { intros h j t _ Go. rewrite Dispatch in Go. discriminate. }
  { intros h j t _ Halt. rewrite Dispatch in Halt. discriminate. }
  { intros h j t _ Halt. rewrite Dispatch in Halt. now injection Halt as <- <-. }
  all: intros h _; rewrite Dispatch; do 2 eexists; reflexivity.
Qed.
End Image.

(** We link the same compiled integer caller to free instead of a
    floating-point function. The adapter reads the integer as a
    nonzero pointer without a [[lower]], so the check fails. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectFootprint Asm Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64File Gimso SelectRep SelectRuntime PlainHandles SelectImport SelectFree
  SelectIndirectLink Amd64ProcedureLoop SelectContext.
From Backend Require SelectFloatLink SelectGenericSend.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Module C := SelectFloatLink.

Definition ge := mkGenv C.md [(free_name,mkPtr 4096 (Fn free_name))] free_res.
Definition model := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True)
  (fun v m => word_at v 4104 = 8193) (fun _ _ => released)
  (fun _ => (0,0)) (fun _ => None) (sample_origins "caller" 112) 2064
  (fun n => if name_eqb n free_name then Some 4096 else None)
  (fun _ => False) (fun _ _ => False)
  (fun n => if name_eqb n free_name then Some (1065,8194) else None)
  (fun n => name_eqb n free_name) [] empty_frame (0,0).
Definition adapter := "pizlonated2ET1065".
Definition rt := mkLinkage (fun name => match label_pc C.code name with
  | Some pc => Some (sample_address pc)
  | None => if String.eqb name adapter then Some 8193 else if String.eqb name implementation then Some 8194 else None end)
  (fun _ _ => None) (fun name _ => if String.eqb name adapter then Some (FailedCheck 0 (Some InvalidFree)) else Some Exhausted).
Definition a : addresses rt C.code.
Proof.
  refine (Build_addresses rt C.code (address_of C.a) (line_at C.a) (address_word _ _ C.a) (located _ _ C.a) (covers _ _ C.a)
    (Amd64File.returns_to _ _ C.a) (enters_at _ _ C.a)
    (fun x => if x =? 8193 then Some adapter else if x =? 8194 then Some implementation else None) _ _).
  - intros x n. destruct (Z.eqb_spec x 8193) as [->|_]; [|destruct (Z.eqb_spec x 8194) as [->|_]; [|discriminate]];
      intro E; injection E as <-; now split.
  - intros name pc At. cbn [rt symbol_address]. now rewrite At.
Defined.

Lemma first_cell u k : let s := push_address u k in
  limit s - stack_slack + 8 <= stack s ->
  (forall x, cc s x -> mapped s x = true /\ ~ (limit s - stack_slack <= x < stack s + 8)) ->
  SelectGenericSend.cell_at s s 0 6442450961 0 -> SelectGenericSend.cell_at u u 0 6442450961 0.
Proof.
  intros s Low Clear [Data Aux].
  assert (Away : forall x, tls s + 128 <= x -> x + 8 <= tls s + 640 ->
    x + 8 <= stack s \/ stack s + 8 <= x).
  { intros x X Y. destruct (Z_le_gt_dec x (stack s)).
    - destruct (Z_le_gt_dec (x+8) (stack s)); [now left|].
      exfalso. apply (proj2 (Clear (stack s) ltac:(unfold cc,cc_at; lia))). lia.
    - specialize (Clear x ltac:(unfold cc,cc_at; lia)). lia. }
  assert (SP : stack s = wrap S64 (stack u - 8)).
  { unfold stack,s,push_address. rewrite get_set_reg_same by easy. apply wrap_wrap. }
  change (read_at S64 (write_at S64 (bytes u) (wrap S64 (stack u - 8)) k) (tls s + 128) = 6442450961) in Data.
  change (read_at S64 (write_at S64 (bytes u) (wrap S64 (stack u - 8)) k) (tls s + 384) = 0) in Aux.
  rewrite <- SP,read_write_at_apart in Data,Aux by (apply Away; lia). now split.
Qed.

Example linked_free E : needs_dynamic C.md = true /\ function_lower model free_name = Some 4096 /\
  accounts E model C.md a ge.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. intros _ n base Pin.
  cbn [model function_lower] in Pin. destruct (name_eqb n free_name) eqn:Name; [|discriminate].
  apply term_eqb_eq in Name. subst n. injection Pin as <-. right.
  exists (Binding implementation (free_signature free_name) ge),1065,adapter. split.
  - split; [reflexivity|]. split; [reflexivity|]. split.
    { do 4 (split; [reflexivity|]). do 4 (split; [reflexivity|]). split; [now exists 4096|].
      split; [exists 8194; repeat split|]. intros. exists Exhausted. split; [reflexivity|now left]. }
    split; [reflexivity|]. split; [now left|]. exists 8194,8193.
    split; [repeat split; discriminate|]. split.
    + left. split; [reflexivity|]. split; [unfold Abi.never_signature; lia|].
      split; [do 3 eexists; reflexivity|intros v m H; exact H].
    + intros f b q r args Fn B At. destruct (C.shape _ _ _ _ _ Fn B At) as [-> ->]. intros _ _ Bad. discriminate.
  - intros origin site cfg xs pc u F thread D sig _ _ (f & b & q & Fn & _ & B & At) Args Sig _ _.
    destruct (C.shape _ _ _ _ _ Fn B At) as [Result Arg]. rewrite Arg in Args. rewrite Arg,Result in Sig.
    change (Some 135 = Some sig) in Sig. injection Sig as <-.
    change (Some [WInt 6442450961] = Some xs) in Args. injection Args as <-.
    cbn zeta. intros ys -> (_ & _ & _ & _ & _ & Enter) _. rewrite Arg in Enter |- *.
    destruct Enter as (_ & Low & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [_ Clear] & _ & _ & Packet).
    destruct Packet as [(x & lw & Cell & -> & -> & _) _].
    destruct (first_cell u (address_of a (S pc)) Low Clear Cell) as [Data Aux].
    exists (mkPtr 6442450961 CNone), (Some ([L],[])). split; [rewrite Result,Arg; reflexivity|].
    split; [now split|]. exists (FailedCheck 0 (Some InvalidFree)). split; [reflexivity|].
    right. exists InvalidFree. split; [reflexivity|]. left. f_equal. symmetry. exact Aux.
Qed.

(** Calling free on a null pointer leaves the heap unchanged. This
    example checks that the adapter can return zero in that case.
    The model has no live objects, so the example cannot show a
    successful free of a non-null pointer. *)
Definition empty := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None).
Definition before := mkMachine (fun r => match r with RSP => 2048 | RBP => 2112 | RDI => 1024 | RDX => 8 | RSI => 4096 | _ => 0 end)
  (fun _ => false) (fun x => match x with 4104 => 1 | 4105 => 32 | _ => 0 end) (fun _ => true).
Definition entry := push_address before 777.
Definition after := set_reg S64 RSP 2048 entry.
Definition inner := mkFunctionCall adapter (free_signature free_name) [WInt 0] empty entry.
Definition caller := mkFunctionCall "caller" C.Body.caller [WPtr (mkPtr 4096 (Fn free_name))] empty before.
Definition ctx := Context before (lent caller) 777 [] empty_frame (plain (fun _ => False)) (fun _ => false) (fun _ => 0) [].

Example null_return : SelectGenericSend.cell_at before before 0 0 0 /\
  adapter_return model caller ctx empty_frame inner before (mkPtr 0 CNone) after empty.
Proof.
  split; [now split|]. split; [reflexivity|]. split.
  { split; [intros Bad; contradiction|]. cbn zeta. intros x Away _ _.
    change (~ (0 - 32768 <= x < 2048)) in Away.
    change (write_at S64 (bytes before) 2040 777 x = bytes before x).
    unfold write_at. apply write_bytes_outside. cbn. lia. }
  split; [reflexivity|]. split; [repeat split; try reflexivity; destruct r; reflexivity|].
  split.
  { intros x (Low & _). change (2048 + 0 <= x) in Low. split; [|reflexivity].
    change (read_at S64 (write_at S64 (bytes before) 2040 777) x = read_at S64 (bytes before) x).
    apply read_write_at_apart. cbn. lia. }
  do 2 (split; [reflexivity|]). split; [now split|]. do 2 (split; [reflexivity|]).
  split.
  { split; [constructor; intros; contradiction|].
    split; [apply plain_authorized|]. split; [apply plain_preserved|].
    split; [intros d Eq _; apply empty_shadows|].
    split; [intros d Eq _ x _ b obj Bad; contradiction|]. split; [auto|].
    intros d Eq _ t _ _. constructor; intros; contradiction. }
  split; [intros; now split|]. split; [intros; now split|].
  split; [unfold frame_storage,same_word; intros; repeat split; reflexivity|].
  split; [reflexivity|]. unfold cache_effect. change (may_publish model implementation) with false. intros; now split.
Qed.

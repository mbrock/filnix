(** The file check locates the public [[fast-generic-convention|adapter]] and its private body.
    The link supplies the word the adapter reads before it calls the body. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64File Amd64Compiled Amd64AuditCompiler Amd64LoopGuard Amd64ProcedureLoop Amd64StaticUsesLines
  Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectRouting.
From Backend Require Joint PacketRoot RootProvider SelectBodyEntry SelectCold SelectFastCall SelectScope ImageOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma local_body {count} (files : Fin.t count -> file) locate relocate i v target :
  line_at (addr (files i)) (word_at v (get_reg S64 RSI v)) = Some target ->
  ImagePolicy.leaves files locate relocate i SelectFastCall.indirect_line v = false.
Proof.
  intro At. unfold ImagePolicy.leaves,foreign,destination.
  assert (Decode : file_decode (code (files i)) SelectFastCall.indirect_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
  rewrite Decode. unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range.
  destruct (accessible S64 (get_reg S64 RSI v) v); [|reflexivity].
  unfold FunctionImage.lookup. rewrite At. destruct (Fin.eq_dec i i); [reflexivity|contradiction].
Qed.

Section Rows.
Context {count:nat} (raw : Fin.t count -> file) (V : @views count) (providers : list (name * Fin.t count)) (i:Fin.t count).
Variable os : list (list (list line)).
Let ls := output_lines os.
Variable md : Syntax.module.
Variable w : world.
Variable rt : linkage.
Variable a : addresses rt ls.
Variable mode : routing a.
Variable ge : genv.
Variable c : function_call.
Let f := call_function c.
Variable sites : function_call -> Prop.
Variable outside : Z -> Prop.
Let A := NextChoice.image raw (DirectManifest.owner providers) V i.

(** The call names a function in this module. Its entry item therefore
    passed the adapter check even if no previous call reached it. *)
Lemma find_variadic units locate relocate library provide marks {dyn} :
  all_in_family (Joint.selected_by raw units V providers locate relocate library provide marks dyn i os) md = true ->
  In (IFunc f) md -> variadic_func f = true ->
  exists x, In x (items md) /\ fn x = f /\ action x = Entry /\ Joint.adapter_ok raw V providers i os x = true.
Proof.
  intros Rows Member Var. apply In_nth_error in Member as [k Index].
  rewrite <- SelectScope.all_functions in Rows.
  destruct (SelectScope.selected_piece _ _ _ _ _ Rows Index eq_refl) as (xs & All & _).
  cbn [items_of] in All. destruct (setjmp_func f) eqn:Plain; [discriminate|].
  destruct (Abi.lower_function _ _) as [pl|] eqn:Plan; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:Ctx; [|discriminate].
  assert (X : In (Item k f pl rc Entry) (items md)).
  { apply item_origin. exists k,f,pl,rc. repeat split; try assumption. now left. }
  exists (Item k f pl rc Entry). split; [exact X|]. split; [reflexivity|]. split; [reflexivity|].
  pose proof (SelectScope.checked_on _ _ _ _ Rows X eq_refl) as Check.
  unfold Joint.selected_by in Check. apply andb_true_iff in Check as [Check _]. apply andb_true_iff in Check as [_ Check].
  cbn [action fn] in Check. now rewrite Var in Check.
Qed.

Lemma find_entry units locate relocate library provide marks {dyn} :
  all_in_family (Joint.selected_by raw units V providers locate relocate library provide marks dyn i os) md = true ->
  PacketRoot.Generic.ready w md c ->
  exists x, In x (items md) /\ fn x = f /\ action x = Entry /\ Joint.adapter_ok raw V providers i os x = true.
Proof.
  intros Rows Ready. destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (Member & Test & _).
  exact (find_variadic _ _ _ _ _ _ Rows Member (proj1 (proj1 (andb_true_iff _ _) Test))).
Qed.

(** The loader supplies the address of the private body. The checked
    listing shows that this address leads to the expected prologue. *)
Lemma prepared_rows dst x : code A = ls -> program A = md ->
  PacketRoot.adapter c = true -> honest w rt ->
  SelectInv.program_ok md ge -> force_pieces (module_code_allocated md) = Some os ->
  Amd64Labels.unique_labels ls = true -> label_pc ls (call_label c) = Some dst -> returns_outside a c ->
  sites_for_by (fun p u => SelectRouting.needs (code:=ls) w p /\ reaches mode c p u /\
    forall line, nth_error ls p = Some line -> stays mode line u) outside w md (ImageOrigin.lender c) a ->
  In x (items md) -> fn x = f -> action x = Entry -> Joint.adapter_ok raw V providers i os x = true ->
  FunctionImage.adapter_link w (File md ls rt a ge (table A)) f ->
  (forall u target, line_at a (word_at u (get_reg S64 RSI u)) = Some target -> stays mode SelectFastCall.indirect_line u) ->
  exists b bs im ws res address, RootProvider.rows w md os a mode ge c dst x b bs im ws res address outside.
Proof.
  intros Code Md Test Honest Program Built Unique Label Out Loans X Fn Act Ok Link Local.
  unfold PacketRoot.adapter in Test. apply andb_true_iff in Test as [Var Name]. apply String.eqb_eq in Name.
  fold f in Var,Name. rewrite Name in Label.
  unfold Joint.adapter_ok,Joint.adapter_listing in Ok. cbv zeta in Ok. fold A in Ok. rewrite Code,Md,Fn,Label in Ok.
  destruct (Abi.public_object f) as [[|need ws res]|] eqn:Object; try discriminate.
  destruct (label_pc ls (impl_symbol (pl_sig (lowered x)) (name_text (fn_name f)))) as [target|] eqn:Dest; [|discriminate].
  rewrite !andb_true_iff,Nat.eqb_eq,Nat.ltb_lt in Ok.
  destruct Ok as [[[[[[[[[_ _] Body] ->] Bound] Entry] _] Place] Apart] Open].
  destruct (SelectBodyEntry.body_spec _ _ _ Body) as (b & bs & im & rs & Blocks & Phis & [Layout _] & Ret & Image & _ & _ & Pos & Fits & Words & Free & Saved & Origin & Slots & Params & _).
  assert (Size : need = 8 * Z.of_nat (List.length (fn_params f))).
  { unfold Abi.public_object in Object. destruct (Abi.adapter_return _); [|discriminate]. rewrite Var in Object.
    injection Object as <- _ _. now rewrite Zlength_correct,length_map. }
  subst need. destruct Link as (address & Word & Read & Cell).
  exists b,bs,im,ws,res,address. unfold RootProvider.rows. cbv zeta. fold f. rewrite Name.
  do 5 (split; [assumption|]). split.
  { destruct (list_eq_dec _ _ _) as [Eq|]; [|discriminate].
    exact (SelectCold.subrows (pc:=O) (xs:=ls) dst _ (fun _ _ H => H) Eq). }
  do 21 (split; [assumption|]). split.
  { intros v m Mem. destruct (Cell v m Mem) as [Access Address]. split; [exact Access|].
    destruct (SelectWindows.item_facts _ _ X) as (_ & _ & Lower & _). rewrite Fn in Lower.
    change (line_at a (word_at v address) = Some (start os x)).
    rewrite (Address _ _ Lower Dest).
    exact (enters_at _ _ a _ _ Dest Bound Entry). }
  split; [intros; eapply Local; eassumption|]. split.
  - rewrite orb_true_iff,!Nat.leb_le in Apart. lia.
  - rewrite forallb_forall in Open. intros j Range. apply negb_true_iff, Open. rewrite in_seq. lia.
Qed.
Lemma prepared dst x : code A = ls -> program A = md ->
  PacketRoot.Generic.ready w md c -> PacketRoot.stack_space w c -> sites c -> honest w rt ->
  SelectInv.program_ok md ge -> force_pieces (module_code_allocated md) = Some os ->
  Amd64Labels.unique_labels ls = true -> label_pc ls (call_label c) = Some dst -> returns_outside a c ->
  sites_for_by (fun p u => SelectRouting.needs (code:=ls) w p /\ reaches mode c p u /\
    forall line, nth_error ls p = Some line -> stays mode line u) outside w md (ImageOrigin.lender c) a ->
  In x (items md) -> fn x = f -> action x = Entry -> Joint.adapter_ok raw V providers i os x = true ->
  FunctionImage.adapter_link w (File md ls rt a ge (table A)) f ->
  (forall u target, line_at a (word_at u (get_reg S64 RSI u)) = Some target -> stays mode SelectFastCall.indirect_line u) ->
  exists b bs im ws res address, RootProvider.ready w md os a mode ge c sites dst x b bs im ws res address outside.
Proof.
  intros Code Md Ready Space Support Honest Program Built Unique Label Out Loans X Fn Act Ok Link Local.
  pose proof (proj1 (proj2 (PacketRoot.Generic.initial_call _ _ _ Ready))) as Test.
  destruct (prepared_rows dst x Code Md Test Honest Program Built Unique Label Out Loans X Fn Act Ok Link Local)
    as (b & bs & im & ws & res & address & Rows).
  exists b,bs,im,ws,res,address. exact (conj Ready (conj Space (conj Support Rows))).
Qed.
End Rows.

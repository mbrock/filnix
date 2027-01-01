(** The caller writes each result even if the next instruction never
    reads it. We recover the destination from the original call and
    the definitions that survive in its allocated plan. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Compiled Located LocatedAllocation SelectDriver SelectFamilies
  SelectImportLane SelectInvoke SelectHomes.
From Backend Require SelectInvokeItems SelectInvokeSource SelectInvokeArguments SelectDirect
  SelectJumpInput SelectParityItems LocatedAbi LocatedBindings
  MarkCall SelectResult SelectCall SelectLanes SelectForwardTrace LocatedSlots ScalarSaved
  LocatedCallResults SelectRep.
Import ListNotations.

Section Call.
Context (md : Syntax.module) (x : plan_item) (eb : eblock) (idx : Z) (acts : list Plan.action)
  (b : block) (g : name) (args : list arg).
Let sy := module_symbols md.
Let f := fn x.
Let pl := lowered x.
Let rc := context x.
Let pm := placement_of x.
Let op := EPlain idx (PAbi acts).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some rc.
Hypothesis B : In b (fn_blocks f).
Hypothesis EB : In eb (allocated_blocks pl).
Hypothesis I : In op (eb_insts eb).

Local Definition writes d := In (Call d (Global g) args) (b_insts b) /\
  lower_inst sy [] nm_empty (FPlain (Call d (Global g) args)) = Some (PAbi acts).

Local Lemma defines d n k : writes d -> In (n,k) (result_tos d) ->
  In (n,k) (temp_defs f) /\ In n (einst_defs op).
Proof.
  intros [CallIn L] D.
  assert (Here : In (n,k) (inst_temp_defs (Call d (Global g) args))) by (destruct d; exact D).
  split.
  - apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact CallIn|exact Here].
  - change (In n (pinst_defs (PAbi acts))). rewrite <- (proj1 (LocatedAbi.direct_preserves _ _ _ _ _ _ _ L)).
    apply in_map_iff. now exists (n,k).
Qed.

Local Lemma placed d n k : writes d -> In (n,k) (result_tos d) -> proof_class k = false ->
  word_input x k (Tmp n) = true /\ temp_is_w rc n = class_eqb k W /\ (k = P -> root_slot x n = true).
Proof.
  intros Wr D Data. destruct (defines _ _ _ Wr D) as [Def Emit].
  assert (Live : In n (materialized f (allocated_blocks pl))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact EB|]. apply in_or_app. right.
    apply in_flat_map. now exists op. }
  destruct (SelectJumpInput.home _ _ x V M Low C _ _ Def Data Live) as [Word Root].
  split; [exact Word|]. split; [|exact Root]. unfold temp_is_w.
  rewrite (proj1 (SelectParityItems.home _ _ _ _ _ _ _ V M Low C Def Data)). now destruct k.
Qed.

Local Lemma integer n : word_input x (if temp_is_w rc n then W else L) (Tmp n) = true ->
  call_destination x (SelectResult.Plain (Some n)) = true.
Proof.
  unfold word_input,register_input,call_destination,destination_ok,spilled,rc. fold pm.
  destruct (pm_home pm n) as [r|off|] eqn:H; [| |discriminate].
  - rewrite (reg_at _ _ _ H),SelectForwardTrace.same_home_refl. exact (fun T => T).
  - rewrite (proj1 (spill_at _ _ _ H)). exact (fun T => T).
Qed.

Local Lemma lane p n : writes (CResult n (lane_class p)) -> import_destination x (Lane p n) = true.
Proof.
  intro Wr. destruct (placed _ n (lane_class p) Wr (or_introl eq_refl) ltac:(now destruct p)) as (Word & Width & _).
  cbn [import_destination]. change (SelectLanes.floating p) with (lane_class p). fold rc. rewrite Width.
  assert (Wide : class_eqb (lane_class p) W = false) by now destruct p. rewrite Wide.
  unfold word_input,register_input,spilled in Word. unfold spilled. fold pm in Word |- *. unfold rc.
  destruct (pm_home pm n) as [r|off|] eqn:H; [| |discriminate].
  - cbn [andb] in Word. rewrite orb_false_r in Word. now rewrite (reg_at _ _ _ H),SelectForwardTrace.same_home_refl,Word.
  - cbn [orb andb] in Word. now rewrite (proj1 (spill_at _ _ _ H)),Word.
Qed.

Local Lemma pointer n : writes (CResult n P) -> call_destination x (SelectResult.Pair n) = true.
Proof.
  intro Wr. destruct (placed _ n P Wr (or_introl eq_refl) eq_refl) as (Word & Width & Root).
  specialize (Root eq_refl). unfold word_input,register_input,spilled in Word.
  unfold call_destination,destination_ok. fold rc. fold pm in Word |- *. rewrite Width,Root. unfold rc.
  destruct (pm_home pm n) as [r|off|] eqn:H; [| |discriminate].
  - cbn [andb] in Word. rewrite orb_false_r in Word. now rewrite (reg_at _ _ _ H),SelectForwardTrace.same_home_refl,Word.
  - cbn [orb andb] in Word. rewrite (proj1 (spill_at _ _ _ H)),Word.
    unfold root_slot in Root. fold pm in Root. destruct (pm_lower pm n) as [|lo|] eqn:Lower; try discriminate.
    assert (Ne : off <> lo).
    { intros ->. pose proof (proj1 (defines _ n P Wr (or_introl eq_refl))) as Def.
      exact (LocatedSlots.root_excludes_payload _ _ _ _ _ _ _ V M Low (LocatedSlots.slot_context _ _ _ _ C)
        (LocatedBindings.inventory_in _ _ Def) (eq_sym Lower) (eq_sym H)). }
    now rewrite (proj2 (Z.eqb_neq _ _) Ne).
Qed.

(** Both words of a tuple are definitions at the same instruction.
    The register checker separates their registers and the frame
    allocator sees overlapping ranges if both spill. *)
Local Lemma longs n m : writes (CTuple [(n,L);(m,L)]) -> local_destination x (Longs n m) = true.
Proof.
  intro Wr. assert (Wide : forall a, In (a,L) [(n,L);(m,L)] -> wide_destination x a = true).
  { intros a D. destruct (placed _ a L Wr D eq_refl) as (Word & Width & _).
    unfold wide_destination. fold rc. rewrite Width. apply andb_true_iff. split; [reflexivity|].
    apply integer. now rewrite Width. }
  cbn [local_destination]. rewrite (Wide n (or_introl eq_refl)),(Wide m (or_intror (or_introl eq_refl))).
  cbn [andb]. apply negb_true_iff. fold pm. destruct (same_home _ _) eqn:Same; [|reflexivity].
  apply same_home_eq in Same. exfalso.
  assert (Ne : n <> m).
  { intros ->. pose proof (SelectInvokeSource.distinct _ _ _ _ _ _ _ V M B (proj1 Wr)) as E.
    unfold name_eqb in E. now rewrite term_eqb_refl in E. }
  apply Ne. destruct (pm_home pm m) as [r|off|a flag] eqn:H.
  - exact (LocatedCallResults.registers _ _ _ _ _ _ _ _ _ C EB I
      (proj2 (defines _ n L Wr (or_introl eq_refl)))
      (proj2 (defines _ m L Wr (or_intror (or_introl eq_refl)))) Same H).
  - destruct (LocatedCallResults.simultaneous _ _ _ _ _ _ _ Low B (proj1 Wr) n m
      (or_introl eq_refl) (or_intror (or_introl eq_refl))) as [p Both].
    exact (LocatedSlots.overlapping_payloads _ _ _ _ _ _ _ _ V M Low (LocatedSlots.slot_context _ _ _ _ C)
      Both (eq_sym Same) (eq_sym H)).
  - destruct (placed _ m L Wr (or_intror (or_introl eq_refl)) eq_refl) as [Word _].
    unfold word_input,register_input,spilled in Word. fold pm in Word. now rewrite H in Word.
Qed.

Local Lemma destination out : writes (binding_of rc out) -> local_destination x out = true.
Proof.
  destruct out as [[[n|]|n]|p n|n m]; intro Wr; [|reflexivity|now apply pointer|now apply lane|now apply longs].
  apply integer. set (k := if temp_is_w rc n then W else L). change (writes (CResult n k)) in Wr.
  exact (proj1 (placed _ n k Wr (or_introl eq_refl) ltac:(unfold k; now destruct (temp_is_w rc n)))).
Qed.
End Call.

Local Lemma entry x op idx out n tag args : decode_named op = Some (idx,out,TEntry n tag,args) ->
  local_destination x out = true -> import_destination x out = true.
Proof.
  intro Dec. destruct out; try exact (fun H => H).
  rewrite (named_spec _ _ _ _ _ Dec) in Dec. discriminate.
Qed.

(** The original result and the next source instruction decide all
    operand checks. The target and packet rules can use the original
    return type and argument list without decoding either again. *)
Theorem source md x j eb off idx acts t q ws :
  valid md = Some true -> In x (items md) ->
  action x = Instruction j eb off (EPlain idx (PAbi acts)) -> In (AInvoke t q ws) acts ->
  let op := EPlain idx (PAbi acts) in
  rc_framed (context x) = true /\ (SelectRep.depth (context x) mod 16 = 0)%Z /\
  exists b d args rest,
    nth_error (fn_blocks (fn x)) j = Some b /\
    SelectDirect.call_suffix b eb off = Call d (Global (MarkCall.symbol t)) args :: rest /\
    fast_args args = ws /\ forallb (mixed_argument x) args = true /\
    (SelectInvokeSource.accepts t rest d <-> exists out,
      binding_of (context x) out = d /\ type_of (context x) out = result_ret d /\
      match t with
      | TImplementation n s => decode_scalar op = Some (idx,out,n,s,args) /\
          ScalarSaved.direct_source (SelectDirect.call_suffix b eb off) (context x) out n args = true /\
          local_destination x out = true
      | TEntry n tag => decode_named (unmark op) = Some (idx,out,TEntry n tag,args) /\
          source_ok (SelectDirect.call_suffix b eb off) (binding_of (context x) out) n args = true /\
          import_destination x out = true end).
Proof.
  intros V M A Inv op.
  destruct (SelectInvokeArguments.source _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (b & d & args & rest & B & S & U & Mixed & Test).
  destruct (SelectInvokeItems.source_at _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (F & C & Frame & Align & b' & d' & xs & sig & c & tail & B' & S' & CallIn & _ & _ & _ & _ & W & _ & _ & Plan).
  rewrite B in B'. injection B' as <-. rewrite S in S'. injection S' as <- <- <-.
  split; [exact Frame|]. split; [exact Align|]. exists b,d,args,rest.
  split; [exact B|]. split; [exact S|]. split; [exact W|]. split; [exact Mixed|]. rewrite Test.
  split.
  2: { intros (out & _ & _ & Good). exists out. destruct t; destruct Good as (D & Src & _); now split. }
  intros [out Good]. exists out.
  assert (Bind : binding_of (context x) out = d).
  { rewrite S in Good. destruct t; destruct Good as [_ Src].
    - apply ScalarSaved.direct_source_spec in Src as (raw & Eq & _). now injection Eq as <- _.
    - apply source_spec in Src as (raw & Eq & _). now injection Eq as <- _. }
  split; [exact Bind|]. split.
  { rewrite <- Bind. destruct out as [[[n|]|n]|p n|n m]; reflexivity. }
  destruct (SelectInvokeArguments.site _ _ _ _ _ _ M A) as (Low & EB & I).
  assert (Dest : local_destination x out = true).
  { apply (destination md x eb idx acts b (MarkCall.symbol t) args V F Low C (nth_error_In _ _ B) EB I).
    rewrite Bind. exact (conj CallIn (Plan [] nm_empty)). }
  destruct t; destruct Good as [D Src]; split; [exact D| |exact D|]; split; try assumption.
  exact (entry _ _ _ _ _ _ _ D Dest).
Qed.

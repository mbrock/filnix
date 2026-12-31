(** Each [setjmp] instruction needs its own snapshot and jump
    buffer. The frame uses the name of the result to identify
    both slots. We show that lowering preserves the list of
    sites in the source and rejects a repeated name, even if
    the two calls use different buffers. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Fuse Abi Amd64ProofPrefix.
From Backend Require Compile Nfb.
From Backend Require Import Amd64FullCheck.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Tracking the sites

    A [[check]] can absorb the following access. A [setjmp]
    cannot serve as that access and remains a separate instruction.
    We keep the original order, including repeated names. *)

Local Definition site i :=
  match i with Let d W (Setjmp _) _ => [d] | _ => [] end.

Local Definition emitted_site fi :=
  match fi with FPlain i => site i | _ => [] end.

Definition source_sites f :=
  flat_map (fun b => flat_map site (b_insts b)) (fn_blocks f).

Local Lemma access_not_site st i q p ac :
  proven_access st i q p = Some ac -> site i = [].
Proof.
  destruct i as [d k op args| | | | | | | | | | ]; try reflexivity.
  destruct k; try reflexivity. destruct op; reflexivity || discriminate.
Qed.

Local Lemma step_sites single pr i rest fi take :
  fused_step single pr i rest = Some (fi,take) ->
  site i ++ flat_map site rest = emitted_site fi ++ flat_map site (remaining take rest).
Proof.
  unfold fused_step. intro Step.
  match type of Step with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] p]|]
  end.
  - destruct (_ && _) in Step; [|discriminate].
    destruct (proven_access Heap i q (AtValue p)) as [a|] eqn:Access; [|discriminate].
    injection Step as <- <-. now rewrite (access_not_site _ _ _ _ _ Access).
  - unfold fused_inst in Step.
    repeat match type of Step with
    | (match proven_access ?st ?j ?q ?p with _ => _ end) = _ =>
        destruct (proven_access st j q p) eqn:Access
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Step as <- <-; try reflexivity.
    all: cbn [flat_map]; now rewrite (access_not_site _ _ _ _ _ Access).
Qed.

Local Lemma block_sites single ins pr acc code :
  fused_insts single ins pr acc = Some code ->
  flat_map emitted_site code = flat_map emitted_site (rev acc) ++ flat_map site ins.
Proof.
  remember (List.length ins) as fuel.
  assert (Len : (List.length ins <= fuel)%nat) by lia.
  clear Heqfuel. revert ins pr acc Len.
  induction fuel as [|fuel IH]; intros [|i rest] pr acc Len Run.
  1,3: injection Run as <-; unfold rev'; rewrite <- rev_alt; now rewrite app_nil_r.
  - inversion Len.
  - rewrite fused_cons in Run.
    destruct (fused_step _ _ _ _) as [[fi take]|] eqn:Step in Run; [|discriminate].
    assert (Short : (List.length (remaining take rest) <= fuel)%nat).
    { destruct take, rest; cbn [remaining tl List.length] in *; lia. }
    rewrite (IH _ _ _ Short Run). cbn [rev].
    rewrite flat_map_app, <- app_assoc. cbn [flat_map app]. rewrite app_nil_r.
    now rewrite (step_sites _ _ _ _ _ _ Step).
Qed.

Local Lemma prepared_sites ins :
  flat_map site (prepared_insts ins) = flat_map site ins.
Proof.
  induction ins as [|i rest IH]; [reflexivity|].
  rewrite prepared_cons. cbn [flat_map].
  unfold Amd64ProofMaps.prepare_check.
  destruct (prepared_cases i) as [Same|(q & lo & hi & r & al & args & Full & Kind)].
  - rewrite Same. destruct i; cbn [location flat_map]; now rewrite ?IH.
  - rewrite Full. destruct Kind; exact IH.
Qed.

Local Lemma fused_sites ps bs fs :
  fused_blocks ps bs = Some fs ->
  setjmp_sites fs = flat_map (fun b => flat_map site (b_insts b)) bs.
Proof.
  unfold fused_blocks. set (single := single_proofs _ _). clearbody single.
  revert fs. induction bs as [|b bs IH]; intros fs Run.
  - injection Run as <-. reflexivity.
  - cbn [map all_some prepared_block b_insts] in Run.
    destruct (fused_insts _ _ _ _) as [code|] eqn:Block in Run; [|discriminate].
    destruct (all_some _ _) as [tail|] eqn:Tail in Run; [|discriminate].
    injection Run as <-.
    change (flat_map emitted_site code ++ setjmp_sites tail =
            flat_map site (b_insts b) ++ flat_map (fun b => flat_map site (b_insts b)) bs).
    rewrite (block_sites _ _ _ _ _ Block), (IH _ Tail).
    cbn [rev flat_map app]. now rewrite prepared_sites.
Qed.

(** ## Rejecting a shared result

    The ABI lowerer checks names before assigning frame slots.
    A successful plan therefore records a different name for
    every static site, including those in unreachable blocks. *)

Local Lemma distinct_storage_sites sites ps bs ts storage :
  temp_storage sites ps bs ts = Some storage -> NoDup sites.
Proof.
  assert (Test : Validate.no_dups sites = true -> NoDup sites).
  { induction sites as [|d rest IH]; [constructor|].
    cbn [Validate.no_dups]. rewrite andb_true_iff, negb_true_iff. intros [Fresh Valid].
    constructor; [|now apply IH]. intro Here.
    assert (Found : Validate.mem d rest = true).
    { apply existsb_exists. exists d. split; [exact Here|apply term_eqb_refl]. }
    congruence. }
  intro Storage. apply Test. destruct sites as [|d rest]; [reflexivity|].
  cbn [temp_storage] in Storage.
  destruct (_ || _) eqn:OK in Storage; [discriminate|].
  apply orb_false_iff in OK as [_ H]. now apply negb_false_iff in H.
Qed.

Theorem distinct_setjmp_sites sy f p :
  lower_function sy f = Some p ->
  pl_sites p = source_sites f /\ NoDup (source_sites f).
Proof.
  unfold lower_function. intro Done.
  destruct (fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
  destruct (signature _ _); [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr payload] locals]|] eqn:Frame; [|discriminate].
  destruct (all_some _ _); [|discriminate].
  destruct (public_object _); [|discriminate]. injection Done as <-.
  unfold source_sites. rewrite <- (fused_sites _ _ _ Fused).
  split; [reflexivity|]. unfold frame_of in Frame.
  destruct (temp_storage _ _ _ _) eqn:Sites in Frame; [|discriminate].
  exact (distinct_storage_sites _ _ _ _ _ Sites).
Qed.

(** A function that never calls [setjmp] has no sites, so its entry
    code allocates no snapshot. Proofs about the entry of an ordinary
    function use this fact to drop the last part of [rentry_lines]. *)
Theorem no_setjmp_sites sy f p :
  lower_function sy f = Some p -> setjmp_func f = false -> pl_sites p = [].
Proof.
  intros Lower Plain. rewrite (proj1 (distinct_setjmp_sites _ _ _ Lower)).
  unfold source_sites. unfold setjmp_func in Plain.
  induction (fn_blocks f) as [|b bs IH]; [reflexivity|].
  cbn [existsb] in Plain. apply orb_false_iff in Plain as [Here Rest].
  cbn [flat_map]. rewrite (IH Rest), app_nil_r. clear -Here.
  induction (b_insts b) as [|i ins IH]; [reflexivity|].
  cbn [existsb] in Here. apply orb_false_iff in Here as [Head Tail].
  cbn [flat_map]. rewrite (IH Tail), app_nil_r.
  destruct i as [d k o args| | | | | | | | | | ]; try reflexivity.
  destruct k; try reflexivity. destruct o; try reflexivity. discriminate.
Qed.

Corollary no_entry_snapshots sy f p cx :
  lower_function sy f = Some p -> setjmp_func f = false ->
  Emit.entry_snapshots cx (Regs.share_param_lowers f p) = [].
Proof.
  intros Lower Plain. unfold Emit.entry_snapshots.
  assert (Sites : pl_sites (Regs.share_param_lowers f p) = []).
  { unfold Regs.share_param_lowers.
    destruct (Regs.shared_flights f); exact (no_setjmp_sites _ _ _ Lower Plain). }
  now rewrite Sites.
Qed.

(** ## Two buffers in one function

    The calls below save different buffers. Both emitters
    keep the values of this function in its frame. In both
    modes validation rejects a repeated result name before lowering.
    With distinct results the first piece supplies two addresses for
    the runtime. *)

Local Definition two_sites second :=
  mkFunc (TAtom "f") (TAtom "export") (RClass W) [(P,TAtom "p"); (P,TAtom "q")]
    [mkBlock (TAtom "entry") []
      [Let (TAtom "d") W (Setjmp SjSetjmp) [Tmp (TAtom "p"); Const 0];
       Let (TAtom second) W (Setjmp SjSetjmp) [Tmp (TAtom "q"); Const 0]]
      (JRet (Tmp (TAtom second)))].

(** Each call to [filc_jmp_buf_recreate] receives the address
    of a slot in the frame in its second argument. These are
    the only frame addresses loaded into that register here. *)
Local Definition buffer_address l :=
  match l with
  | Ins "lea" (Some "q") [OMem (LInt z) "rbp"; OReg "rsi"] => [z]
  | _ => []
  end.

Local Definition buffer_slots compiler second expected : Prop :=
  match compiler (Nfb.enc_module [IFunc (two_sites second)]) with
  | Compile.Pieces (piece :: _) =>
      option_map (fun chunks => flat_map buffer_address (List.concat chunks)) (piece tt) = expected
  | _ => False
  end.

Example duplicate_setjmp_rejected :
  let input := Nfb.enc_module [IFunc (two_sites "d")] in
  Compile.compile input = Compile.Refused "the checked module is not valid" /\
  Compile.compile_allocated input = Compile.Refused "the checked module is not valid".
Proof. vm_compute. split; reflexivity. Qed.

Example distinct_setjmp_buffers :
  buffer_slots Compile.compile "e" (Some [-80; -72]) /\
  buffer_slots Compile.compile_allocated "e" (Some [-80; -72]).
Proof. vm_compute. split; reflexivity. Qed.

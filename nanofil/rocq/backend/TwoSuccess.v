(** The caller sends seven and three to the adapter for close. A
    model helper returns the first word. We check the machine trace
    and derive the IR step for a caller that meets the entry contract. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
 Amd64ProcedureLoop Amd64File Gimso SelectRep SelectRuntime SelectContext SelectGenericSend SelectIndirectLink
 SelectImport SelectFramedSafety OpenIR SelectCrossEdge FunctionImage ImageViews OutsideRow OutsideReplay
 TwoBase TwoRows TwoDeliver.
From Backend Require ImageBuild NextChoice DirectManifest EchoFiles EchoScalar MachineReplay SelectLibrary LinkedIR
 BufferedOrigin SelectVariadicDepth.
Import ListNotations.
Local Open Scope Z_scope.
Definition guard u := let sp := stack (push_address u 0) in
  (tls u =? 128) && (98312 <=? sp) && (sp <? 131400).
Definition helpers := I.Helpers (fun name u => if String.eqb name (key true) && guard u
  then Some (EchoFiles.echo 8 u) else None) (fun _ _ => Some Exhausted).
Definition raw := ImageBuild.files T 0 (src miss) (ls miss) points 1 built choose helpers (fun _ _ => None).
Definition files := NextChoice.image raw (DirectManifest.owner []) V.
Definition A := files i.
Definition loc x := option_map (fun q => (i,q)) (line_at (addr A) x).
Definition args := [Arg W (Tmp (TAtom "x"));Arg W (Tmp (TAtom "y"))].
Definition out := CResult (TAtom "r") W.
Example replay : match MachineReplay.replay files loc (fun _ _ => None) 61 [] i 5 (input true) with
  | Some (_,_,p,u) => p = 82%nat /\ get_reg S64 RDX u = 7
  | _ => False end.
Proof. vm_compute. split; reflexivity. Qed.
Lemma word u m x : history u m -> 4080 <= x <= 5136 -> accessible S64 x u = true /\ word_at u x = word_at (input true) x.
Proof.
  intros [_ Keep] X. split.
  - apply all_mapped_spec. intros j J. apply Keep. change (0 <= j < 8) in J. unfold fixed. lia.
  - apply read_at_agree. intros j J. apply Keep. change (0 <= j < 8) in J. unfold fixed. lia.
Qed.
Lemma success D : row E_safe files loc i (active_world V i D) abort (sym true) (base true) (decl true)
  (adapter true) (key true) Adapter (tag true) out args.
Proof.
  unfold row. do 10 (split; [vm_compute; repeat split; discriminate || reflexivity|]). split.
  2: { change (fast_object (active_world V i D) (sym true)) with (Some (135,9487424)).
    do 5 (split; [reflexivity || discriminate|]). intros u m Rep.
    destruct (word u m 4096 Rep ltac:(lia)) as [B C], (word u m 4104 Rep ltac:(lia)) as [E G],
      (word u m 4112 Rep ltac:(lia)) as [H J]. change (base true) with 4096.
    change (4096+8) with 4104. change (4096+16) with 4112.
    rewrite B,C,E,G,H,J. vm_compute. repeat split. }
  constructor. unfold packet. cbv zeta. intros origin how s xs m p u F thread R Name Result Args Base Mem Dest
    Line Test Space Cont Valid Source Enter Reg.
  change (call_helper _ _ u) with (if guard u then Some (EchoFiles.echo 8 u) else None).
  destruct (guard u) eqn:G.
  2: { exists Exhausted. split; [reflexivity|left; exact I]. }
  unfold SelectLibrary.library_answer. cbv zeta.
  change (call_helper _ _ u) with (if guard u then Some (EchoFiles.echo 8 u) else None). rewrite G.
  unfold guard in G. rewrite !andb_true_iff,Z.eqb_eq,Z.leb_le,Z.ltb_lt in G. destruct G as [[Tls Low] High].
  pose proof Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canon & _).
  assert (RetW : Abi.result_ret (site_result s) = RClass W) by now rewrite Result.
  destruct (deliver 8 ltac:(easy) D (Binding (key true) (decl true) (env A)) xs m _ u F thread R s
    (Tmp (TAtom "x")) [Arg W (Tmp (TAtom "y"))] RetW eq_refl Tls Cont (conj Low High) Valid Enter Reg)
    as (z & Range & Delivered).
  exists (Ret (WInt z)),m. split; [exact Delivered|].
  pose proof (LinkedIR.accept_library _ _ _ _ _ _ (EchoScalar.scalar_effect (env A) s xs m z Canon RetW Range)) as [Safe Bound].
  split; [unfold effect; rewrite Name; exact Safe|exact Bound].
Qed.
Definition site := mkCallSite (TAtom "entry") out (sym true) args [] (JRet (Tmp (TAtom "r"))).
Definition links : LinkedIR.links := fun _ _ => None.
Lemma step D origin how cfg xs p u F thread R :
  let w := active_world V i D in let ge := env A in let k := address_of (addr A) (S p) in
  let c := invoke (Binding (key true) (decl true) ge) xs (c_mem cfg) u k in
  checked_indirect_site ge cfg site -> map_option (arg_x ge (fr_env (c_frame cfg))) args = Some xs ->
  get_reg S64 RSI u = base true -> represents_memory w u (c_mem cfg) ->
  nth_error (code A) p = Some generic_line ->
  nth_error (code A) (S p) = Some (ins "test" "b" [imm 1;reg "al"]) ->
  limit u <= stack (call_machine c) - 24 + SelectVariadicDepth.promotion_depth args ->
  continuation F = k -> valid_context w F c -> BufferedOrigin.generic w (program A) origin how F c args ->
  entered_generic F w c args -> registered_generic w thread c F R -> guard u = true ->
  exists o t e, SelectLibrary.library_delivery F (rebind w R) c k (EchoFiles.echo 8 u) site o t /\
    LinkedIR.accepted (LinkedIR.E_link links) ge site xs (c_mem cfg) o t /\
    returned_env out o (fr_env (c_frame cfg)) = Some e /\
    open_step (LinkedIR.E_link links) ge cfg (resume_external cfg site e t).
Proof.
  intros w ge k c Open Args Base Mem Line Test Space Cont Valid Source Enter Reg Guard.
  assert (Call : call_helper (rt A) (key true) u = Some (EchoFiles.echo 8 u)).
  { change (call_helper _ _ u) with (if guard u then Some (EchoFiles.echo 8 u) else None). now rewrite Guard. }
  destruct (OutsideRow.raw files loc i w abort (sym true) (base true) (decl true) (adapter true) (key true)
    links (tag true) origin how cfg site xs p u F thread R _ (success D) eq_refl eq_refl Open Args Base Mem
    Line Test Space Cont Valid Source Enter Reg Call) as (o & t & Delivery & Accepted & Step).
  pose proof Delivery as (K & ro & arrays & _ & _ & _ & _ & (body & _ & x & lw & cap & _ & _ & _ & Result) & _).
  cbn [site site_result out] in Result. subst o. eexists _,t,_. split; [exact Delivery|]. split; [exact Accepted|]. split; [reflexivity|apply Step; reflexivity].
Qed.

(** The generic entry must belong to the function that the pointer
    names. Its label and object header connect the converted arguments
    to the fixed adapter that receives them. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64ProcedureLoop Amd64File Amd64StaticUsesLines Gimso SelectTerms SelectRuntime SelectImport SelectIndirectLink
  SelectCrossEdge FunctionImage ImageViews SelectRep BufferedOrigin.
From Backend Require GenericMiss BufferEntry PacketRoot SelectDynamicForm SelectHomes LinkedIR.
From Backend Require FixedActivation Room.
Local Open Scope Z_scope.
Section Miss.
Context {extra : list Values.ptr}.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable i j : id.
Variable D d : footprint.
Let A := files i.
Let B := files j.
Let w := active_world V i D.
Let W := active_world V j d.
Lemma target p u q c how inner s cfg F ys sig result :
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d inner s cfg F ->
  honest w (rt A) -> Abi.call_signature (site_result s) (site_args s) = Some sig -> sig <> Abi.never_signature ->
  let f := call_function inner in let md := program B in
  variadic_func f = false -> (List.length (fn_params f) <= List.length (site_args s))%nat ->
  FixedActivation.headers W B f (get_reg S64 RSI u) q ->
  SelectDynamicForm.local_path md sig (site_args s) result (IFunc f) = true ->
  FixedActivation.target W B (with_arguments inner ys).
Proof.
  intros (_ & _ & _ & _ & _ & xs & g & symbol & tag & thread & _ & _ & _ & _ & _ & Lower & Rep & Signature &
    Mismatch & _ & _ & _ & _ & _ & Name & _ & _ & Label & Child & _) Honest Sig NotNever.
  rewrite Sig in Signature. injection Signature as <-. destruct Mismatch as [Bad|[_ Miss]]; [contradiction|].
  subst inner. intros f md Fixed Enough Header Path.
  unfold f in *. cbn [call_function] in Fixed,Enough,Header,Path.
  change (function_lower W (fn_name g) = Some (get_reg S64 RSI u) /\
    exists r, label_pc (code B) symbol = Some r /\ FixedActivation.headers W B g (get_reg S64 RSI u) r /\
    exists pl, Abi.lower_function (Abi.module_symbols md) g = Some pl /\
      exists rc, allocated_context (Abi.module_symbols md) g pl = Some rc /\
      16 + stack_bytes (SelectHomes.stack_words g) + Z.max 0 (SelectRep.depth rc) <= stack_slack).
  split; [rewrite Name; exact Lower|]. exists q. split; [exact Label|]. split; [exact Header|].
  destruct (proj2 Header Fixed) as (t & need & ws & res & pc & Obj & _ & Fast & _).
  destruct (linked_fast _ _ Honest _ _ _ Fast) as (b & generic & Pin & _ & _ & Read).
  rewrite Name in Pin. fold w in Lower. rewrite Lower in Pin. injection Pin as <-.
  destruct (Read u _ Rep) as (_ & _ & _ & Word & _).
  unfold SelectDynamicForm.local_path in Path. rewrite Obj in Path.
  destruct (Abi.lower_function _ _) as [pl|] eqn:Plan; [|discriminate].
  destruct (t =? sig) eqn:E; [apply Z.eqb_eq in E; congruence|].
  destruct (allocated_context _ _ _) as [rc|] eqn:Context; [|discriminate].
  exists pl. split; [reflexivity|]. exists rc. split; [exact Context|].
  apply andb_true_iff in Path as [Path _]. apply andb_true_iff in Path as [_ Path].
  apply orb_true_iff in Path as [Short|Long].
  - apply andb_true_iff in Short as [Short _]. apply Nat.ltb_lt in Short. lia.
  - apply andb_true_iff in Long as [Long _]. apply andb_true_iff in Long as [_ Room]. apply Z.leb_le in Room. lia.
Qed.
Lemma activation inner ys s :
  let child := with_arguments inner ys in
  FixedActivation.target W B child -> BufferedOrigin.laws W (program B) child ->
  BufferedOrigin.room (program B) child ->
  BufferedOrigin.packet_entry W (program B) child s (call_arguments inner) ->
  FixedActivation.entry W B child (packet ys (call_arguments inner)).
Proof.
  intros child Target Laws Space Entry. split; [exact (BufferedOrigin.source_ok _ _ _ _ _ Entry)|].
  intros _. split; [exact Target|].
  split; [exact (conj Laws Space)|]. exists s,(call_arguments inner). split; [exact Entry|auto].
Qed.
End Miss.

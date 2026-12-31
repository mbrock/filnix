(** A caller may itself have received a packet of variadic arguments.
    We recover the types of its named arguments and establish which
    objects its first [[frame]] can reach. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Validate Identity ExternalCalls ExternalMachine Steps.
From Backend Require Import LocatedAllocation LocatedLive LocatedCuts LocatedSharedCaps OpenIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush Gimso SelectDriver Located SelectImportLive OpenLocated ImageViews FunctionImage.
From Backend Require PacketRoot BufferBody BufferedOrigin SelectTyped LocatedTyped ImageExtended LinkedRows Marked SelectRetained SelectImport SelectGenericSend Amd64Memory Amd64Word LocalPath DirectManifest NextChoice SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

Lemma sent c R v i args xs : SelectGenericSend.packet_at c R v i (SelectImport.buffer_args args) xs ->
  Forall2 form (map arg_class args) xs.
Proof.
  revert i xs. induction args as [|[k src] rest IH]; intros i [|x xs] Given; try solve [destruct k; contradiction|contradiction|constructor].
  destruct k; destruct Given as ((data & aux & [Read _] & Desc) & Tail); constructor; try exact (IH _ _ Tail);
    destruct x; try contradiction; first [destruct Desc as [_ [_ Eq]]; rewrite <- Eq; apply Amd64Word.wrap_range|
    destruct Desc as [Addr _]; unfold form,pointer_bound; rewrite <- Addr,<- Read; apply Amd64Memory.read_at_range].
Qed.

Definition args_of how c := match how with BufferedOrigin.ordinary => (call_arguments c,call_arguments c)
  | BufferedOrigin.packet ys xs => (ys,xs) end.
Lemma inputs w md c how : validated md -> BufferedOrigin.source w md c how ->
  In (IFunc (call_function c)) md /\ canonical_memory (call_memory c) /\ freed_empty (m_regions (call_memory c)) /\
  Forall2 form (map fst (fn_params (call_function c))) (firstn (length (fn_params (call_function c))) (fst (args_of how c))).
Proof.
  intros V S.
  assert (Packet : forall ys xs, BufferedOrigin.packet_ready w md c ys xs ->
    In (IFunc (call_function c)) md /\ canonical_memory (call_memory c) /\ freed_empty (m_regions (call_memory c)) /\
    Forall2 form (map fst (fn_params (call_function c))) (firstn (length (fn_params (call_function c))) ys)).
  { clear S. intros ys xs S.
    destruct S as (M & _ & _ & B & _ & site & words & K & ro & fr & (_ & _ & Conv & _ & Data & _) & _).
    split; [exact M|]. split; [exact (BufferBody.memory_ok _ _ _ B)|]. split; [exact (proj2 (BufferBody.regions _ _ _ B))|].
    pose proof (sent _ _ _ _ _ _ Data) as Forms. cbn [BufferedOrigin.with_arguments call_arguments] in Forms,Conv.
    unfold indirect_call_conv in Conv. destruct (Nat.ltb _ _) eqn:Len; [discriminate|].
    destruct (map2_option _ _ _) as [zs|] eqn:Map; [|discriminate]. injection Conv as <- <-.
    assert (Typed : Forall2 form (map fst (fn_params (call_function c))) zs).
    { eapply convert_words; [exact Forms|rewrite length_map with (f:=arg_class); now apply Nat.ltb_ge|rewrite firstn_map; exact Map]. }
    cbn [args_of fst]. rewrite firstn_all2; [exact Typed|apply Forall2_length in Typed; rewrite length_map in Typed; lia].
  }
  destruct how as [|ys xs]; [|exact (Packet ys xs S)].
  - cbn [BufferedOrigin.source] in S. destruct (BufferedOrigin.fixed_buffer c).
    + destruct S as (_ & site & xs & P & _). exact (Packet (call_arguments c) xs (BufferedOrigin.source_ok _ _ _ _ _ P)).
    + assert (H : SelectTyped.inputs_ok md c /\ freed_empty (m_regions (call_memory c))).
    { cbn [BufferedOrigin.source] in S. destruct (PacketRoot.adapter c).
      - split; [|exact (proj2 (PacketRoot.Generic.initial_regions _ _ _ S))].
        destruct (PacketRoot.Generic.initial_call _ _ _ S) as (M & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
          args & pl & rc & K & ro & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Ptr & A) & _).
        exact (conj M (conj (PacketRoot.Generic.initial_bytes _ _ _ S) (conj Ptr A))).
      - exact (conj (SelectTyped.fixed_inputs _ _ _ V S) (proj2 (SelectRuntime.initial_regions _ _ _ S))). }
    destruct H as [(M & Bytes & Ptr & Args) Empty]. split; [exact M|]. split; [exact Bytes|]. split; [exact Empty|].
    assert (P : Forall bounded_word (firstn (length (fn_params (call_function c))) (call_arguments c))).
    { apply Forall_forall. intros x X. eapply Forall_forall; [exact Ptr|].
      rewrite <- (firstn_skipn (length (fn_params (call_function c))) (call_arguments c)). apply in_or_app. now left. }
    cbn [args_of fst]. clear - P Args. unfold LocatedTyped.canonical_args in Args. induction Args; [constructor|]. inversion P; subst.
    constructor; [destruct H as [C _]; destruct x,y; first [exact C|assumption]|auto].
Qed.

Lemma members live md cs ds : LocatedLive.stack live md cs ds ->
  forall p, In p ds -> In (IFunc (fr_fn (fst p))) md.
Proof.
  intro Stack. induction Stack; intros p H0'; [contradiction|]. destruct H0' as [<-|Tail]; [assumption|now apply IHStack].
Qed.
Section Image.
Context {count:nat}.
Variable raw : Fin.t count -> file.
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable i : Fin.t count.
Let A := files i.
Let ge := env A.
Let md := program A.
Lemma start how c fr fuel first :
  valid (ge_module ge) = Some true -> In (IFunc (call_function c)) (ge_module ge) ->
  canonical_memory (call_memory c) -> freed_empty (m_regions (call_memory c)) ->
  Forall2 form (map fst (fn_params (call_function c))) (firstn (length (fn_params (call_function c))) (fst (args_of how c))) ->
  packet_frame (call_function c) (args_of how c) = Some fr ->
  ImageExtended.entry_account files V L first i c how -> ImageExtended.needs files L i ->
  LocalPush.state files ge (call_memory c) (mkConfig fr [] (call_memory c) fuel).
Proof.
  intros Valid Member Canon Empty Forms Frame [_ Account] Need.
  destruct (Account Need) as (_ & Src & G & Packet).
  destruct (args_of how c) as [ys xs] eqn:Args.
  assert (Clean : Forall (clean (call_memory c)) ys /\ Forall (clean (call_memory c)) xs).
  { destruct how; injection Args as <- <-.
    - split; exact (source_words _ _ _ Src).
    - destruct Src as [Gl [Aux _]]. destruct Packet as [Y X]. split;
        apply (source_words ge); split; [exact Gl|now split|exact Gl|now split]. }
  destruct Clean as [Y X]. split; [exact Canon|]. split; [exact G|]. split.
  - split; [exact I|]. exact (entry_form _ _ _ _ Valid Member Forms Frame).
  - split.
    + split; [|constructor]. split; [apply LocalPath.initial; exact (conj (proj1 Src) (conj (proj1 (proj2 Src)) (fun _ H => False_rect _ H)))|].
      split; [exact (Marked.clean_packet _ _ _ _ _ _ Y X Frame)|constructor].
    + split.
      * eapply (LinkedRows.enter_book _ _ [] (call_function c) (ys,xs) fr);
          [apply LinkedRows.begin_book; [exact Empty|intros b (? & [] & _)]|exact Frame].
      * split; [apply SelectRetained.same_rows|]. intros b r At K _. split; [|constructor].
        exact (packet_away _ _ _ (call_function c) _ _ _ At K Y Frame).
Qed.
End Image.

(** When control leaves a file, the caller saves the result it needs
    to continue. The callee may admit several explanations of the
    argument words. One of them must be the caller's own choice. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectImport
  SelectCrossEdge FunctionImage FileCuts ImagePolicy ImageHistory ImagePoint.
From Backend Require ImageRoutes UniqueCheck StructureCheck ImageAdmission LinkedIR ImageBinding.
Import ListNotations.
Local Open Scope string_scope.

Section Calls.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Variable scope : id -> bool.
Let holds := scoped_point files locate units relocate V L first scope.
Let all := covers files locate units V L start first holds.
Hypothesis Good : forall i, scope i = true -> built (files i).
Hypothesis Place : placed files locate units relocate.
Hypothesis Linked : image_linked files locate units relocate.
Hypothesis Links : image_links_on files locate units relocate V L scope.

Lemma indirect i u j q : foreign files locate relocate i fast_line u = Some (j,q) ->
  locate (word_at u (get_reg S64 RSI u)) = Some (j,q).
Proof.
  intro Away. destruct (UniqueCheck.named_or_indirect files locate relocate i _ _ _ _ Away)
    as [(a & Dec & Here)|(s & x & Call & _)]; [|discriminate].
  change (Some (Extra (Indirect (mkAddress RSI 0))) = Some (Extra (Indirect a))) in Dec.
  injection Dec as <-. unfold effective_address in Here. cbn [address_base address_displacement] in Here.
  now rewrite Z.add_0_r, wrap_small in Here by apply get_reg_range.
Qed.

Lemma chosen log i p u l h j q v : all log i p u -> nth_error (code (files i)) p = Some l ->
  step files locate relocate i p h l u = Some (next j q (Some (into i p u j q)),v) ->
  suspend files locate units relocate V L start first holds log i p u j q.
Proof.
  intros Cover At Step rest caller D c Parent.
  destruct (Cover _ _ _ _ Parent) as [InScope [(-> & Entry & End & inv & Cuts & Active)|[_ [state [Here All]]]]].
  2: { destruct (All _ _ Here) as (_ & _ & _ & Form & Run).
       destruct Form as [(op & suf & args & InsAt)|(name & LabelAt & _)].
       - rewrite At in InsAt. injection InsAt as ->.
         destruct (Run _ _ _ _ _ _ At Step) as [(k & Eq & _)|[(k & r & Eq & _)|(n & why & _ & Eq & _)]]; discriminate.
       - rewrite At in LabelAt. injection LabelAt as ->.
         pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)). discriminate. }
  split; [reflexivity|]. pose proof Cuts as (Direct & Thunk & Getter & Inside & Transfer).
  assert (Admit : admitted_here files locate units relocate V L i D c) by exact (conj Place (conj (Links i InScope) Entry)).
  pose proof (StructureCheck.unique files locate units relocate V L i D c (Good i InScope) Admit Linked inv Direct Getter Thunk
    p u l h j q v Active At Step) as Unique.
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
  destruct (Transfer _ _ _ _ _ Active At Away) as (_ & receive & Offer & Resume).
  assert (Continue : forall t, receive t -> replay files locate relocate i p u i (S p) t -> holds rest i i D c (S p) t).
  { intros t Result Replay. split; [exact InScope|]. left. split; [reflexivity|]. split; [exact Entry|]. split; [exact End|].
    exists inv. split; [exact Cuts|]. split; [now apply Resume|].
    destruct Active as [_ (history & Run & Depth)]. exact (Replay _ _ _ _ Run Depth). }
  clear Resume. destruct Offer as [name k r site b xs m F thread D' Over Ask|
    name x site b xs m F thread D' Bound Ask Key Answer|
    line n k r m receive Local Form Route Target Align Limit Low High Mem Request|
    site b xs m F thread D' sig Ask _ Sig Jump|site b xs m F thread D' j' q' r k Ask _ Route Def Hit].
  - pose proof (ImageRoutes.redirect files locate units relocate i Linked (ins0 "call" [sym name]) u name k r eq_refl Over) as Hit.
    rewrite Away in Hit. injection Hit as J Q. subst k r.
    specialize (Unique ltac:(discriminate)).
    destruct (ImageAdmission.direct files locate units relocate V L i D c Admit _ _ _ _ _ _ _ _ _ _ _ _ Unique Ask Over)
      as [Target _].
    eexists. exists j,D'. eexists. split; [eapply FunctionImage.direct; eassumption|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    destruct Target as [_ [Env _]]. unfold delivery in Continue. rewrite Env in Continue. exact Continue.
  - rewrite (ImageBinding.missed _ _ _ _ _ _ _ _ Bound) in Away. discriminate.
  - rewrite Away in Route. injection Route as J Q. subst k r.
    exists (Suspend i (S p) D c receive),i,D,c. split; [eapply FunctionImage.get; eassumption|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. now split.
  - specialize (Unique ltac:(discriminate)).
    destruct (ImageAdmission.thunk files locate units relocate V L i D c Admit _ _ _ _ _ _ _ _ _ _ _ Unique Ask
      (indirect _ _ _ _ Away)) as (Target & Label & _).
    eexists. exists j,D'. eexists. split; [eapply FunctionImage.push; eassumption|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    destruct Target as [_ [Env _]]. unfold delivery in Continue. rewrite Env in Continue. exact Continue.
  - rewrite Away in Hit. injection Hit as J Q. subst j' q'.
    destruct (Links i InScope D c Entry) as ((_ & Packets & _) & _).
    destruct (Packets _ _ _ _ _ _ _ _ _ _ _ Ask Route Def) as (t & Found & Target & _).
    pose proof Ask as (_ & _ & _ & Lower & Mem & _).
    pose proof (proj1 (proj2 (linked_functions _ _ (proj1 Entry) _ _ Lower) u m Mem)) as Range.
    destruct (UniqueCheck.named_or_indirect files locate relocate i _ _ _ _ Away)
      as [(a & Dec & Here)|(s & x & Call & _)]; [|discriminate].
    change (Some (Extra (Indirect (mkAddress RSI 8))) = Some (Extra (Indirect a))) in Dec.
    injection Dec as <-. unfold effective_address in Here. cbn [address_base address_displacement] in Here.
    rewrite wrap_small in Here by (cbn in Range |- *; lia).
    change (locate (SelectLibrary.target u) = Some (j,q)) in Here. rewrite Here in Found. injection Found as <-.
    eexists. exists j,D'. eexists. split; [eapply FunctionImage.generic_push; eassumption|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. now split.
Qed.
End Calls.

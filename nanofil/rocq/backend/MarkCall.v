(** The image checker sees allocated instructions, while a path to a
    local object follows calls in the source. We show that each such
    call reaches the checker even when a check fuses with a raw call
    or the ABI brackets a small copy with markers. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics.
From Backend Require Import Plan Fuse Abi Layout Regs LocatedBranch SelectLayout SelectDriver Amd64StaticUsesLines.
Import ListNotations.

(** A named call fixes its target. A call through a pointer can account
    for any name in the link table, so we must consider it for every name. *)
Inductive source_call (n:name) : inst -> Prop :=
| named d args : source_call n (Call d (Global n) args)
| temporary d x args : source_call n (Call d (Tmp x) args)
| raw d x args : source_call n (RawCall d x args).

(** Only a raw call can occupy the second slot of a fused pair. The
    function check supplies the pointer that the pair invokes. *)
Inductive fused_call (n:name) : inst -> finst -> Prop :=
| direct d args : fused_call n (Call d (Global n) args) (FPlain (Call d (Global n) args))
| pointer d x y args : fused_call n (RawCall d x args) (FCall d y args).

Lemma paired i op xs fi n : fused_inst i (op::xs) = Some (fi,true) -> source_call n op -> fused_call n op fi.
Proof.
  intros Hit C. destruct C; unfold fused_inst in Hit;
    repeat match type of Hit with
    | (match ?v with _ => _ end) = _ => first [discriminate Hit | destruct v]
    end; try discriminate; injection Hit as <-; constructor.
Qed.

Lemma fused_at xs fi op n : fusion xs fi -> In op xs -> source_call n op -> fused_call n op fi.
Proof.
  intros F I C. destruct F as [single pr i rest fi take H]. destruct I as [<-|I].
  - inversion C; subst; try discriminate. injection H as <-. constructor.
  - destruct take,rest; try contradiction. destruct I as [<-|[]].
    unfold fused_step in H. match type of H with (match ?v with _ => _ end) = _ => destruct v as [[[q off] p]|] end.
    + destruct (_ && _) in H; [|discriminate]. destruct (proven_access _ _ _ _) in H; discriminate.
    + eapply paired; eassumption.
Qed.

(** Lowering keeps the symbol on a direct call. A pointer call instead
    tests the signature at run time and dispatches through the pointer. *)
Definition invokes t r ws c := [AOrigin; AReserveResult r; AInvoke t r ws; AResult r c; AReleaseResult r].
Definition symbol t := match t with TEntry n _ | TImplementation n _ => n end.
Inductive actions (n:name) : inst -> list Plan.action -> Prop :=
| invoke d args t r ws c : symbol t = n -> actions n (Call d (Global n) args) (invokes t r ws c)
| copy d args t r ws c a b k res : symbol t = n -> actions n (Call d (Global n) args)
    (ACopyFilter a b k res :: invokes t r ws c ++ [ACopyJoin])
| indirect d x args p s r ws c z cells need results : actions n (RawCall d x args)
    [AOrigin; AReserveResult r; ADispatch p s r ws c z cells need results; AReleaseResult r].

Lemma lowered_at xs pi op n : planned xs pi -> In op xs -> source_call n op ->
  exists a, pi = PAbi a /\ actions n op a.
Proof.
  intros (fi & sy & payload & reads & F & L) I C. destruct (fused_at _ _ _ _ F I C); cbn [lower_inst] in L.
  - destruct (call_symbol_signature _ _) as [s|]; [|discriminate].
    destruct (direct_target _ _ _) as [t|] eqn:T; [|discriminate].
    assert (Name : symbol t = n).
    { unfold direct_target in T. destruct (nm_find _ _) as [fe|]; [destruct (_ && _); [destruct (fe_sig fe)|]|];
        try discriminate; injection T as <-; reflexivity. }
    destruct (fast_result _) as [[r c]|]; [|discriminate]. injection L as <-.
    destruct (small_copy _ _ _ _) as [filter|] eqn:Small; eexists; split; try reflexivity; [|now constructor].
    unfold small_copy in Small. repeat match type of Small with
    | (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
    injection Small as <-. now constructor.
  - destruct (call_signature _ _); [|discriminate]. destruct (fast_result _); [|discriminate].
    injection L as <-. eexists. split; [reflexivity|constructor].
Qed.

Lemma covered xs es op n : covers selected_chunk xs es -> In op xs -> source_call n op ->
  exists idx a, In (EPlain idx (PAbi a)) es /\ actions n op a.
Proof.
  intros H I C. induction H as [|front y rest ys Ch More IH]; [contradiction|].
  apply in_app_iff in I as [I|I].
  - destruct Ch as [xs i p P|xs zs reads i p q e P Q Flight].
    + destruct (lowered_at _ _ _ _ P I C) as (a & -> & A). exists i,a. split; [now left|exact A].
    + apply in_app_iff in I as [I|I].
      * destruct (lowered_at _ _ _ _ P I C) as (a & -> & _). discriminate.
      * destruct (lowered_at _ _ _ _ Q I C) as (a & -> & _). unfold try_fuse_flight in Flight.
        repeat match type of Flight with (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
  - destruct (IH I) as (idx & a & At & A). exists idx,a. split; [now right|exact A].
Qed.

(** Branch fusion can hide a comparison and its input, but neither
    instruction can carry a call. *)
Lemma no_hidden full j body ej : branch_form full j body ej -> forall prefix,
  full = prefix ++ body -> forall i a, ~In (EPlain i (PAbi a)) prefix.
Proof.
  intros B prefix E i a. destruct B.
  - apply (app_inv_tail es [] prefix) in E. subst. auto.
  - apply (app_inv_tail es [_] prefix) in E. subst. intros [Bad|[]]. discriminate.
  - apply (app_inv_tail es [_;_] prefix) in E. subst. intros [Bad|[Bad|[]]]; discriminate.
Qed.

Lemma prepared xs op n : source_call n op -> In op xs -> In op (prepared_insts xs).
Proof. intros C I. apply in_flat_map. exists op. split; [exact I|destruct C; now left]. Qed.

Lemma in_block pl b eb gs op n : aligned pl b eb gs -> In op (b_insts b) -> source_call n op ->
  exists idx a, In (EPlain idx (PAbi a)) (eb_insts eb) /\ actions n op a.
Proof.
  intros (_ & _ & Src & Dst & _ & End & Good) I C. rewrite Src in I. apply in_app_iff in I as [I|I].
  - apply in_flat_map in I as (g & G & I). apply Forall_forall with (x:=g) in Good; [|exact G].
    destruct (covered _ _ _ _ Good (prepared _ _ _ C I) C) as (idx & a & A & Act).
    exists idx,a. split; [rewrite Dst; apply in_flat_map; now exists g|exact Act].
  - pose proof (prepared _ _ _ C I) as P. unfold ending in End.
    destruct (eb_jump eb); [destruct End as [_ E]; rewrite E in P; contradiction| |];
      destruct End as (hidden & H & B); destruct (covered _ _ _ _ H P C) as (idx & a & A & Act);
      exfalso; exact (no_hidden _ _ _ _ B (rev hidden) (rev_app_distr _ _) idx a (proj1 (in_rev _ _) A)).
Qed.

(** A successful check rules out an omitted function. We recover the
    numbered item for the call even if execution never reaches its block. *)
Lemma checked_call family md f b op n : all_in_family family md = true -> In (IFunc f) md ->
  In b (fn_blocks f) -> In op (b_insts b) -> source_call n op ->
  exists i pl rc ord eb k idx a, actions n op a /\
    family md (Item i f pl rc (Instruction ord eb k (EPlain idx (PAbi a)))) = true.
Proof.
  intros All F B I C. apply In_nth_error in F as [i At]. apply In_nth_error in B as [ord Bl].
  pose proof (proj1 (forallb_forall _ _) All (items_of (module_symbols md) i (IFunc f))) as Test.
  assert (M : In (items_of (module_symbols md) i (IFunc f)) (pieces md)).
  { apply numbered_in. exists i,(IFunc f). split; [exact At|now left]. }
  specialize (Test M). unfold items_of in Test. destruct (setjmp_func f); [discriminate|].
  destruct (lower_function _ _) as [pl|] eqn:L; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|]; [|discriminate].
  destruct (block_groups _ _ _ _ (lower_aligned _ _ _ L) Bl) as (eb & gs & E & A).
  destruct (in_block _ _ _ _ _ _ A I C) as (idx & a & Here & Act). apply In_nth_error in Here as [k K].
  exists i,pl,rc,ord,eb,k,idx,a. split; [exact Act|]. apply (proj1 (forallb_forall _ _) Test).
  right. apply in_or_app. right. apply numbered_in. exists ord,eb. split; [exact E|].
  apply in_or_app. right. apply in_or_app. left. apply numbered_in. exists k,(EPlain idx (PAbi a)). split; [exact K|now left].
Qed.

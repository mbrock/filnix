(** Two calls can put the same words in the argument registers even
    when their pointers have different bounds. We check the callee's
    result for each call that could have put those words there. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectImport
  SelectCrossEdge FunctionImage FileCuts ImagePolicy ImageHistory ImagePoint.
From Backend Require ImagePush ImageGetter UniqueCheck StructureCheck ImageAdmission LinkedIR LinkedRows.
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
Hypothesis Envs : LinkedRows.environments L.
Hypothesis Services : direct_services_on files locate V scope.
Hypothesis Closed : closed_scope files locate units start scope.
Hypothesis Fixed : forall i, scope i = true -> fixed_file (files i).
(** A file may export functions that this program never calls. We
    ask for their instruction proofs only when the processor reaches
    their entry with a matching account of the arguments. *)
Definition called i D c := exists log rest p,
  reaches files locate relocate start first log i p (call_machine c) /\
  label_pc (code (files i)) (call_label c) = Some p /\
  explains files locate units V L start first log rest i i D c.

Hypothesis Select : forall i D c, scope i = true -> entry files locate relocate (ImageViews.active_world V i D) i c -> called i D c ->
  exists inv, cuts files locate units relocate V L i D c inv.

Lemma begin rest i D c p : scope i = true -> entry files locate relocate (ImageViews.active_world V i D) i c -> called i D c ->
  finish files locate V L first rest i D c -> label_pc (code (files i)) (call_label c) = Some p ->
  holds rest i i D c p (call_machine c).
Proof.
  intros InScope Entry Called End Label. split; [exact InScope|].
  left. split; [reflexivity|]. split; [exact Entry|]. split; [exact End|].
  destruct (Select _ _ _ InScope Entry Called) as [inv Cuts]. exists inv. split; [exact Cuts|].
  destruct Cuts as (_ & _ & _ & [Init _] & _). split; [now apply Init|].
  exists []. split; [now apply begin_at|constructor].
Qed.

Lemma visitor rest i D c p u l j q n receive inv : scope i = true ->
  entry files locate relocate (ImageViews.active_world V i D) i c -> cuts files locate units relocate V L i D c inv ->
  active files locate relocate i c inv p u -> nth_error (code (files i)) p = Some l ->
  foreign files locate relocate i l u = Some (j,q) -> unique_line files locate i (S p) ->
  getter_route files locate i j q n -> helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] ->
  getter_request files (ImageViews.active_world V i D) i j n u receive ->
  holds (Suspend i (S p) D c receive :: rest) j i D c q (push_address u (address_of (addr (files i)) (S p))).
Proof.
  intros InScope Entry (_ & _ & _ & [_ Inside] & Transfer) Active At Away Unique Route Form Request.
  pose proof (proj2 (proj2 Closed i InScope) _ _ _ Route) as ThereIn. split; [exact ThereIn|].
  destruct (Inside _ _ Active) as (_ & _ & (ir & Reach & _) & _).
  destruct (Transfer _ _ _ _ _ Active At Away) as (Room & accept & Offer & _).
  destruct Offer as [s k r site b xs m F thread D' Over Ask|
    line name k r b m answer Local Getter Actual Target Align Limit Low High Import Lower Mem Chosen|]; [| |discriminate].
  - destruct Ask as (_ & _ & _ & _ & _ & sig & _). destruct sig as [sig [_ [-> _]]]. discriminate.
  - rewrite Away in Actual. injection Actual as J Q. subst k r.
    destruct (Services i InScope _ _ (nth_error_In _ _ At) Local Getter) as [Outside|(k & r & z & Eq & R & Binding)].
    { destruct Target as (_ & _ & x & Symbol & Hit). rewrite (Outside x Symbol) in Hit. discriminate. }
    destruct (Links i InScope D c Entry) as (_ & _ & _ & _ & _ & Honest & _).
    pose proof (Honest _ _ _ R Binding) as Runtime.
    destruct R as (_ & _ & a & Sym & Hit). rewrite <- Eq in Sym.
    pose proof Target as (_ & _ & x & Symbol & There). rewrite Symbol in Sym. inversion Sym; subst a.
    rewrite There in Hit. injection Hit as J Q. subst k r.
    assert (Bind : getter_binding files (ImageViews.active_world V i D) i j name).
    { inversion Chosen; subst. split; [assumption|]. split; [assumption|]. split; [assumption|].
      exists b. split; [exact Lower|exact (proj1 (linked_functions _ _ Runtime _ _ Lower))]. }
    destruct (ImageGetter.getter files locate relocate V i D c j q name p u m answer (Good j ThereIn) Runtime
      (fixed_ready _ _ _ (Fixed i InScope) (proj1 (proj2 Entry))) Target Bind Mem Chosen Unique Room Align Limit Low High) as (state & Here & All).
    assert (Same : forall v, answer v -> receive v).
    { rewrite Getter in Form. injection Form as Text. destruct Chosen as [y _ _ Y]. destruct Request as [z' _ _ Z].
      pose proof (proj1 (linked_functions _ _ Runtime _ _ Y)) as Ysym.
      pose proof (proj1 (linked_functions _ _ Runtime _ _ Z)) as Zsym.
      rewrite Text,Zsym in Ysym. injection Ysym as Eq'. assert (y = z') by lia. now subst y. }
    right. split; [split; [exact (fixed_not_adapter _ _ _ (fixed_ready _ _ _ (Fixed i InScope) (proj1 (proj2 Entry))))|now exists ir]|]. exists state. split; [exact Here|]. intros pc t H.
    destruct (All _ _ H) as (Rec & Prog & Own & Line & Run).
    split; [exact Rec|]. split; [exact Prog|]. split; [exact Own|]. split; [exact Line|].
    intros l h action v Here' Step. destruct (Run _ _ _ _ Here' Step) as [Next|[Back Return]]; [now left|].
    right. exists i,(S p). split; [exact Back|]. exists (Suspend i (S p) D c receive),rest.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|now apply Same].
Qed.

(** Each account of a transfer must explain the very line that the
    processor executed. This identifies the dispatch word for a
    thunk even when its arguments have several IR representations. *)
Lemma every log i p u l h j q v : all log i p u -> nth_error (code (files i)) p = Some l ->
  step files locate relocate i p h l u = Some (next j q (Some (into i p u j q)),v) ->
  reaches files locate relocate start first (into i p u j q :: log) j q v ->
  all (into i p u j q :: log) j q v.
Proof.
  intros Cover At Step Reach rest caller D c Why.
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
  assert (Pushed : v = push_address u (address_of (addr (files i)) (S p))).
  { unfold step in Step. rewrite Away in Step. unfold enter_local in Step.
    destruct (_ && _)%bool; [now inversion Step|discriminate]. }
  unfold holds. inversion Why as [|log' tail src old origin pc t dst r site b xs m F thread D' name A B W K C Parent Over Ask Target|
    log' tail src old origin pc t dst r site b xs m F thread D' A B W K C R Parent Ask Target Label|
    log' tail src old origin pc t dst r site b xs m F thread D' rr A B W K C Parent Ask Route Packet Target|
    log' tail src old origin pc t dst r n receive line Parent Route Here Form Request|]; subst caller D c; subst.
  3: { pose proof (proj1 (Cover _ _ _ _ Parent)) as InScope.
       pose proof (proj2 (proj2 Closed i InScope) _ _ _ Route) as There.
       destruct Packet as (g & Member & _ & Var & _). rewrite (Fixed j There g Member) in Var. discriminate. }
  all: destruct (Cover _ _ _ _ Parent) as [InScope [(_ & Entry & End & inv & Cuts & Active)|[_ [state [Start All]]]]];
    [|destruct (All _ _ Start) as (_ & _ & _ & _ & Run);
      destruct (Run _ _ _ _ At Step) as [(k' & Eq & _)|(k' & r' & Eq & _)]; discriminate].
  all: pose proof Cuts as (Direct & Thunk & Getter & Inside & Transfer);
    pose proof (conj Place (conj (Links i InScope) Entry)) as Admit;
    pose proof (StructureCheck.unique files locate units relocate V L i old origin (Good i InScope) Admit Linked inv Direct Getter Thunk
      p u l h j q _ Active At Step) as Unique.
  - destruct (ImageAdmission.direct files locate units relocate V L i old origin Admit _ _ _ _ _ _ _ _ _ _ _ _ Unique Ask Over)
      as (_ & _ & Child).
    apply begin; [exact (proj1 (proj2 Closed i InScope) _ _ _ Over)|exact Child| | |exact (proj2 (proj2 Target))].
    { do 3 eexists. split; [exact Reach|]. split; [exact (proj2 (proj2 Target))|exact Why]. }
    intros x y o before Pc Result.
    destruct (ImageAdmission.direct_return files locate units relocate V L i old origin Envs Admit _ _ _ _ _ _ _ _ _ _ _ _
      Ask Over x y o before Result) as [-> Delivery]. rewrite (proj1 Unique).
    eexists. exists tail. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|now exists o].
  - pose proof Ask as [(_ & Line & _) _]. unfold A in Line. rewrite At in Line. injection Line as Eq. subst l.
    pose proof (ImagePush.indirect files locate relocate i u j q Away) as Hit.
    destruct (ImageAdmission.thunk files locate units relocate V L i old origin Admit _ _ _ _ _ _ _ _ _ _ _ Unique Ask Hit)
      as (_ & _ & Child).
    apply begin; [|exact Child| | |exact Label].
    { destruct (Links i InScope old origin Entry) as (_ & _ & _ & _ & _ & _ & Route).
      destruct (Route _ _ _ _ _ _ _ _ _ Ask) as [(k & r & _ & Found & _ & _ & _ & _ & _ & _ & _ & t & GetterAt)|(_ & Miss & _)];
        [|rewrite Hit in Miss; discriminate].
      rewrite Hit in Found. inversion Found; subst k r. exact (proj2 (proj2 Closed i InScope) _ _ _ GetterAt). }
    { do 3 eexists. split; [exact Reach|]. split; [exact Label|exact Why]. }
    intros x y o before Pc Result.
    destruct (ImageAdmission.thunk_return files locate units relocate V L i old origin Envs Admit _ _ _ _ _ _ _ _ _ _ _
      Ask Hit x y o before Result) as [-> Delivery]. rewrite (proj1 Unique).
    eexists. exists tail. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|now exists o].
  - rewrite At in Here. injection Here as <-. eapply visitor; eassumption.
Qed.
End Calls.

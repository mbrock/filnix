(** One call can have several explanations. The instruction that the
    caller reached tells us which explanations can apply. A relocated
    table adds a call through the linkage table, so it cannot imitate
    either of the two pointer instructions. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require ColdRequest ColdSafety ColdPolicy ColdLinked ColdOverlap ColdHistory ColdEntryHistory DirectManifest NextChoice
  DirectGrants LinkedStack NativeEntry BufferedOrigin SharedExit ColdActual ColdCursor SendCut PacketRoot
  JointInvariant JointPolicy PushPlan Push PointerBinding StackWindow SelectReturn
  SelectIndirectLink ImagePolicy UniqueCheck GetterCut DirectProvider BufferEntry Frozen ImageEnvironment.
Import ListNotations.
Local Open Scope string_scope.
Section Image.
Context {extra:list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let root := BufferedOrigin.lender first.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs s frames gs).
Variable ptr : JointInvariant.test count.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.

(** A child returns the history that preserves the loader's tables.
    The suspended caller can use that history after the call, even
    though the linker's receipt only records the ordinary IR steps. *)
Definition shared i D c := let E := ColdLinked.framed extra L in
  SharedExit.at_label_by (ir_runs E) E (active_world V i D) (env (files i)) c.
Definition actual := ColdActual.actual (extra:=extra) raw locate relocate V providers shared.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let why := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Let cross := Push.crossing files locate relocate start first root.
Let cut := ColdPolicy.cut (extra:=extra) raw locate relocate V providers T data hs s frames gs.
Definition inv := ColdSafety.inv (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs ptr actual shared Linked Services.
Definition guarded := ColdSafety.guarded (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs ptr actual shared Linked Services.
Definition ordinary := ColdSafety.ordinary (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs ptr actual shared Linked Services.

(** The instruction fixes the return address. The caller's cursor
    supplies its stack reservation and either the ordinary getter
    permissions or the exact request for a relocated table. *)
Theorem sent log rest i p u j q v D c how : cross log i p u j q v -> inv rest i i D c how p u ->
  entry i D c how /\ ImagePolicy.prefix files locate relocate i c p u /\ pushable files i p u /\
  v = push_address u (address_of (addr (files i)) (S p)) /\
  exists x, nth_error (code (files i)) p = Some x /\ foreign files locate relocate i x u = Some (j,q) /\
    (JointInvariant.form raw V providers i D j q x u \/ JointInvariant.window ptr raw locate V providers i j q p x u) /\
    (forall n, helper_form x = ins0 "call" [plt (getter_symbol (name_text n))] ->
      GetterCut.physical raw locate relocate V providers i D j q how c p x u \/ exists accept, cut i D j q how c p x u accept) /\
    (x = fast_line \/ x = SelectIndirectLink.generic_line -> unique_line files locate i (S p)).
Proof.
  intros (_ & _ & _ & op & suf & args & h & At & Step) [(_ & (_ & _ & Prefix) & Entry & exit & _ & _ & _ & Cur)|[Bad _]]; [|contradiction].
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
  destruct (JointPolicy.choose (private:=extra) raw locate units relocate V providers i D how _ Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => exit) (JointInvariant.initial raw V providers i c)
    p u op suf args h j q v Cur At Step) as (accept & [[Bad _]|Offer] & _); [contradiction|].
  split; [exact Entry|]. split; [exact Prefix|]. split.
  - assert (Out : ImagePolicy.leaves files locate relocate i (Ins op suf args) u <> false).
    { unfold ImagePolicy.leaves. rewrite Away. discriminate. }
    unfold files,owner in At. inversion Cur as [p0 u0 Run|p0 u0 op' suf' args' y Here Stay]; subst.
    2: { unfold y in *. rewrite At in Here. injection Here as <- <- <-. exact (False_rect _ (Out Stay)). }
    destruct Run as (_ & site & rep & l & _ & _ & Tree).
    unfold SelectRouting.run_by in Tree. cbn [JointPolicy.mode] in Tree.
    inversion Tree as [|l0 m0 p0 u0 name Here Move Tail|l0 p0 u0 op' suf' args' y Here Access Stay Next Halted Progress|
      l0 p0 u0 op' suf' args' accept' y Here Access Leave Ask Resume]; subst; [rewrite At in Here; discriminate| |].
    + unfold y in *. rewrite At in Here. injection Here as <- <- <-. exact (False_rect _ (Out Stay)).
    + unfold y in *. rewrite At in Here. injection Here as <- <- <-.
      destruct Ask as [[[Bad _]|(dst & pc & _ & Room & _)]|(service & No & _)];
        [contradiction|exact Room|discriminate (eq_trans (eq_sym Away) No)].
  - split.
    + unfold step in Step. rewrite Away in Step. unfold enter_local in Step. destruct (_ && _)%bool; [now inversion Step|discriminate].
    + exists (Ins op suf args). split; [exact At|]. split; [exact Away|].
      destruct Offer as [[(Kind & Get & Single) _]|Table].
      * split; [exact Kind|]. split; [intros; left; now apply Get with n|exact Single].
      * pose proof Table as (n & l & K & ro & arr & Eq & _). rewrite Eq in *.
        split; [left; right; left; now exists (DirectProvider.sym_of n)|].
        split; [intros; right; now exists accept|intros [Bad|Bad]; discriminate].
Qed.

(** The new child keeps the caller's log, including earlier completed
    visits. Its first instruction is the label reached by this step. *)
Lemma arrive log rest i p u j q v D c how receive d child bound :
  cross log i p u j q v -> v = call_machine child -> label_pc (code (files j)) (call_label child) = Some q ->
  why (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j j d child bound ->
  NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first j d child bound.
Proof.
  intros (Run & _ & _ & op & suf & args & h & At & Step) -> Label Why.
  exists (into i p u j q::log),((Suspend i (S p) D c receive,how)::rest),q.
  split; [exact (execute files locate relocate start first log i p u op suf args h j q (Some (into i p u j q)) _ Run At Step)|exact (conj Label Why)].
Qed.

(** A fixed child starts with its shared exit. Its receipt must cover
    the result of that exit at the address saved in this frame. *)
Definition select := forall i D c how p, PointerBinding.valid c how -> entry i D c how ->
  ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs s frames gs i how c ->
  label_pc (code (files i)) (call_label c) = Some p ->
  ColdSafety.cursor (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs ptr actual Linked Services
    (shared i D c) i D c how p (call_machine c).
Lemma begin rest i p j q D c how receive d child bound : let k := address_of (addr (files i)) (S p) in
  select -> PointerBinding.valid child bound -> tied child bound -> entry j d child bound ->
  label_pc (code (files j)) (call_label child) = Some q ->
  SelectReturn.caller_pc (call_machine child) = k -> locate k = Some (i,S p) ->
  (forall y, (exists o last, SharedExit.at_label (extra:=extra) raw V providers j d child child
    (Returned (SelectReturn.caller_pc (call_machine child))) y o last) ->
    StackWindow.full root y -> receive y) ->
  guarded ((Suspend i (S p) D c receive,how)::rest) j j d child bound q (call_machine child).
Proof.
  intros k Select Valid Tie Child Label Pc Here Receive Tables. left. split; [reflexivity|]. split.
  - split; [exact Tie|]. split; [exact Pc|]. exists []. split; [apply begin_at; exact Label|constructor].
  - split; [exact Child|]. exists (shared j d child). split; [reflexivity|].
    split; [exact (ColdCursor.returning (extra:=extra) raw V providers j d child)|].
    split; [|exact (Select _ _ _ _ _ Valid Child Tables Label)].
    intros y Report. rewrite Pc,Here. intro Full.
    exists (Suspend i (S p) D c receive),how,rest. do 3 (split; [reflexivity|]). split.
    + apply Receive; [|exact Full].
      exact (SendCut.erase_actual (extra:=extra) raw V providers (ColdLinked.framed extra L)
        (ColdLinked.linked extra L) (Suspend i (S p) D c receive) how j j d child bound y (fun _ => Report) eq_refl).
    + intro. destruct bound; [exact Report|]. destruct (PacketRoot.adapter child) eqn:Adapter.
      * specialize (Valid ltac:(unfold BufferedOrigin.fixed_buffer; now rewrite Adapter,andb_false_r)). discriminate.
      * exact Report.
Qed.

(** The root has no suspended caller. A getter has no independent
    body return, so only the matching receipt matters on its way back. *)
Theorem safe : (forall i, built (files i)) -> LinkedStack.on_stack raw V providers start first ->
  DirectGrants.guarded_grants files V first locate relocate ->
  ColdPolicy.loans_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first T data hs s frames gs ->
  (forall i, ge_free (env (files i)) = free_res) -> ColdLinked.targets L ->
  (forall i, StackWindow.keeps root (rt (files i))) -> StackWindow.full root (call_machine first) ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  (forall p, label_pc (code (files start)) (call_label first) = Some p ->
    entry start (registered_frame (at_file V start)) first BufferedOrigin.ordinary) ->
  ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs s frames gs start BufferedOrigin.ordinary first ->
  select -> ordinary -> ColdHistory.safety (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Proof.
  intros Good Runtime Grants Loans Free Targets Keeps Full Outside Root Tables Select Other.
  refine (ColdSafety.safe (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs ptr actual shared
    Linked Services Good Runtime Grants Loans Free Targets _ Keeps Full _ Tables Other).
  - intros frame prev j i D c how t Ne Same. contradiction.
  - intros p Label. pose proof (Root p Label) as Entry. split; [exact Entry|].
    exists (shared start (registered_frame (at_file V start)) first). split; [reflexivity|].
    split; [exact (ColdCursor.returning (extra:=extra) raw V providers _ _ first)|].
    split; [intros y Report; rewrite Outside; now split|exact (Select _ _ _ _ _ (fun _ => eq_refl) Entry Tables Label)].
Qed.
End Image.

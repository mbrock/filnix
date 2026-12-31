(** A function may run forever. The caller checks how it will use
    each possible result, but it need not show that any result will
    arrive. When the processor returns, we use the steps it actually
    took to justify the caller's next instruction. *)
From Stdlib Require Import List String ZArith Relations.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Values Memory Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Located LocatedAllocation Gimso OpenLocated SelectFile
  SelectRep SelectRuntime SelectDriver SelectTrack SelectContext SelectFramedSafety SelectImport
  SelectCrossEntry SelectCrossEdge FunctionImage FileCuts ImageDriver ImagePolicy.
From Backend Require SelectRun SelectFileExit SelectReturn LinkedIR ImageAccess UniqueCheck ImagePoint ImageBinding ImageRoutes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Arms.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable unit_of : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let E := LinkedIR.E_link L.
Let r := policy files locate unit_of relocate w L i.
Let path := open_reached E (program A) (env A) c.
Let branch := SelectRun.tree (addr A) E r FileCall.owned (SelectFileExit.file_result E w (env A))
  (env A) (layout_of (program A)) c.
Variable cut : nat -> bool.
Variable state : function_call -> lconfig -> nat -> machine -> Prop.
Hypothesis Restart : forall l p u, SelectRun.prefix r c p u -> branch cut state (cut p) l p u ->
  branch cut state false l p u.

Definition inv := SelectRun.pending r c (fun p u => exists l, path l /\ branch cut state false l p u).

Lemma resume l p u : path l -> branch cut state (cut p) l p u -> inv p u.
Proof. intros Path Tree Reach. exists l. split; [exact Path|now apply Restart]. Qed.

(** An instruction that transfers control has already chosen a
    contract. The caller must resume for every answer it accepts.
    We do not need a proof that any particular answer will arrive. *)
Lemma transfer p u line j q : active files locate relocate i c inv p u ->
  nth_error (code A) p = Some line -> foreign files locate relocate i line u = Some (j,q) ->
  pushable files i p u /\ exists accept, offer files locate unit_of relocate w L i c p u line accept /\
    forall v, accept v -> inv (S p) v.
Proof.
  intros [Pending Reach] At Away. destruct (Pending Reach) as (l & Path & Tree).
  inversion Tree as [|l0 m p0 u0 n Label Run Tail|l0 p0 u0 op suf args x Here Access Local Next Halt Progress|
    l0 p0 u0 op suf args accept x Here Access Leave Ask Resume]; subst.
  - rewrite Label in At. injection At as <-. discriminate Away.
  - rewrite Here in At. injection At as <-. change (leaves files locate relocate i x u = false) in Local.
    unfold leaves in Local. rewrite Away in Local. discriminate.
  - rewrite Here in At. injection At as <-. destruct Ask as [Room Ask]. split; [exact Room|].
    exists accept. split; [exact Ask|]. intros v Accept Prefix.
    destruct (Resume v Accept Prefix) as (m & Run & Tail). exists m. split.
    + eapply extend_run; eassumption.
    + now apply Restart.
Qed.

Lemma direct : (forall l u name j q, helper_form l = ins0 "call" [plt name] ->
    overrides files unit_of i name j q -> foreign files locate relocate i l u = Some (j,q)) ->
  direct_cut files locate unit_of relocate V L i D c inv.
Proof.
  intros Route p u l name j q Active At Form Override.
  destruct (transfer _ _ _ _ _ Active At (Route _ u _ _ _ Form Override)) as [Room [accept [Ask Resume]]].
  split; [exact Room|]. destruct Ask as [s j' q' site b xs m F thread D' Over Args|
    s x site b xs m F thread D' Bound Args Key Answer|
    l n j' q' m receive Local Getter Rest| |]; [| | |discriminate Form|discriminate Form].
  - injection Form as Eq. subst s. exists site,b,xs,m,F,thread,D'. now split.
  - injection Form as Eq. subst s. destruct Bound as (a & key & _ & No & _). contradiction (No j q Override).
  - destruct Override as (_ & _ & [a [_ [_ Label]]] & _). unfold local_call in Local.
    rewrite Form in Local. change (label_pc (code (files i)) name = None) in Local. congruence.
Qed.

Lemma getter : getter_cut files locate relocate V i D c inv.
Proof.
  intros p u l name j q Active At Local Form Away.
  destruct (transfer _ _ _ _ _ Active At Away) as [Room [accept [Ask Resume]]].
  split; [exact Room|]. destruct Ask as [s j' q' site b xs m F thread D' Over Args|
    s x site b xs m F thread D' Bound Args Key Answer|
    l n j' q' m receive NoLabel Getter Route Target Align Limit Low High Mem Request| |].
  - destruct Over as (_ & _ & [a [_ [_ Label]]] & _).
    change (label_pc (code (files i)) s = None) in Local. congruence.
  - rewrite (ImageBinding.missed _ _ _ _ _ _ _ _ Bound) in Away. discriminate.
  - rewrite Away in Route. injection Route as J Q. subst j' q'.
    rewrite Getter in Form. injection Form as Name. subst name.
    split; [exact Align|]. split; [exact Limit|]. split; [exact Low|]. split; [exact High|].
    exists n,m,receive. split; [reflexivity|]. split; [exact Target|]. split; [exact Mem|]. now split.
  - discriminate Form.
  - discriminate Form.
Qed.

(** A call through an object uses an address in memory. A direct
    call or a call to a getter names a symbol instead. The saved
    offer therefore supplies the jump back to this thunk's exit. *)
Lemma thunk : thunk_cut files locate relocate V L i D c inv.
Proof.
  intros p u l a j q Active At Decode Away.
  destruct (transfer _ _ _ _ _ Active At Away) as [Room [accept [Ask Resume]]].
  unfold file_decode in Decode. destruct (local_call _ _) eqn:Here; [discriminate|].
  destruct (extra_decode l) eqn:Extra; [|destruct (Amd64AuditDecode.audit_decode _); discriminate].
  injection Decode as Eq. subst.
  destruct Ask as [s j' q' site b xs m F thread D' Over Args|
    s x site b xs m F thread D' Bound Args Key Answer|
    l n j' q' m receive NoLabel Getter Rest|site b xs m F thread D' sig Request _ Sig Jump|site b xs m F thread D' j' q' rr kk Ask _ Route Def Hit].
  - change ((match reporter_reason s with
      | Some why => Some (Report why) | None => if String.eqb s "_setjmp" then Some Capture else None end) = Some (Indirect a)) in Extra.
    destruct (reporter_reason s); [|destruct (String.eqb s "_setjmp")]; discriminate.
  - rewrite (ImageBinding.missed _ _ _ _ _ _ _ _ Bound) in Away. discriminate.
  - destruct (FileCuts.direct_shape _ _ Getter) as [args ->].
    cbn [extra_decode] in Extra.
    repeat match type of Extra with
    | (match ?x with _ => _ end) = _ => destruct x
    end; try discriminate.
    all: match type of Extra with option_map _ ?x = _ => destruct x; discriminate end.
  - split; [exact Room|]. left. split; [reflexivity|]. exists site,b,xs,m,F,thread,D',sig.
    split; [exact Request|]. split; [exact Sig|]. now split.
  - rewrite Away in Hit. injection Hit as J Q. subst j' q'. split; [exact Room|]. right. split; [reflexivity|].
    exists site,b,xs,m,F,thread,D',rr. split; [exact Ask|]. split; [exact Route|]. now split.
Qed.

(** A support routine returns directly to the next instruction or
    stops in the runtime. In either case it cannot return from the
    enclosing function. *)
Lemma outside_step p u l accept key : image_linked files locate unit_of relocate ->
  offer files locate unit_of relocate w L i c p u l accept ->
  outside_call files locate relocate i l = Some key ->
  forall h, let run := file_step (addr A) h p (routed_line files locate relocate i l) u in
    (exists v, run = Some (Go (S p),v) /\ accept v) \/
    exists why, run = Some (Halt (RuntimeStop key why),u).
Proof.
  intros Linked Offer. destruct Offer as [s j q site b xs m F thread D' Over Args|
    s x site b xs m F thread D' Bound Args Key Answer|l n j q m receive Local Getter Rest| |];
    intros Call h; try discriminate Call.
  - destruct (ImageBinding.agree _ _ _ _ _ _ _ Linked Call) as (x & a & k & _ & No & _).
    contradiction (No j q Over).
  - destruct Key as [_ (k & Ext & Plain & Other & Same)].
    destruct (ImageBinding.reroutes _ _ _ _ _ _ _ Bound) as (y & Seen & At & Native).
    rewrite Seen in Call. injection Call as <-. rewrite Ext in At. injection At as <-.
    unfold routed_line. rewrite Seen, external_plt,Plain by (try exact Other; try exact Native; exact (proj2 (@external_linked _ _ (addr A) x k Ext))).
    unfold helper_result,without_return,runtime_stop, A. destruct (Same u) as [Return Stop]. rewrite Return,Stop.
    unfold answer in Answer. cbn zeta in Answer. destruct (call_helper _ _ _) as [v|].
    + left. exists v. now split.
    + destruct Answer as (why & Halted & _). right. exists why. now rewrite Halted.
  - unfold local_call in Local. unfold outside_call in Call. rewrite Getter in Local,Call.
    cbn [ins0 plt] in Local,Call. unfold A in Local. rewrite Local in Call. discriminate.
Qed.

(** For an ordinary step the processor stays in this file. A call
    that leaves needs room for its return address. In both cases
    we check all the memory operands before taking the step. *)
Lemma inside : image_linked files locate unit_of relocate -> built A -> ready w (program A) c ->
  (forall p, label_pc (code A) (call_label c) = Some p -> exists l,
    path l /\ branch cut state (cut p) l p (call_machine c)) ->
  inside_cut files locate relocate V L i D c inv.
Proof.
  intros Linked [Valid [Covered [_ Env]]] Ready Start. split.
  - intros p At. destruct (Start p At) as (l & Path & Tree). eapply resume; eassumption.
  - intros p u [Pending Reach]. destruct (Pending Reach) as (l & Path & Tree).
    assert (Check : forall last, path last ->
      (forall op suf args, nth_error (code A) p = Some (Ins op suf args) ->
       permitted FileCall.owned (addr A) (layout_of (program A)) c last u (Ins op suf args)) ->
      recognised (code A) p /\ exists ir, ir_reaches E (env A) c ir /\ forall access,
        amd64_attempts (addr A) p u access -> owns PacketRoot.image_owned (rt A) (code A) c ir u access \/ capability_permits ir access).
    { intros last Path0 Perm. destruct (ImageAccess.audit E w _ _ (addr A) c p u last Valid Covered Env Ready Path0 Perm) as (Rec & ir & Reach0 & Safe).
      split; [exact Rec|]. exists ir. split; [exact Reach0|]. intros a Hit. destruct (Safe _ Hit) as [[Own|Other]|Cap]; [left; left|left; now right|now right].
      exact (proj2 (ImagePoint.fixed_owned _ _ _ _ _ _ (ImagePoint.fixed_not_adapter _ _ _ Ready)) Own). }
    inversion Tree as [|l0 m p0 u0 n Label Run Tail|l0 p0 u0 op suf args x Here Access Local Next Halt Progress|
      l0 p0 u0 op suf args accept x Here Access Leave Ask Resume]; subst.
    + destruct (Check l Path) as [Recognised Safe]; [intros op suf args At; congruence|].
      split; [exact Recognised|]. split; [intros op suf args At; fold A in At; congruence|]. split; [exact Safe|]. split.
      * intros name At. apply (resume m); [|exact Tail]. eapply extend_run; [exact Path|now apply lift_run].
      * intros op suf args h y At. fold A in At. unfold y in At. congruence.
    + unfold x in *. destruct (permission_at _ _ _ _ _ _ _ _ Access) as (last & Run & Permit).
      destruct (Check last) as [Recognised Safe].
      { eapply extend_run; [exact Path|now apply lift_run]. }
      { intros op' suf' args' At. rewrite Here in At. injection At as O Suf Args. now subst. }
      change (leaves files locate relocate i (Ins op suf args) u = false) in Local.
      unfold leaves in Local. destruct (foreign files locate relocate i (Ins op suf args) u) eqn:Stay; [discriminate|].
      destruct (outside_call files locate relocate i (Ins op suf args)) eqn:Silent; [discriminate|].
      split; [exact Recognised|]. split.
      { intros op' suf' args' At h. fold A in At. rewrite Here in At. injection At as O Suf Args. subst.
        unfold step,routed_line. rewrite Stay,Silent. fold A. destruct (Progress h I) as ([j|why] & v & Step); rewrite Step.
        - eexists. eexists. reflexivity.
        - pose proof (Halt h why v I Step) as Ended.
          destruct why as [[k| |]| | | | |]; try (eexists; eexists; reflexivity); [|contradiction Ended].
          destruct (locate k) as [[j q]|]; eexists; eexists; reflexivity. }
      split; [exact Safe|]. split; [intros name At; fold A in At; congruence|].
      intros op' suf' args' h. cbn zeta. intros At _. fold A in At. rewrite Here in At. injection At as O Suf Args. subst. split.
      * unfold routed_line. rewrite Silent. intros j v Step. destruct (Next h j v I Step) as (m & Move & Tail).
        apply (resume m); [|exact Tail]. eapply extend_run; eassumption.
      * unfold routed_line. rewrite Silent. intros k v Step. destruct (Halt h _ v I Step) as (last' & o & _ & _ & _ & Result).
        split; [exact (proj1 (proj2 (proj1 Result)))|]. exists o,(lc_mem last'). unfold PacketRoot.result. now rewrite (ImagePoint.fixed_not_adapter _ _ _ Ready).
    + unfold x in *. destruct (Check l Path) as [Recognised Safe].
      { intros op' suf' args' At. rewrite Here in At. injection At as O Suf Args. now subst. }
      change (leaves files locate relocate i (Ins op suf args) u = true) in Leave.
      unfold leaves in Leave. destruct (foreign files locate relocate i (Ins op suf args) u) as [[j q]|] eqn:Away.
      2: { destruct (outside_call files locate relocate i (Ins op suf args)) as [key|] eqn:Call; [|discriminate].
           pose proof (outside_step _ _ _ _ _ Linked (proj2 Ask) Call) as Run.
           split; [exact Recognised|]. split.
           { intros op' suf' args' At h. fold A in At. rewrite Here in At. injection At as O Suf Args. subst.
             unfold step. rewrite Away. fold A. destruct (Run h) as [(v & Step & _)|(why & Step)]; rewrite Step; eexists; eexists; reflexivity. }
           split; [exact Safe|]. split; [intros name At; fold A in At; congruence|].
           intros op' suf' args' h. cbn zeta. intros At _. fold A in At. rewrite Here in At. injection At as O Suf Args. subst.
           fold A. destruct (Run h) as [(v & Step & Accept)|(why & Step)]; rewrite Step; split; try discriminate.
           intros k t Eq. injection Eq as <- <-. intro Prefix. destruct (Resume v Accept Prefix) as (m & Move & Tail).
           exists m. split; [eapply extend_run; eassumption|now apply Restart]. }
      split; [exact Recognised|]. split.
      { intros op' suf' args' At. fold A in At. rewrite Here in At. injection At as O Suf Args. subst.
        exact (ImagePolicy.push files locate relocate i p u j q _ Away (proj1 Ask)). }
      split; [exact Safe|]. split; [intros name At; fold A in At; congruence|].
      intros op' suf' args' h. cbn zeta. intros At Local. fold A in At. rewrite Here in At. injection At as O Suf Args. subst. congruence.
Qed.
End Arms.

(** The processor can stop at any instruction, including one between
    two IR steps. We keep the corresponding IR state and the proof for
    the remaining instructions together. At a block boundary we restart
    that proof from the state that the previous instructions reached. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectImport SelectCrossEdge FunctionImage FileCuts ImageViews SelectFile Located OpenLocated SelectTrack SelectDriver.
From Backend Require DirectProvider LinkedIR ImagePolicy SelectRun SelectReturn ImageHistory ImageRoutes.
From Backend Require ReturnCut DirectPolicy DirectHistory ImagePoint ImageAccess UniqueCheck PacketRoot.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A transfer carries the caller's continuation. A policy can add a
    new instruction if it proves that the instruction reaches another
    file and that the processor can push the return address. *)
Module ByRequest.
Definition requests (count : nat) := Fin.t count -> footprint -> function_call -> nat ->
  line -> machine -> (machine -> Prop) -> Prop.
Section Machine.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Let away := foreign files locate relocate.
Variable request : requests count.
Variable other : id -> nat -> line -> Prop.
Definition cases := forall i D c p l u accept, request i D c p l u accept ->
  DirectPolicy.request files locate units relocate V L i D c p l u accept \/
  (other i p l /\ exists j q, foreign files locate relocate i l u = Some (j,q) /\ pushable files i p u).
Hypothesis Cases : cases.
Let pol i D := SelectRun.Policy (ImagePolicy.prefix files locate relocate i)
 (ImagePolicy.leaves files locate relocate i) (request i D) (fun _ _ => True).
Let result i D := ReturnCut.result (extra:=nil) L (active_world V i D) (env (files i)).
Let branch i D c := SelectRun.tree (addr (files i)) (LinkedIR.E_link L) (pol i D) FileCall.owned (result i D)
  (env (files i)) (layout_of (program (files i))) c.
Let pre := ImagePolicy.prefix files locate relocate.
Definition cursor i D c p u := pre i c p u /\ exists cut rep l,
  (forall l p u, pre i c p u -> branch i D c cut rep (cut p) l p u -> branch i D c cut rep false l p u) /\
  open_reached (LinkedIR.E_link L) (program (files i)) (env (files i)) c l /\ branch i D c cut rep false l p u.
Definition verdict i D c why v := match why with
  | Procedure (Returned k) => exists o last, result i D c (Returned k) v o last
  | _ => True end.
Lemma label i D c p u n : cursor i D c p u -> nth_error (code (files i)) p = Some (Label (LSym n)) -> cursor i D c (S p) u.
Proof.
  intros (Prefix & cut & rep & l & Restart & Path & Tree) At.
  inversion Tree as [|l0 m p0 u0 name Here Move Tail| |]; subst; [|rewrite At in *; discriminate|rewrite At in *; discriminate].
  assert (Next:pre i c (S p) u) by (exact (proj1 (proj2 (DirectPolicy.extends files locate units relocate V L i D)) _ _ _ _ Prefix At)).
  split; [exact Next|]. exists cut,rep,m. split; [exact Restart|]. split; [|now apply Restart].
  eapply extend_run; [exact Path|now apply lift_run].
Qed.
Hypothesis Linked : image_linked files locate units relocate.
Lemma inside i D c p u op suf args h act v : let x := Ins op suf args in
  cursor i D c p u -> nth_error (code (files i)) p = Some x -> away i x u = None ->
  file_step (addr (files i)) h p (routed_line files locate relocate i x) u = Some (act,v) ->
  match act with Go q => cursor i D c q v | Halt why => verdict i D c why v end.
Proof.
  intros x (Prefix & cut & rep & l & Restart & Path & Tree) At Away Step.
  inversion Tree as [| |l0 p0 u0 op' suf' args' y Here Access Local Next Halted Progress|
    l0 p0 u0 op' suf' args' accept y Here Access Leave Ask Resume]; subst; [rewrite At in *; discriminate| |].
  - unfold x,y in *. rewrite At in Here. injection Here as <- <- <-.
    change (ImagePolicy.leaves files locate relocate i (Ins op suf args) u = false) in Local.
    pose proof Local as Stay. unfold ImagePolicy.leaves in Stay. unfold away in Away. rewrite Away in Stay.
    unfold routed_line in Step. destruct (outside_call files locate relocate i (Ins op suf args)); [discriminate|].
    destruct act as [q|why].
    + pose proof (proj2 (proj2 (DirectPolicy.extends files locate units relocate V L i D)) c p u op suf args h q v Prefix At Local Step) as P.
      destruct (Next h q v I Step) as (m & Move & Tail). split; [exact P|]. exists cut,rep,m. split; [exact Restart|].
      split; [eapply extend_run; eassumption|now apply Restart].
    + specialize (Halted h why v I Step). destruct why as [[k| |]| | | | |]; try exact I.
      destruct Halted as (last & o & _ & _ & _ & Done). now exists o,(lc_mem last).
  - unfold x,y in *. rewrite At in Here. injection Here as <- <- <-.
    apply Cases in Ask as [Ask|(_ & j & q & F & _)];[|discriminate (eq_trans (eq_sym F) Away)].
    inversion Ask as [name j q site b xs m F thread D' t Over Push Direct Offer|n j q t receive Visit]; subst.
    2: { destruct Visit as (_ & _ & Hit & _). discriminate (eq_trans (eq_sym Hit) Away). }
    pose proof (ImageRoutes.redirect files locate units relocate i Linked (ins0 "call" [sym name]) u name j q eq_refl Over) as Hit.
    discriminate (eq_trans (eq_sym Hit) Away).
Qed.
End Machine.

(** A machine step tells us whether control stays in this file, enters
    another file or returns. We recover the corresponding case of the
    instruction proof before advancing the execution history. *)
Section Direct.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Variable request : requests count.
Variable other : id -> nat -> line -> Prop.
Hypothesis Cases : cases files locate units relocate V L request other.
Let cur := cursor files locate relocate V L request i D c.
Let actual := DirectHistory.actual files V L i D c.
Hypothesis Linked : image_linked files locate units relocate.
Hypothesis Good : built A.
Hypothesis Ready : ready w (program A) c.
Lemma audit p u : cur p u -> recognised (code A) p /\ progress files locate relocate i p u /\
  exists ir, ir_reaches (LinkedIR.E_link L) (env A) c ir /\ forall access, amd64_attempts (addr A) p u access ->
    owns PacketRoot.image_owned (rt A) (code A) c ir u access \/ capability_permits ir access.
Proof.
  intros (Prefix & cut & rep & l & Restart & Path & Tree).
  destruct Good as (Valid & Covered & _ & Env).
  assert (Check : forall last, open_reached (LinkedIR.E_link L) (program A) (env A) c last ->
      (forall op suf args, nth_error (code A) p = Some (Ins op suf args) ->
       permitted FileCall.owned (addr A) (layout_of (program A)) c last u (Ins op suf args)) ->
      recognised (code A) p /\ exists ir, ir_reaches (LinkedIR.E_link L) (env A) c ir /\ forall access,
        amd64_attempts (addr A) p u access -> owns PacketRoot.image_owned (rt A) (code A) c ir u access \/ capability_permits ir access).
  { intros last Path0 Perm. destruct (ImageAccess.audit _ w _ _ (addr A) c p u last Valid Covered Env Ready Path0 Perm) as (Rec & ir & Reach & Safe).
    split; [exact Rec|]. exists ir. split; [exact Reach|]. intros a Hit. destruct (Safe _ Hit) as [[Own|Other]|Cap]; [left; left|left; now right|now right].
    exact (proj2 (ImagePoint.fixed_owned _ _ _ _ _ _ (ImagePoint.fixed_not_adapter _ _ _ Ready)) Own). }
  inversion Tree as [|l0 m p0 u0 name Here Move Tail|l0 p0 u0 op suf args x Here Access Local Next Halted Progress|
    l0 p0 u0 op suf args accept x Here Access Leave Ask Resume]; subst; fold A in Here.
  - destruct (Check l Path) as [Rec Safe]; [intros; congruence|]. split; [exact Rec|]. split; [|exact Safe].
    intros op suf args At. fold A in At. congruence.
  - unfold x in *. destruct (permission_at _ _ _ _ _ _ _ _ Access) as (last & Move & Permit).
    destruct (Check last) as [Rec Safe]; [eapply extend_run; [exact Path|now apply lift_run]|intros op' suf' args' At; rewrite Here in At; injection At as <- <- <-; exact Permit|].
    split; [exact Rec|]. split; [|exact Safe]. intros op' suf' args' At h. fold A in At. rewrite Here in At. injection At as <- <- <-.
    change (ImagePolicy.leaves files locate relocate i (Ins op suf args) u = false) in Local.
    unfold ImagePolicy.leaves in Local. destruct (foreign files locate relocate i (Ins op suf args) u) eqn:F; [discriminate|].
    destruct (outside_call files locate relocate i (Ins op suf args)) eqn:O; [discriminate|].
    unfold step,routed_line. rewrite F,O. destruct (Progress h I) as ([j|why] & v & Step); rewrite Step.
    + eexists. eexists. reflexivity.
    + pose proof (Halted h why v I Step) as Ended.
      destruct why as [[k| |]| | | | |]; try (eexists; eexists; reflexivity); [|contradiction Ended].
      destruct (locate k) as [[j q]|]; eexists; eexists; reflexivity.
  - unfold x in *. destruct (Check l Path) as [Rec Safe]; [intros op' suf' args' At; rewrite Here in At; injection At as <- <- <-; exact Access|].
    split; [exact Rec|]. split; [|exact Safe]. intros op' suf' args' At h. fold A in At. rewrite Here in At. injection At as <- <- <-.
    apply Cases in Ask as [Ask|(_ & j & q & F & Room)].
    2: { exact (ImagePolicy.push files locate relocate i p u j q _ F Room h). }
    inversion Ask as [name j q site b xs m F thread B t Over Push Direct|n j q t receive Visit]; subst.
    2: { destruct Visit as (_ & _ & Hit & _ & Room & _). exact (ImagePolicy.push files locate relocate i p u j q _ Hit Room h). }
    exact (ImagePolicy.push files locate relocate i p u j q _
      (ImageRoutes.redirect files locate units relocate i Linked (ins0 "call" [sym name]) u name j q eq_refl Over) Push h).
Qed.
Lemma choose p u op suf args h j q v : cur p u -> nth_error (code A) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  other i p (Ins op suf args) \/
  (
  (exists name site b xs m F thread B, Ins op suf args = ins0 "call" [sym name] /\ overrides files units i name j q /\
    direct_ask w A c site b xs m p u F thread B name /\ pushable files i p u /\
    DirectPolicy.picked w L A c site xs m /\
    forall t, DirectPolicy.answer files V L i c j B b xs m u p t -> ImageHistory.replay files locate relocate i p u i (S p) t -> cur (S p) t) \/
  exists n receive, Ins op suf args = ins0 "call" [plt (DirectProvider.sym_of n)] /\
    DirectPolicy.visiting files locate relocate V i D c p n j q u receive /\
    forall t, receive t -> ImageHistory.replay files locate relocate i p u i (S p) t -> cur (S p) t).
Proof.
  intros (Prefix & cut & rep & l & Restart & Path & Tree) At Push.
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Push)) as Away.
  inversion Tree as [|l0 m0 p0 u0 name Here Move Tail|l0 p0 u0 op' suf' args' y Here Access Local Next Halted Progress|
    l0 p0 u0 op' suf' args' accept y Here Access Leave Ask Resume]; subst; fold A in Here; [congruence| |].
  - unfold y in *. rewrite At in Here. injection Here as <- <- <-.
    change (ImagePolicy.leaves files locate relocate i (Ins op suf args) u = false) in Local.
    unfold ImagePolicy.leaves in Local. rewrite Away in Local. discriminate.
  - unfold y in *. rewrite At in Here. injection Here as <- <- <-.
    apply Cases in Ask as [Ask|[Other _]]; [right|now left].
    assert (Continue : forall t, accept t -> ImageHistory.replay files locate relocate i p u i (S p) t -> cur (S p) t).
    { intros t Answer Replay. destruct Prefix as (log & Past & Depth).
      pose proof (Replay _ _ _ _ Past Depth) as P. destruct (Resume t Answer P) as (m' & Move & Tail).
      split; [exact P|]. exists cut,rep,m'. split; [exact Restart|]. split; [eapply extend_run; eassumption|now apply Restart]. }
    inversion Ask as [name dst pc site b xs m F thread B t Over Room Direct Offer|n dst pc t receive Visit]; subst.
    2: { pose proof (proj1 (proj2 (proj2 Visit))) as Hit. injection (eq_trans (eq_sym Hit) Away) as -> ->.
         right. exists n,accept. auto. }
    left.
    pose proof (ImageRoutes.redirect files locate units relocate i Linked (ins0 "call" [sym name]) u name dst pc eq_refl Over) as Route.
    injection (eq_trans (eq_sym Route) Away) as -> ->.
    exists name,site,b,xs,m,F,thread,B. split; [reflexivity|]. split; [exact Over|]. split; [exact Direct|]. split; [exact Room|].
    exact (conj Offer Continue).
Qed.
Lemma move p u op suf args h q v : cur p u -> nth_error (code A) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next i q None,v) -> cur q v.
Proof.
  intros Current At Step. unfold step in Step. destruct (foreign _ _ _ _ _ _) as [[j r]|] eqn:F.
  { destruct (enter_local _ _ _ _) as [[[|] t]|]; discriminate. }
  destruct (file_step _ _ _ _ _) as [[[r|why] t]|] eqn:X; try discriminate.
  - inversion Step; subst. exact (inside files locate units relocate V L request other Cases Linked i D c p u op suf args h (Go q) v Current At F X).
  - destruct why as [[x| |]| | | | |x]; try discriminate; destruct (locate x) as [[j r]|]; discriminate.
Qed.
Lemma exiting p u op suf args h action v : cur p u -> nth_error (code A) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (action,v) ->
  match action with
  | done (Procedure (Returned x)) => x = SelectReturn.caller_pc (call_machine c) /\ locate x = None /\ actual v
  | next j q (Some (back _ _ _ _)) => locate (SelectReturn.caller_pc (call_machine c)) = Some (j,q) /\ actual v
  | _ => True end.
Proof.
  intros Current At Step. unfold step in Step. destruct (foreign _ _ _ _ _ _) as [[j r]|] eqn:F.
  { destruct (enter_local _ _ _ _) as [[[|] t]|]; inversion Step; auto. }
  destruct (file_step _ _ _ _ _) as [[[r|[[x| |]| | | | |x]] t]|] eqn:X; try (inversion Step; exact I).
  2: { destruct (locate x); inversion Step; exact I. }
  pose proof (inside files locate units relocate V L request other Cases Linked i D c p u op suf args h (Halt (Procedure (Returned x))) t Current At F X) as Done.
  pose proof Done as (o & last & ls & [Base _] & _).
  assert (Pc:x = SelectReturn.caller_pc (call_machine c)) by exact (proj1 (proj2 Base)). subst x.
  destruct (locate _) as [[j q]|] eqn:Hit; inversion Step; subst; auto.
Qed.
End Direct.
End ByRequest.

Section Machine.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Let away := foreign files locate relocate.
Definition cursor := ByRequest.cursor files locate relocate V L (DirectPolicy.request files locate units relocate V L).
Definition verdict := ByRequest.verdict files V L.
Lemma label i D c p u n : cursor i D c p u -> nth_error (code (files i)) p = Some (Label (LSym n)) -> cursor i D c (S p) u.
Proof. exact (ByRequest.label files locate units relocate V L (DirectPolicy.request files locate units relocate V L) i D c p u n). Qed.
Hypothesis Linked : image_linked files locate units relocate.
Lemma inside i D c p u op suf args h act v : let x := Ins op suf args in
  cursor i D c p u -> nth_error (code (files i)) p = Some x -> away i x u = None ->
  file_step (addr (files i)) h p (routed_line files locate relocate i x) u = Some (act,v) ->
  match act with Go q => cursor i D c q v | Halt why => verdict i D c why v end.
Proof. exact (ByRequest.inside files locate units relocate V L (DirectPolicy.request files locate units relocate V L) (fun _ _ _ => False) (fun _ _ _ _ _ _ _ H => or_introl H) Linked i D c p u op suf args h act v). Qed.
End Machine.

(** A machine step tells us whether control stays in this file, enters
    another file or returns. We recover the corresponding case of the
    instruction proof before advancing the execution history. *)
Section Direct.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let cur := cursor files locate units relocate V L i D c.
Let actual := DirectHistory.actual files V L i D c.
Hypothesis Linked : image_linked files locate units relocate.
Hypothesis Good : built A.
Hypothesis Ready : ready w (program A) c.
Lemma audit p u : cur p u -> recognised (code A) p /\ progress files locate relocate i p u /\
  exists ir, ir_reaches (LinkedIR.E_link L) (env A) c ir /\ forall access, amd64_attempts (addr A) p u access ->
    owns PacketRoot.image_owned (rt A) (code A) c ir u access \/ capability_permits ir access.
Proof. exact (ByRequest.audit files locate units relocate V L i D c (DirectPolicy.request files locate units relocate V L) (fun _ _ _ => False) (fun _ _ _ _ _ _ _ H => or_introl H) Linked Good Ready p u). Qed.
Lemma choose p u op suf args h j q v : cur p u -> nth_error (code A) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  (exists name site b xs m F thread B, Ins op suf args = ins0 "call" [sym name] /\ overrides files units i name j q /\
    direct_ask w A c site b xs m p u F thread B name /\ pushable files i p u /\
    DirectPolicy.picked w L A c site xs m /\
    forall t, DirectPolicy.answer files V L i c j B b xs m u p t -> ImageHistory.replay files locate relocate i p u i (S p) t -> cur (S p) t) \/
  exists n receive, Ins op suf args = ins0 "call" [plt (DirectProvider.sym_of n)] /\
    DirectPolicy.visiting files locate relocate V i D c p n j q u receive /\
    forall t, receive t -> ImageHistory.replay files locate relocate i p u i (S p) t -> cur (S p) t.
Proof. intros C At Step. destruct (ByRequest.choose files locate units relocate V L i D c (DirectPolicy.request files locate units relocate V L) (fun _ _ _ => False) (fun _ _ _ _ _ _ _ H => or_introl H) Linked p u op suf args h j q v C At Step) as [Bad|Choice]; [contradiction|exact Choice]. Qed.
Lemma move p u op suf args h q v : cur p u -> nth_error (code A) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next i q None,v) -> cur q v.
Proof. exact (ByRequest.move files locate units relocate V L i D c (DirectPolicy.request files locate units relocate V L) (fun _ _ _ => False) (fun _ _ _ _ _ _ _ H => or_introl H) Linked p u op suf args h q v). Qed.
Lemma exiting p u op suf args h action v : cur p u -> nth_error (code A) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (action,v) ->
  match action with
  | done (Procedure (Returned x)) => x = SelectReturn.caller_pc (call_machine c) /\ locate x = None /\ actual v
  | next j q (Some (back _ _ _ _)) => locate (SelectReturn.caller_pc (call_machine c)) = Some (j,q) /\ actual v
  | _ => True end.
Proof. exact (ByRequest.exiting files locate units relocate V L i D c (DirectPolicy.request files locate units relocate V L) (fun _ _ _ => False) (fun _ _ _ _ _ _ _ H => or_introl H) Linked p u op suf args h action v). Qed.
End Direct.

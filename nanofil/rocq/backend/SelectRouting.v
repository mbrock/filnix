(** A call can leave the file even when the file defines a label
    with the same name. Each local proof checks the route before it
    executes a call. The caller resumes only on a path that reached
    the return address. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Amd64File Located LocatedAllocation SelectTerms Gimso
  SelectFile SelectFragment SelectDriver.
From Backend Require SelectRun SelectExternal SelectRuntime OpenIR OpenLocated.
Import ListNotations.
Local Open Scope nat_scope.

(** The file machine uses a fixed schedule. A linked image supplies
    its own routing policy and tells us which addresses lie outside
    the image. Only calls can leave, and runtime helpers stay local
    to the machine step that invokes them. *)
Inductive routing {rt code} (a : addresses rt code) :=
| FileRun (schedule : nat -> nat -> havoc)
| ImageRun (r : SelectRun.policy) (outside : Z -> Prop)
    (extend : SelectRun.extends_here a r)
    (ordinary : forall op suf args v, op <> "call"%string ->
      SelectRun.leaves r (Ins op suf args) v = false)
    (runtime : forall pc name v, nth_error code pc = Some (ins0 "call" [plt name]) ->
      label_pc code name = None -> SelectExternal.runtime_name name = true ->
      SelectRun.leaves r (ins0 "call" [plt name]) v = false).
Arguments FileRun {rt code} a schedule.

Section Routing.
Context {rt code} {a : addresses rt code} (mode : routing a).

(** For one file the schedule determines which flags the processor
    can choose. A linked program supplies that choice along with the
    rules for calls to other files. *)
Definition policy_of := match mode with
  | FileRun _ hs => SelectRun.file_policy a hs
  | ImageRun _ r _ _ _ _ => r end.

(** Before we ask the runtime to answer a call, we show that the
    processor can reach that line with those registers and bytes. *)
Definition reaches := SelectRun.prefix policy_of.

(** An indirect call reads its target from memory. We therefore check
    where it goes in the machine state just before the call. *)
Definition stays x u := SelectRun.leaves policy_of x u = false.

(** If no instruction in a list can leave the file, we can use the
    same proof of the whole list for every starting state. *)
Definition stays_on lines := forall x, In x lines -> forall u, stays x u.

(** Selection asks the runtime for a loan at a direct helper call or a
    data [[getter]]. Reporters have their own terminal rules. Each rule
    proves that it needs a loan before it asks for one. *)
Definition needs (w : SelectRuntime.world) p := exists name, nth_error code p = Some (ins0 "call" [plt name]) /\
  ~ SelectRuntime.reporter name /\ (SelectExternal.runtime_name name = true \/ SelectRuntime.data_getter w name = true).

(** A getter in another file runs its own instructions. The caller needs
    permission only when the call stays in its file. *)
Definition service_prefix w c := match mode with
  | FileRun _ hs => amd64_reaches a c
  | ImageRun _ r _ _ _ _ => fun p u => needs w p /\ SelectRun.prefix r c p u /\
      forall l, nth_error code p = Some l -> SelectRun.leaves r l u = false end.

Lemma service_here w c p u l : reaches c p u -> nth_error code p = Some l ->
  stays l u -> needs w p -> service_prefix w c p u.
Proof.
  unfold service_prefix,reaches,stays,policy_of. destruct mode; [auto|].
  intros Run At Here Need. split; [exact Need|]. split; [exact Run|].
  intros x Eq. rewrite At in Eq. injection Eq as Same. now subst x.
Qed.

Definition services w md c := SelectRuntime.sites_for_by (service_prefix w c)
  (match mode with FileRun _ _ => fun x => line_at a x = None
   | ImageRun _ _ outside _ _ _ => outside end) w md c a.

Lemma ordinary_here op suf args u : op <> "call"%string -> stays (Ins op suf args) u.
Proof. unfold stays,policy_of. destruct mode; [reflexivity|apply ordinary]. Qed.

Lemma runtime_here pc name u : nth_error code pc = Some (ins0 "call" [plt name]) ->
  label_pc code name = None -> SelectExternal.runtime_name name = true -> stays (ins0 "call" [plt name]) u.
Proof. unfold stays,policy_of. destruct mode; [reflexivity|apply runtime]. Qed.

Lemma extends : SelectRun.extends_here a policy_of.
Proof.
  unfold policy_of. destruct mode as [hs|r outside Extend Ordinary Runtime]; [|exact Extend].
  split; [intros c p At; exists hs,0; now apply at_entry|]. split.
  - intros c p u n (flags & tick & Run) At. exists flags,tick. eapply at_label; eassumption.
  - intros c p u op suf args h j v x Run At _ Step. exact (reaches_step a c p u op suf args h j v Run At Step).
Qed.

Lemma reach_label c p u n : reaches c p u -> nth_error code p = Some (Label (LSym n)) -> reaches c (S p) u.
Proof. exact (proj1 (proj2 extends) c p u n). Qed.

Lemma reach_step c p u op suf args h j v : reaches c p u -> nth_error code p = Some (Ins op suf args) ->
  stays (Ins op suf args) u -> file_step a h p (Ins op suf args) u = Some (Go j,v) -> reaches c j v.
Proof. exact (proj2 (proj2 extends) c p u op suf args h j v). Qed.

Context {OutsideStep : OpenIR.effect}
  (owned : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
  (result : function_call -> procedure_exit -> machine -> outcome -> Memory.mem -> Prop)
  (ge : genv) (lo : layout) (cut : nat -> bool).

(** A call can cross a file boundary only when we link several files.
    For one file we keep the original proof of each machine step. *)
Definition run_by (inv : function_call -> lconfig -> nat -> machine -> Prop) c :=
  match mode with
  | FileRun _ hs => @segment OutsideStep owned result rt code a hs ge lo cut inv c
  | ImageRun _ r _ _ _ _ => SelectRun.tree a OutsideStep r owned result ge lo c cut inv end.

Lemma as_tree inv c stop l p u : run_by inv c stop l p u <->
  SelectRun.tree a OutsideStep policy_of owned result ge lo c cut inv stop l p u.
Proof. unfold run_by,policy_of. destruct mode; [symmetry; apply SelectRun.file_tree_equivalence|reflexivity]. Qed.

Section Rules.
Context (inv : function_call -> lconfig -> nat -> machine -> Prop) (c : function_call).

Lemma routed_label l next pc u name : nth_error code pc = Some (Label (LSym name)) ->
  lreachable ge lo l next -> run_by inv c (cut (S pc)) next (S pc) u -> run_by inv c false l pc u.
Proof. intros At Path End. apply as_tree. eapply SelectRun.label_step; [exact At|exact Path|now apply as_tree]. Qed.

Lemma routed_skip l pc u name : nth_error code pc = Some (Label (LSym name)) ->
  run_by inv c (cut (S pc)) l (S pc) u -> run_by inv c false l pc u.
Proof. intros At End. eapply routed_label; [exact At|apply rt_refl|exact End]. Qed.

Lemma routed_line l pc u op suffix args : nth_error code pc = Some (Ins op suffix args) ->
  stays (Ins op suffix args) u -> permitted owned a lo c l u (Ins op suffix args) ->
  (forall h, match file_step a h pc (Ins op suffix args) u with
    | Some (Go next,v) => exists m, lreachable ge lo l m /\ run_by inv c (cut next) m next v
    | Some (Halt why,v) => finished result ge lo c l why v
    | None => False end) -> run_by inv c false l pc u.
Proof.
  intros At Local Access Step. apply as_tree. eapply SelectRun.local_step; [exact At|now left|exact Local| | |].
  - intros h j v _ Go. specialize (Step h). rewrite Go in Step. destruct Step as (m & Path & End).
    exists m. split; [now apply OpenLocated.lift_run|now apply as_tree].
  - intros h why v _ Halt. specialize (Step h). now rewrite Halt in Step.
  - intros h _. specialize (Step h). destruct (file_step a h pc (Ins op suffix args) u) as [[act v]|];
      [now exists act,v|contradiction].
Qed.
End Rules.

(** ## Crossing a cut

    When two variables share a register, the compiler can omit a
    copy between them. We still have to record the new value before
    the next instruction reads it, even just after a call returns. *)
Section Cuts.
Context (c : function_call).
Let tree := SelectRun.tree a OutsideStep policy_of owned result ge lo c cut.

Lemma settle_by before after l pc u :
  (forall last j v, cut j = true -> before c last j v ->
    exists next, lreachable ge lo last next /\ after c next j v) ->
  run_by before c false l pc u -> run_by after c false l pc u.
Proof.
  intros Advance Tree. apply as_tree in Tree. apply as_tree.
  assert (Lift : forall stop last j v, tree before stop last j v ->
    (stop = true -> cut j = true) -> exists next, (stop = false -> next = last) /\
      lreachable ge lo last next /\ tree after stop next j v).
  { fix IH 5. intros stop last j v T.
    destruct T as [last j v R|last mid j v name At Path Tail|
      last j v op suf args x At Permit Local Next Halt Progress|
      last j v op suf args accept x At Permit Away Ask Resume]; intro C.
    - destruct (Advance last j v (C eq_refl) R) as (next & Step & End).
      exists next. split; [discriminate|]. split; [exact Step|now apply SelectRun.leaf].
    - destruct (IH _ _ _ _ Tail (fun H => H)) as (next & _ & Step & End).
      exists last. split; [auto|]. split; [apply rt_refl|].
      eapply SelectRun.label_step; [exact At|eapply rt_trans; eassumption|exact End].
    - exists last. split; [auto|]. split; [apply rt_refl|].
      eapply SelectRun.local_step; [exact At|exact Permit|exact Local| |exact Halt|exact Progress].
      intros h dst t Choice Go. destruct (Next h dst t Choice Go) as (mid & Path & Tail).
      destruct (IH _ _ _ _ Tail (fun H => H)) as (next & _ & Step & End).
      exists next. split; [eapply rt_trans; [exact Path|now apply OpenLocated.lift_run]|exact End].
    - exists last. split; [auto|]. split; [apply rt_refl|].
      eapply SelectRun.transfer; [exact At|exact Permit|exact Away|exact Ask|].
      intros t Accept Reach. destruct (Resume t Accept Reach) as (mid & Path & Tail).
      destruct (IH _ _ _ _ Tail (fun H => H)) as (next & _ & Step & End).
      exists next. split; [eapply rt_trans; [exact Path|now apply OpenLocated.lift_run]|exact End]. }
  destruct (Lift _ _ _ _ Tree ltac:(discriminate)) as (next & Same & _ & End).
  now rewrite <- (Same eq_refl).
Qed.

(** A local step extends the current path. A transfer provides the
    new path when the callee returns, so we never have to assume that
    a return which satisfies the contract actually took place. *)
Lemma reached_by state stop l pc u : run_by state c stop l pc u -> reaches c pc u ->
  run_by (fun call m j v => state call m j v /\ reaches call j v) c stop l pc u.
Proof.
  intro Start. apply as_tree in Start. intro Reach. apply as_tree. revert stop l pc u Start Reach.
  fix IH 5. intros stop l pc u Tree Reach.
  destruct Tree as [l pc u R|l next pc u name At Path Tail|
    l pc u op suf args x At Permit Local Next Halt Progress|
    l pc u op suf args accept x At Permit Away Ask Resume].
  - apply SelectRun.leaf. now split.
  - eapply SelectRun.label_step; [exact At|exact Path|]. apply (IH _ _ _ _ Tail). eapply reach_label; eassumption.
  - eapply SelectRun.local_step; [exact At|exact Permit|exact Local| |exact Halt|exact Progress].
    intros h j v Choice Step. destruct (Next h j v Choice Step) as (next & Path & More).
    exists next. split; [exact Path|]. apply (IH _ _ _ _ More). exact (reach_step c pc u op suf args h j v Reach At Local Step).
  - eapply SelectRun.transfer; [exact At|exact Permit|exact Away|exact Ask|].
    intros v Accept AtReturn. destruct (Resume v Accept AtReturn) as (next & Path & More).
    exists next. split; [exact Path|exact (IH _ _ _ _ More AtReturn)].
Qed.
End Cuts.

(** ## Placing a fragment

    A fragment proves what a list of instructions does before we
    know its position in the file. A call in the middle can leave the
    file, so the path to the last instruction includes outside steps. *)
Section Placement.
Context (inv : function_call -> lconfig -> nat -> machine -> Prop) (c : function_call)
  (post : option target -> lconfig -> machine -> Prop) (last : nat) (start : lconfig).
Let path := OpenLocated.open_lreachable OutsideStep ge lo start.
Let fragment := SelectRun.fragment_with a OutsideStep policy_of owned result ge lo c post.
Let tree := SelectRun.tree a OutsideStep policy_of owned result ge lo c cut inv.

Lemma placed_by
  (exit_at : forall dst l v j, path l -> post dst l v -> destination code last dst j ->
    run_by inv c (cut j) l j v)
  lines pc l u : path l -> placed_at code pc lines -> pc + List.length lines = last ->
  (forall j, pc < j < last -> cut j = false) -> fragment lines pc l u ->
  run_by inv c (match lines with [] => cut pc | _ => false end) l pc u.
Proof.
  revert pc l u. induction lines as [|line tail IH]; intros pc l u Path Here Size Interior Run.
  - exact (exit_at None l u pc Path Run ltac:(cbn in Size |- *; lia)).
  - pose proof (Here O line eq_refl) as At. rewrite Nat.add_0_r in At.
    assert (More : forall m v, path m -> fragment tail (S pc) m v -> tree (cut (S pc)) m (S pc) v).
    { intros m v Path' Next. apply as_tree. cbn [List.length] in Size.
      replace (cut (S pc)) with (match tail with [] => cut (S pc) | _ => false end).
      - apply IH; [exact Path'| |lia|intros; apply Interior; lia|exact Next].
        intros k x Pos. rewrite Nat.add_succ_l, <- Nat.add_succ_r. exact (Here (S k) _ Pos).
      - destruct tail; [reflexivity|]. symmetry. apply Interior. cbn in Size. lia. }
    apply as_tree. destruct line as [[|name]| |op suf args|]; try contradiction.
    + eapply SelectRun.label_step; [exact At|apply rt_refl|now apply More].
    + cbn [fragment SelectRun.fragment_with] in Run. destruct Run as [Safe Step].
      destruct (SelectRun.leaves policy_of (Ins op suf args) u) eqn:Route.
      * destruct Step as (accept & Ask & Resume).
        eapply SelectRun.transfer; [exact At|exact Safe|exact Route|exact Ask|].
        intros v Accept Reach. destruct (Resume v Accept Reach) as (m & Next & Rest).
        exists m. split; [exact Next|]. apply More; [eapply rt_trans; eassumption|exact Rest].
      * eapply SelectRun.local_step; [exact At|now left|exact Route| | |].
        -- intros h j v _ Go. specialize (Step h). rewrite Go in Step.
           destruct Step as (m & Next & [[-> Rest]|(name & Target & End)]); exists m; split; try assumption.
           ++ apply More; [eapply rt_trans; eassumption|exact Rest].
           ++ apply as_tree. exact (exit_at (Some name) m v j (rt_trans _ _ _ _ _ Path Next) End Target).
        -- intros h why v _ Halt. specialize (Step h). now rewrite Halt in Step.
        -- intros h _. specialize (Step h). destruct (file_step a h pc (Ins op suf args) u) as [[act v]|];
             [now exists act,v|contradiction].
Qed.
End Placement.
End Routing.

(** A schedule limits which flags a step may choose. It does not
    change which calls the runtime must answer in a single file. *)
Lemma file_services {rt code} (a : addresses rt code) hs w md c :
  services (FileRun a hs) w md c = SelectRuntime.sites_for w md c a.
Proof. reflexivity. Qed.

Lemma file_stays {rt code} (a : addresses rt code) hs lines : stays_on (FileRun a hs) lines.
Proof. intros x _ u. reflexivity. Qed.

(** The caller puts arguments in registers and on the stack. We check
    where the callee finds them and which calls it can make from each
    instruction it reaches. *)
Section Family.
Context {OutsideStep : OpenIR.effect} (family : Syntax.module -> plan_item -> bool)
  (ready : Syntax.module -> function_call -> Prop)
  (owned : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
  (result : function_call -> procedure_exit -> machine -> outcome -> Memory.mem -> Prop)
  (md : Syntax.module) (outputs : list (list (list line))) {rt} (a : addresses rt (output_lines outputs)).

Record family_by (mode : routing a) (sites : function_call -> Prop) ge
    (inv : function_call -> lconfig -> nat -> machine -> Prop) : Prop := {
  seed_by : forall c pc, ready md c -> returns_outside a c /\ sites c ->
    label_pc (output_lines outputs) (call_label c) = Some pc ->
    exists fr st fuel, call_frame (call_function c) (call_arguments c) = Some fr /\ (fuel < 0)%Z /\
      loaded (lo_place (layout_of md) (call_function c)) (fr_env fr) st /\ cuts outputs md pc = true /\
      rep outputs md inv c (mkLConfig (placed fr st) [] (call_memory c) fuel) pc (call_machine c);
  run_item_by : forall x c l pc u, family md x = true -> site outputs md x l pc -> cuts outputs md pc = true ->
    reaches mode c pc u -> inv c l pc u ->
    run_by mode (OutsideStep:=OutsideStep) owned result ge (layout_of md) (cuts outputs md) (rep outputs md inv) c false l pc u
}.

(** For one file we can use the existing instruction proofs without
    changing the arguments or the guarantees of the driver. *)
Lemma file_family (sites : forall rt code, addresses rt code -> Syntax.module -> function_call -> Prop) hs ge inv :
  family_by (FileRun a hs) (sites rt (output_lines outputs) a md) ge inv <->
  family_sound (OutsideStep:=OutsideStep) family ready owned result sites md outputs a hs ge inv.
Proof. split; intros [Seed Run]; constructor; [exact Seed|exact Run|exact Seed|exact Run]. Qed.
End Family.

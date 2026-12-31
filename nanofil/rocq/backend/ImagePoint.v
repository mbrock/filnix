(** A function owns the accesses of its own instructions. A [[getter]]
    borrows its caller's stack instead. We keep the caller's IR state
    while the getter runs, so both cases justify the same machine step. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge FunctionImage FileCuts ImagePolicy ImageHistory.
From Backend Require SelectFileExit SelectReturn LinkedIR.
Import ListNotations.

Lemma cache_clear w md c : ready w md c \/ PacketRoot.Generic.ready w md c ->
  forall key g flag, data_cache w key = Some (g,flag) -> forall x, (address g <= x < address g + 16)%Z ->
    ~ (limit (call_machine c) - stack_slack <= x < SelectRep.stack (call_machine c) + 8)%Z.
Proof.
  intros [R|R] key g flag Cache x X Stack.
  - apply (proj1 (proj2 (initial_data _ _ _ R) _ _ _ Cache x X)). now apply SelectRetained.lent_stack.
  - apply (proj1 (proj2 (PacketRoot.Generic.initial_data _ _ _ R) _ _ _ Cache x X)).
    left. unfold PacketRoot.stack_end. destruct (PacketRoot.adapter c); lia.
Qed.

Definition fixed_file (A : file) := forall f, In (IFunc f) (program A) -> variadic_func f = false.
Lemma fixed_ready A w c : fixed_file A -> (ready w (program A) c \/ PacketRoot.Generic.ready w (program A) c) -> ready w (program A) c.
Proof.
  intros All [Ok|G]; [exact Ok|]. destruct (PacketRoot.Generic.initial_call _ _ _ G) as (In0 & Adapter & _).
  unfold PacketRoot.adapter in Adapter. rewrite (All _ In0) in Adapter. discriminate.
Qed.
Lemma fixed_not_adapter w md c : ready w md c -> PacketRoot.adapter c = false.
Proof. intro R. destruct (initial_call _ _ _ R) as [[_ (spec & u & _ & _ & _ & _ & _ & F)] _]. unfold PacketRoot.adapter. now rewrite F. Qed.

Lemma fixed_owned c m v p n r : PacketRoot.adapter c = false ->
  (PacketRoot.image_owned c m v p n r <-> FileCall.owned c m v p n r).
Proof.
  intro Fixed. split; intros [S|[T|[Param|Rest]]];
    [now left|right; now left| |right; right; now right|now left|right; now left| |right; right; now right].
  - right; right; left. exact (proj2 Param).
  - right; right; left. now split.
Qed.

Section Points.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable first : function_call.
Let E := LinkedIR.E_link L.

Lemma fixed_packet_links view i w origin : (forall j, fixed_file (files j)) ->
  packet_links files locate relocate L view i w origin.
Proof.
  unfold packet_links. cbn zeta. intros All site b xs m p u F thread D' j r Ask Route (f & Member & _ & Var & _).
  rewrite (All j f Member) in Var. discriminate.
Qed.

(** A function that takes its arguments in a buffer can be entered from
    another file, and it can call a getter in another file. It cannot
    yet call a library routine or a function in another file. [ask],
    [direct_ask] and [SelectLibrary.generic_ask] each require the
    fixed form of [ready] for the function that makes the call. *)
Definition cuts i D c inv := direct_cut files locate units relocate V L i D c inv /\
  thunk_cut files locate relocate V L i D c inv /\ getter_cut files locate relocate V i D c inv /\
  inside_cut files locate relocate V L i D c inv /\
  forall p u l j q, active files locate relocate i c inv p u -> nth_error (code (files i)) p = Some l ->
    foreign files locate relocate i l u = Some (j,q) ->
    pushable files i p u /\
    exists receive, offer files locate units relocate (ImageViews.active_world V i D) L i c p u l receive /\
      forall v, receive v -> inv (S p) v.

Definition resumes (rest : list (@suspended count)) j q v :=
  exists frame tail, rest = frame :: tail /\ j = owner frame /\ q = resume frame /\ accepts frame v.

Definition finish rest i D c := forall x v o m, x = SelectReturn.caller_pc (call_machine c) ->
  PacketRoot.result E (ImageViews.active_world V i D) (env (files i)) c (Returned x) v o m ->
  match locate x with
  | Some (j,q) => resumes rest j q v
  | None => rest = [] /\ x = SelectReturn.caller_pc (call_machine first)
  end.

Definition visiting rest i caller D c p u := let A := files i in
  (exists ir, ir_reaches E (env (files caller)) c ir) /\
  exists state : nat -> machine -> Prop, state p u /\
    forall r t, state r t -> recognised (code A) r /\ progress files locate relocate i r t /\
      (forall ir access, amd64_attempts (addr A) r t access -> owns PacketRoot.image_owned (rt A) (code A) c ir t access) /\
      ((exists op suf args, nth_error (code A) r = Some (Ins op suf args)) \/
       (exists name, nth_error (code A) r = Some (Label (LSym name)) /\ state (S r) t)) /\
      forall op suf args h action v, let l := Ins op suf args in
        nth_error (code A) r = Some l -> step files locate relocate i r h l t = Some (action,v) ->
        (exists k, action = next i k None /\ state k v) \/
        (exists j q, action = next j q (Some (back i j q v)) /\ resumes rest j q v) \/
        exists name why, l = ins0 "call" [plt name] /\ action = done (RuntimeStop name why) /\
          call_helper (rt A) name t = None /\ helper_stop (rt A) name t = Some why /\
          allowed_stop (ImageViews.active_world V i D) name t why.

Definition point rest i caller D c p u :=
  (caller = i /\ entry files locate relocate (ImageViews.active_world V i D) i c /\ finish rest i D c /\
   exists inv, cuts i D c inv /\ active files locate relocate i c inv p u) \/ visiting rest i caller D c p u.

Definition scoped_point (scope : id -> bool) rest i caller D c p u :=
  scope i = true /\ point rest i caller D c p u.

Lemma move rest i caller D c p u q v : point rest i caller D c p u -> replay files locate relocate i p u i q v ->
  ((exists name, nth_error (code (files i)) p = Some (Label (LSym name)) /\ q = S p /\ v = u) \/
   exists op suf args h, nth_error (code (files i)) p = Some (Ins op suf args) /\
     step files locate relocate i p h (Ins op suf args) u = Some (next i q None,v)) -> point rest i caller D c q v.
Proof.
  intros [(-> & Entry & End & inv & Cuts & Active)|[IR [state [Here All]]]] Replay Way.
  - left. split; [reflexivity|]. split; [exact Entry|]. split; [exact End|]. exists inv. split; [exact Cuts|].
    destruct Cuts as (_ & _ & _ & [_ Inside] & _).
    destruct (Inside _ _ Active) as (_ & _ & _ & LabelStep & Run).
    split; [|destruct Active as [_ (history & Reach & Depth)]; exact (Replay _ _ _ _ Reach Depth)].
    destruct Way as [(name & At & -> & ->)|(op & suf & args & h & At & Step)]; [now apply (LabelStep name)|].
    unfold step in Step. destruct (foreign _ _ _ _ _ _) as [[j r]|] eqn:F.
    { destruct (enter_local _ _ _ _) as [[[|] t]|]; discriminate. }
    specialize (Run op suf args h At F). destruct (file_step _ _ _ _ _) as [[[r|why] t]|] eqn:X; try discriminate.
    + inversion Step; subst. now apply (proj1 Run q v).
    + destruct why as [[x| |]| | | | |x]; try discriminate; destruct (locate x) as [[j r]|]; discriminate.
  - right. split; [exact IR|]. exists state. split; [|exact All].
    destruct (All _ _ Here) as (_ & _ & _ & Form & Run).
    destruct Way as [(name & Eq & -> & ->)|(op & suf & args & h & Eq & Step)].
    + destruct Form as [(a & b & d & At)|(n & At & Next)]; congruence.
    + destruct (Run _ _ _ _ _ _ Eq Step) as [(k & Eq' & Next)|[(j & r & Eq' & _)|(n & why & _ & Eq' & _)]]; congruence.
Qed.

Lemma observe rest i caller D c p u : point rest i caller D c p u -> let A := files i in
  recognised (code A) p /\ progress files locate relocate i p u /\
  (forall op suf args h x v, nth_error (code A) p = Some (Ins op suf args) ->
    step files locate relocate i p h (Ins op suf args) u = Some (done (Procedure (Returned x)),v) ->
    rest = [] /\ x = SelectReturn.caller_pc (call_machine first)) /\
  (forall op suf args h j q v, nth_error (code A) p = Some (Ins op suf args) ->
    step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (back i j q v)),v) -> resumes rest j q v) /\
  exists ir, ir_reaches E (env (files caller)) c ir /\ forall access, amd64_attempts (addr A) p u access ->
    owns PacketRoot.image_owned (rt A) (code A) c ir u access \/ capability_permits ir access.
Proof.
  intros [(-> & Entry & End & inv & (_ & _ & _ & [_ Inside] & _) & Active)|[[ir IR] [state [Here All]]]] A.
  - destruct (Inside _ _ Active) as (Rec & Prog & Access & _ & Run).
    split; [exact Rec|]. split; [exact Prog|]. split; [|split; [|exact Access]].
    all: intros op suf args h; intros until v; intros At Step; unfold step in Step;
      destruct (foreign _ _ _ _ _ _) as [[k r]|] eqn:F;
      [destruct (enter_local _ _ _ _) as [[[|] t]|]; discriminate|];
      destruct (file_step _ _ _ _ _) as [[[z|[[y| |]| | | | |y]] t]|] eqn:X; try discriminate;
      destruct (locate y) as [[k r]|] eqn:Hit; try discriminate;
      destruct (proj2 (Run op suf args h At F) y t X) as [Pc (o & m & Result)];
      specialize (End _ _ _ _ Pc Result); rewrite Hit in End; inversion Step; subst; exact End.
  - destruct (All _ _ Here) as (Rec & Prog & Access & _ & Run).
    split; [exact Rec|]. split; [exact Prog|]. split; [|split].
    + intros op suf args h x v At Step. destruct (Run _ _ _ _ _ _ At Step) as [(k & Eq & _)|[(j & r & Eq & _)|(n & why & _ & Eq & _)]]; discriminate.
    + intros op suf args h j q v At Step. destruct (Run _ _ _ _ _ _ At Step) as [(k & Eq & _)|[(k & r & Eq & Back)|(n & why & _ & Eq & _)]]; congruence.
    + exists ir. split; [exact IR|]. intros a Touch. left. exact (Access _ _ Touch).
Qed.
End Points.

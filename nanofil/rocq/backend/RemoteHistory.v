(** A packet belongs to the caller that sent it. When the callee
    suspends, its caller moves one place down the stack. When the
    callee resumes, the same caller must still be waiting there. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine Steps.
From Backend Require Import SelectTerms Amd64File Gimso SelectRuntime SelectCrossEdge ImageViews
  ImageExtended FunctionImage.
From Backend Require DirectManifest NextChoice BufferedOrigin GenericMiss BufferEntry PacketRoot.
Import ListNotations.
Section Image.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).

(** The label alone does not tell us whether a named call or a
    signature miss entered a variadic adapter. Only a miss records
    the original arguments alongside the converted prefix. *)
Definition origin rest j d child how := how = BufferedOrigin.ordinary \/
  exists i p u q D c prev receive tail ys xs,
    rest = (Suspend i (S p) D c receive,prev)::tail /\ how = BufferedOrigin.packet ys xs /\
    GenericMiss.miss_roots files locate relocate V L extra i p u j q D c prev d child how receive /\
    child_account files V L first extra j child how /\
    ((BufferedOrigin.fixed_buffer child = true /\ call_arguments child = ys) \/
     (PacketRoot.adapter child = true /\ call_arguments child = xs)).

Fixpoint suspended (rest : list (@FunctionImage.suspended count * BufferedOrigin.binding)) : Prop :=
  match rest with
  | [] => True
  | (frame,prev)::tail => origin tail (owner frame) (saved frame) (parent frame) prev /\ suspended tail
  end.

Lemma missed i p u j q D c prev d child how receive rest :
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c prev d child how receive ->
  child_account files V L first extra j child how ->
  origin ((Suspend i (S p) D c receive,prev)::rest) j d child how.
Proof.
  intros Miss Account. pose proof Miss as (a & site & cfg & F & ys & words & fr & Ask & Conv & Child & Bound & _).
  right. exists i,p,u,q,D,c,prev,receive,rest,ys,(call_arguments a).
  split; [reflexivity|]. split; [exact Bound|]. split; [exact Miss|]. split; [exact Account|].
  destruct Ask as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & Label & _ & Raw & _).
  rewrite Child,Raw. unfold BufferedOrigin.fixed_buffer,BufferEntry.buffer,PacketRoot.adapter.
  cbn [BufferedOrigin.with_arguments call_function call_label call_arguments]. rewrite Label,String.eqb_refl.
  destruct (variadic_func f) eqn:Var; [right|now left]. split; [|reflexivity].
  unfold BufferEntry.label,Abi.public_object in Label. cbv zeta in Label.
  destruct (Abi.adapter_return (fn_ret f)); [|discriminate]. cbn in Label. rewrite Var in Label.
  injection Label as <-. now rewrite String.eqb_refl.
Qed.

(** A getter or a refusal visits a different file on behalf of the
    current caller. Its own frame hides the caller's packet until
    the visit returns. *)
Theorem history_with {loader} log rest i caller D c how :
  explains_with (loader:=loader) (extra:=extra) files locate units relocate V L start first log rest i caller D c how ->
  (i = caller -> origin rest caller D c how) /\ suspended rest.
Proof.
  induction 1; cbn zeta in *.
  1: split; [intro; now left|exact I].
  all: destruct IHexplains_with as [Now Saved].
  all: try solve [split; [intro; now left|split; [exact (Now eq_refl)|exact Saved]]].
  - split; [|split; [exact (Now eq_refl)|exact Saved]]. intros ->. destruct H0 as [Ne _]. contradiction.
  - destruct Saved as [Top Tail]. split; [intro; exact Top|exact Tail].
  - split; [intro; eapply missed; eassumption|split; [exact (Now eq_refl)|exact Saved]].
  - split; [|split; [exact (Now eq_refl)|exact Saved]]. intros ->.
    destruct H0 as (d & a & site & cfg & F & (_ & _ & Away & _) & _).
    unfold foreign in Away. destruct (destination _ _ _ _ _ _) as [[k r]|]; [|discriminate].
    destruct (Fin.eq_dec i k); congruence.
  - split; [|split; [exact (Now eq_refl)|exact Saved]]. intros ->. destruct H0 as [Ne _]. contradiction.
  - split; [|split; [exact (Now eq_refl)|exact Saved]]. intros ->. destruct loader; [|contradiction].
    destruct H0 as (n & l & K & ro & arr & g & a & its & _ & [Ne _] & _). contradiction.
Qed.
Definition history := @history_with None.
End Image.

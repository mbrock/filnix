(** A function may read arguments above its return address only if
    its caller put them there. We check how the function received its
    arguments before we reuse the proof for a single file. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64File Amd64ProcedureLoop Located Gimso
  SelectRep SelectFile SelectRouting SelectRun.
From Backend Require BufferEntry BufferedEvent BufferedOrigin SelectRuntime.

Section Change.
Context {rt code} (a : addresses rt code) (E : OpenIR.effect) (r : policy) (result : FileCall.exit_contract)
  (ge : genv) (lo : layout) (c : function_call) (cut : nat -> bool)
  (rep : function_call -> lconfig -> nat -> machine -> Prop).
Lemma change_ownership (P Q : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop) :
  (forall m v p n k, P c m v p n k -> Q c m v p n k) -> forall stop l pc u,
  tree a E r P result ge lo c cut rep stop l pc u -> tree a E r Q result ge lo c cut rep stop l pc u.
Proof.
  intro Extend.
  assert (Allow : forall l u x, permitted P a lo c l u x -> permitted Q a lo c l u x).
  { intros l u x (o & Dec & Touch). exists o. split; [exact Dec|]. intros p n k H.
    destruct (Touch _ _ _ H) as [Own|Rest]; [left; now apply Extend|now right]. }
  fix IH 5. intros stop l pc u T.
  destruct T as [l pc u State|l next pc u n At Steps Tail|l pc u op suf args x At Permit Stay Next Halt Progress|
    l pc u op suf args accept x At Permit Away Ask Resume].
  - now apply leaf.
  - eapply label_step; [exact At|exact Steps|now apply IH].
  - eapply local_step; [exact At| |exact Stay| |exact Halt|exact Progress].
    + destruct Permit as [Now|(last & Step & o & Dec & Touch)]; [left; now apply Allow|].
      right. exists last. split; [exact Step|]. exists o. split; [exact Dec|]. intros p n k H.
      destruct (Touch _ _ _ H) as [Own|Rest]; [left; now apply Extend|now right].
    + intros h j v Choice Step. destruct (Next h j v Choice Step) as (m & Path & More).
      exists m. split; [exact Path|exact (IH _ _ _ _ More)].
  - eapply transfer; [exact At|now apply Allow|exact Away|exact Ask|]. intros v Accept Prefix.
    destruct (Resume v Accept Prefix) as (m & Path & More). exists m. split; [exact Path|exact (IH _ _ _ _ More)].
Qed.

(** A function entered through a buffer cannot borrow stack arguments.
    Readiness rules out that entry even when the function has a fixed
    signature. This lets the caller use the stricter rule in both directions. *)
Lemma fixed w md : SelectRuntime.ready w md c -> forall stop l pc u,
  tree a E r FileCall.owned result ge lo c cut rep stop l pc u <->
  tree a E r BufferEntry.owned result ge lo c cut rep stop l pc u.
Proof.
  intro Ready. pose proof (BufferedEvent.fixed _ _ _ Ready) as Fixed.
  unfold BufferedOrigin.buffered in Fixed. apply orb_false_iff in Fixed as [_ Entry].
  intros. split; apply change_ownership; intros m v p n k; unfold FileCall.owned,BufferEntry.owned;
    rewrite Entry; tauto.
Qed.
End Change.

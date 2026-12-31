(** A function [[getter]] starts with an address calculation. A data
    getter starts with a load, so they cannot share an entry point. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectCrossEdge SelectFunctionGet FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require BufferedOrigin BufferedGetter PacketRoot PacketTransfer BufferEntry SelectGetter PacketVisit ImageOrigin.
Import ListNotations.
Local Open Scope string_scope.

(** The physical call has no parameters. Its access proof cannot
    depend on an argument above the caller's return address. *)
Lemma physical rt code c ir t access :
  owns PacketRoot.image_owned rt code (PacketTransfer.physical c) ir t access ->
  owns BufferEntry.owned rt code c ir t access.
Proof.
  intros [[H|[H|[(_ & _ & a & InA & _)|H]]]|H].
  - left. now left.
  - left. right. now left.
  - contradiction.
  - left. right. right. now right.
  - now right.
Qed.

(** For an ordinary caller, both descriptions of the entry label
    reserve the same stack words for the getter. *)
Lemma agreement w md c : ImageOrigin.source w md c -> agrees c.
Proof.
  unfold ImageOrigin.source. destruct (PacketRoot.adapter c); [|exact (ready_agreement w md c)].
  intro R. destruct (PacketRoot.Generic.initial_call _ _ _ R) as (_ & A & _ & Ret & _).
  unfold agrees. rewrite A. unfold PacketRoot.adapter in A. apply andb_true_iff in A as [Var Name].
  unfold BufferEntry.buffer, BufferEntry.label, Abi.public_object. rewrite Var.
  destruct Ret as [E|[E|[E|[E|[]]]]]; rewrite <- E; exact Name.
Qed.
Section Match.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable w : world.
Variable i j : id.
Variable q : nat.
Let B := files j.

Lemma disjoint n k b g : built B -> getter_route files locate i j q n -> getter_route files locate i j q k ->
  function_binding files w i j n b -> data_binding files w i j k g -> False.
Proof.
  intros (_ & _ & (os & Build & Code & Unique) & _) (_ & Fn & _) (_ & Data & _)
    (_ & Test & _) (_ & flag & (lk & a & items & fs & Member & Flags & _) & _).
  destruct (In_nth_error _ _ Member) as [idx At]. fold B in Fn,Data,Test,At. rewrite Code in Fn,Data,Unique.
  destruct (function_position _ _ _ Build Unique (local_definition _ _ Test)) as (dst & Where & Lines & _).
  rewrite Fn in Where. injection Where as <-.
  destruct (SelectGetter.getter_position _ _ _ _ _ _ _ _ _ Build Unique At Flags) as (dst & Where & More & _).
  change (label_pc (Amd64AuditCompiler.output_lines os) (getter_symbol (name_text k)) = Some dst) in Where.
  rewrite Data in Where. injection Where as <-.
  pose proof (Lines 0%nat _ eq_refl) as Lea. pose proof (More 0%nat _ eq_refl) as Load.
  rewrite Lea in Load. discriminate.
Qed.

(** Two IR names can have the same assembly spelling. Once we rule out
    a data getter, the object symbol fixes both result registers. *)
Lemma same c how n k b x u receive : built B -> getter_route files locate i j q n -> getter_route files locate i j q k ->
  name_text n = name_text k -> function_binding files w i j n b ->
  (getter_request files w c i j k x u receive \/
   (x = ins0 "call" [plt (getter_symbol (name_text k))] /\ BufferedGetter.request files w c how i j k u receive)) ->
  receive = PacketVisit.pair u b.
Proof.
  intros Build Fn Route Eq Bind Req. pose proof (disjoint n k b) as Exclude.
  destruct Req as [Ord|[_ (_ & _ & l & K & ro & arr & g & flag & Data & _)]]; [|exfalso; eapply Exclude; eassumption].
  destruct Ord as [a [Other|(g & Data & _)]|l K ro arr g flag _ _ Data _ _ _ _ _ _]; try (exfalso; eapply Exclude; eassumption).
  destruct Bind as (_ & _ & _ & _ & X). destruct Other as (_ & _ & _ & _ & Y).
  rewrite Eq,Y in X. injection X as X. assert (a=b) by lia. now subst a.
Qed.
End Match.

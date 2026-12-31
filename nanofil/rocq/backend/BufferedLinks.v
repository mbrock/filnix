(** A private [[frame]] adds slots to the public stack map.
    The collector must still find the caller’s roots after the body unlinks that frame. *)
From Backend Require BufferedBase.
From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64File
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectReturn SelectDriver SelectInstall
  SelectHomes SelectRetained SelectInv SelectCopy SelectRuntime SelectMap SelectMapChain SelectMapOuter
  SelectMapKeep SelectMapLocal SelectMapMove SelectMapStack SelectEntry.
From Backend Require PacketRoot ProviderRoot ColdOrigin SelectMapActive SelectMapEntry SelectAuxRow SelectAuxLayout
  SelectLocalStart SelectLocalState SelectForwardWindow LocatedNeed LocatedLive SelectCall.
Import ListNotations.
Local Open Scope Z_scope.

(** Each link that the collector follows now was present at public entry. *)
Lemma reverse s u : surviving s u -> forall p o,
  frame_chain u (top s) (word_at u (top s+8)) p o -> linked_frame s (saved_origin s) p o.
Proof.
  intros Keep p o H. induction H as [NZ|p o Link Old NZ].
  - rewrite (proj1 (proj2 (Keep _ _ (current _ _ _ NZ)))). unfold saved_origin.
    rewrite (proj2 (Z.eqb_neq _ _) NZ). now constructor.
  - rewrite (proj1 (Keep _ _ Old)) in NZ |- *.
    pose proof (parent _ _ _ _ _ Old NZ) as Next.
    now rewrite (proj1 (proj2 (Keep _ _ Next))).
Qed.

(** The prologue needs the private stack bound. The return needs the public one. *)
Lemma links w md c u v : let s := call_machine c in
  BufferedBase.ready w md c -> stack u <= stack s -> tls u = tls s -> top u = top s ->
  surviving s u -> surviving s v -> metadata_kept w s v ->
  SelectInv.callers_linked w s s v /\ SelectInv.callers_linked w u u v.
Proof.
  intros s Ready High Thread Head AtEntry Now Meta.
  destruct (BufferedBase.callers _ _ _ Ready) as (K & _ & Outer & _).
  fold s in Outer.
  assert (Copy : forall p o, linked_frame s (saved_origin s) p o -> linked_frame u (saved_origin u) p o).
  { intros p o L. unfold linked_frame,saved_origin. rewrite Head. induction L as [NZ|p o L IH NZ].
    - unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) NZ),(proj1 (proj2 (AtEntry _ _ (current _ _ _ NZ)))). constructor; exact NZ.
    - pose proof (parent _ _ _ _ _ IH ltac:(now rewrite (proj1 (AtEntry _ _ L)))) as Next.
      rewrite (proj1 (AtEntry _ _ L)),(proj1 (proj2 (AtEntry _ _ (parent _ _ _ _ _ L NZ)))) in Next. exact Next. }
  split; intros p o L.
  1: change (frame_chain v (top s) (word_at v (top s+8)) p o) in L.
  2: change (frame_chain v (top u) (word_at v (top u+8)) p o) in L; rewrite Head in L.
  all:
    pose proof (reverse _ _ Now _ _ L) as Old;
    destruct (Outer _ _ Old) as (_ & _ & _ & _ & Listed & Above & [[Away _] _] & _);
    pose proof (proj1 (counts_kept _ _ _ _ Meta Listed)) as Eq;
    split; [lia|]; split; [lia|]; split; [now rewrite Eq|]; split;
    [right;auto|rewrite (proj1 (Now _ _ Old)); intro NZ; right;
      destruct (Outer _ _ (parent _ _ _ _ _ Old NZ)) as (_ & _ & _ & _ & _ & Bound & _);lia].
Qed.

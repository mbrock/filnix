(** The adapter adds a return address without adding a link for the
    collector. The function body must therefore see the same chain of
    older [[frame|frames]] that the public caller supplied. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler
  SelectTerms SelectRep SelectRuntime SelectRetained SelectInv ImageOriginBody.
From Backend Require PacketRoot PacketBodyCut.
Local Open Scope Z_scope.

Lemma same_chain s t : top t = top s -> surviving s t -> forall p o,
  linked_frame t (saved_origin t) p o -> linked_frame s (saved_origin s) p o.
Proof.
  intros Head Old p o Path. induction Path as [NZ|p o Path IH NZ].
  - rewrite Head in NZ. pose proof (SelectRuntime.current s _ (saved_origin s) NZ) as First.
    unfold saved_origin. rewrite Head,(proj2 (Z.eqb_neq _ _) NZ), (proj1 (proj2 (Old _ _ First))).
    now apply SelectRuntime.current.
  - rewrite (proj1 (Old _ _ IH)) in NZ |- *.
    pose proof (SelectRuntime.parent _ _ _ _ _ IH NZ) as Next.
    rewrite (proj1 (proj2 (Old _ _ Next))). exact Next.
Qed.

(** The collector walks from the newest call to the oldest. When it
    reaches a frame that predates the adapter, it must find the same
    pointer to the next frame that the caller left there. *)
Lemma public_links w md os rt (a : addresses rt (output_lines os)) o inner l s v :
  anchor w md os a o inner v -> resident w md o l v ->
  callers_linked w (call_machine inner) s v -> callers_linked w (call_machine o) s v.
Proof.
  unfold anchor. destruct (PacketRoot.adapter o); [|now intros ->].
  intros (pl & b & pc & _ & _ & _ & _ & (_ & (D & _ & SP & _ & TLS & _ & Head & _) & _) &
    _ & _ & Old & _ & Links & _) (K & ro & arrays & Held & _) Inner.
  assert (Top : top (call_machine inner) = top (call_machine o)).
  { change (top_link (call_machine inner) (call_machine inner) = top_link (call_machine o) (call_machine o)).
    unfold top_link. rewrite TLS. exact Head. }
  pose proof (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Held)) as Saved.
  intros p r Path. destruct (Inner _ _ Path) as (High & Apart & List & Node & Parent).
  split; [exact High|]. split; [exact Apart|]. split; [exact List|].
  destruct Node as [Low|Node].
  - split; [left; lia|]. intro NZ. specialize (Parent NZ). lia.
  - pose proof (same_chain _ _ Top Old _ _ Node) as External. split; [now right|].
    assert (NZ : top (call_machine inner) <> 0) by (clear -Node; induction Node; assumption).
    unfold saved_origin in Node. rewrite (proj2 (Z.eqb_neq _ _) NZ) in Node.
    destruct (Links _ _ Node) as (_ & _ & _ & _ & Next).
    rewrite (proj1 (Saved _ _ External)), <- (proj1 (Old _ _ External)). exact Next.
Qed.

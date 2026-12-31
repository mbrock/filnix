(** The adapter pushes a return address before the private body starts.
    The body uses its own [[frame]] for local slots but still borrows
    the public caller's stack. A local write must respect both bounds. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Runtime Single Evidence Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64File
  Amd64Compiled Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectLayout SelectFragment
  SelectReturn SelectEntry SelectDriver SelectInstall SelectHomes SelectRetained Amd64Labels SelectInv SelectRuntime
  SelectRouting SelectVariadicStep SelectCopy PacketBodyCut OpenLocated SelectStack SelectSnapshotPacket.
From Backend Require PacketRoot ProviderRoot SelectFamilies SelectCall SelectMapActive SelectMapEntry
  SelectLocalStart Amd64EmitListing RootKind RootCut RootInstall History SelectBank PacketFacts ProviderReceipt
  SelectNamedTarget LocatedNeed LocatedLive LocatedReplay OpenReplay OpenIR SelectForwardWindow SelectSnapshotLines BufferEntry Ledger.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
From Backend Require PacketTransfer.
(** A local write cannot overwrite the adapter's saved return address. *)
Lemma frame w md os {rt} (a : addresses rt (output_lines os)) c inner s u :
  PacketRoot.adapter c = true -> RootKind.anchor w md os a c inner u -> within inner s ->
  ProviderRoot.root c inner /\ within (PacketTransfer.physical c) s /\
  forall v, local_bytes s u v -> RootKind.anchor w md os a c inner v.
Proof.
  unfold RootKind.anchor. intros Test. rewrite Test.
  intros (pl & b & resume & A & B & C & D & R & F & G & Loan & I & J & K & Lk & Keep) [Low Lim].
  assert (Root : ProviderRoot.root c inner) by exact (conj Test (conj (proj1 (proj2 R)) Loan)).
  split; [exact Root|]. split.
  - pose proof (ProviderRoot.below _ _ Root). destruct Root as (_ & (_ & _ & _ & _ & _ & Same & _) & _).
    change (within c s). split; [lia|congruence].
  - intros v Local. exists pl,b,resume. do 12 (split; [assumption|]).
    intros x Range. rewrite Local by (right;left;lia). now apply Keep.
Qed.

(** The prologue reaches an instruction in the current function before
    the body can suspend a caller or enter a new block. *)
Definition executing l := lc_callers l = [] /\
  match lf_at (lc_frame l) with Exec _ _ _ => True | _ => False end.
Definition restrict (P : function_call -> lconfig -> nat -> machine -> Prop) c l pc u :=
  executing l /\ P c l pc u.

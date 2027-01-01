(** The loader selects the width collision in the compiled file. Its
    offer identifies the return line without authorizing the call. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Syntax ExternalMachine.
From Backend Require Import SelectDriver SelectCrossEdge Amd64Compiled OutsideReplay TwoBase OutsideEvidenceControl.
From Backend Require LinkedSafety MixedStart IndirectStartup OutsideSelected OutsideDispatch
  TwoRows NextChoice FunctionImage Regs OutsideEvidence FastPair SelectRuntime.
Import ListNotations.

Definition image := LinkedSafety.Build_linked_image F.linked 0 (src collision) (ls collision)
  F.points 1 (fun _ => O) (fun _ => []) [].
Definition choices := LinkedSafety.Build_routing_choices image (fun _ => F.shared) []
  (fun _ _ => None) (fun _ _ => false) (fun _ => false).
Definition pending := MixedStart.pending image choices helpers (view F.linked) F.built IndirectStartup.calls.
Definition offers := MixedStart.offers image choices helpers (view F.linked) F.built IndirectStartup.calls TwoRows.abort.
Lemma same : IndirectStartup.selected stopping (view F.linked) [] pending = requests.
Proof. vm_compute. reflexivity. Qed.
Example supplied : offers F.shared [].
Proof.
  intros j item Member.
  change (In (j,item) (IndirectStartup.selected stopping (view F.linked) [] pending)) in Member.
  rewrite same in Member. exact (selected_offer j item Member).
Qed.

Lemma dispatch shared : offers shared [] -> exists item,
  requests = [(i,item)] /\ OutsideDispatch.checked_pc (stopping i) listing item = Some 44%nat /\
  FunctionImage.unique_line (NextChoice.image stopping (fun _ => None) (view F.linked)) where_at i 45 /\
  OutsideDispatch.grant (extra:=[]) stopping where_at (view F.linked) [] TwoRows.abort shared i F.linked listing item.
Proof.
  intro Offer. assert (Only : exists item, requests = [(i,item)]).
  { vm_compute. eexists. reflexivity. }
  destruct Only as [item Eq]. exists item. split; [exact Eq|].
  assert (Member : In (i,item) (IndirectStartup.selected stopping (view F.linked) [] pending)).
  { rewrite same,Eq. now left. }
  destruct (proj1 (OutsideSelected.selected stopping (view F.linked) [] pending i item) Member)
    as (os & Build & Here & On).
  assert (Listing : listing = os) by
    exact (f_equal (fun opt => match opt with Some lines => lines | None => [] end) Build).
  subst os.
  unfold pending,MixedStart.pending in On. apply Bool.andb_true_iff in On as [Ask No].
  apply Bool.negb_true_iff in No.
  pose proof (MixedStart.requested_service image choices helpers (view F.linked) F.built IndirectStartup.calls
    TwoRows.abort shared [] i listing item (fun Yes => False_rect _ (Bool.diff_false_true (eq_trans (eq_sym No) Yes)))
    Offer Build Here Ask) as Result.
  rewrite No in Result. destruct Result as (_ & _ & (q & At & Return) & Grant).
  pose proof (proj1 exact_only) as Check. unfold observed in Check. rewrite Eq in Check.
  change (OutsideDispatch.checked_pc (stopping i) listing item = Some q) in At.
  rewrite At in Check. apply Bool.andb_true_iff in Check as [PC _]. apply Nat.eqb_eq in PC. subst q.
  exact (conj At (conj Return Grant)).
Qed.

Example positive : exists item, requests = [(i,item)] /\
  OutsideDispatch.grant (extra:=[]) stopping where_at (view F.linked) [] TwoRows.abort F.shared i F.linked listing item.
Proof. destruct (dispatch _ supplied) as (item & Eq & _ & _ & Grant). exists item. exact (conj Eq Grant). Qed.

Example rejected : ~ offers (fun _ => Some (key true)) [].
Proof.
  intro Bad. destruct (dispatch _ Bad) as (item & Eq & _ & _ & Grant).
  let calls := eval vm_compute in requests in change (calls = [(i,item)]) in Eq.
  injection Eq as <-.
  assert (Row : match fn_blocks (caller collision) with
    | [b] => match b_insts b with
      | [_; RawCall d _ args] => OutsideEvidence.row (extra:=[]) stopping where_at (view F.linked) []
        TwoRows.abort (fun _ => Some (key true)) i 44 (fn_name close) 4096 135 d args
      | _ => False end
    | _ => False end).
  { refine (Grant (fn_name close) 4096 _ eq_refl).
    exists (F.E.Row (fn_name close) None [O] (F.E.Function 4096)). vm_compute. repeat split. }
  cbn [caller FastPair.send fn_blocks b_insts] in Row.
  destruct Row as (g & x & k & Service).
  specialize (Service SelectRuntime.empty_frame (mkCallSite (fn_name close) _ (fn_name close) _ [] JUnreachable) eq_refl eq_refl eq_refl).
  destruct Service as [(_ & Bind & Map & _) _]. vm_compute in Bind. injection Bind as _ <- <-.
  vm_compute in Map. discriminate.
Qed.

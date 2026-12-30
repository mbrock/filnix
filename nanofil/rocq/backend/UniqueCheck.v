(** When a call enters another file, its return address must identify
    the caller. We exclude both ways a linker can share that address:
    the caller could own the copy it kept or the one it discarded. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File SelectTerms SelectRuntime SelectImport SelectCrossEdge
  FunctionImage FileCuts.
From Backend Require LinkedIR.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Section Image.
Context {count : nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (units : Fin.t count -> nat) (relocate : Fin.t count -> string -> option Z)
  (V : @ImageViews.views count) (L : LinkedIR.links) (i : Fin.t count) (D : footprint) (c : function_call).
Let A := files i.
Let share p j q := folded files locate units relocate i p j q \/ folded files locate units relocate j q i p.

Lemma unshared p : placed files locate units relocate -> line_at (addr A) (address_of (addr A) p) = Some p ->
  (forall j q, ~ share p j q) -> unique_line files locate i p.
Proof.
  intros [_ Places] Here No. set (x := address_of (addr A) p) in *.
  assert (Own : locate x = Some (i,p)).
  { destruct (Places _ _ _ Here) as [Own|(j & q & _ & Other)]; [exact Own|].
    exfalso. apply (No j q). now left. }
  split; [exact Own|]. intros j Diff. fold A x. destruct (line_at (addr (files j)) x) as [q|] eqn:There; [|reflexivity].
  destruct (Places _ _ _ There) as [Same|(k & r & Same & Other)]; rewrite Own in Same.
  - congruence.
  - injection Same as Es Et. subst k r. exfalso. apply (No j q). now right.
Qed.

Lemma member_at name a body p l : weak_body files i name a body ->
  a <= p < a + List.length body -> nth_error (code A) p = Some l -> In l body.
Proof.
  intros (t & pre & post & n & _ & _ & _ & File & _ & Eq & _ & Tail) Range At.
  unfold A in At. rewrite File, <- (firstn_skipn n (EmitThunk.thunk_lines t)), Tail in At.
  rewrite nth_error_app2 in At by lia.
  assert (Len : List.length (firstn n (EmitThunk.thunk_lines t)) = n).
  { rewrite length_firstn, Nat.min_l; [reflexivity|].
    destruct (le_dec n (List.length (EmitThunk.thunk_lines t))); [assumption|].
    rewrite skipn_all2 in Tail by lia. destruct body; discriminate. }
  rewrite <- app_assoc, nth_error_app2, Len, <- app_assoc, nth_error_app1 in At by lia.
  eapply nth_error_In; eassumption.
Qed.

Lemma direct_out p l s j q : weak_structure files i -> built A -> share (S p) j q ->
  nth_error (code A) p = Some l -> helper_form l = ins0 "call" [plt s] ->
  exists x, relocate i s = Some x /\ locate x = None.
Proof.
  intros Shape Good Share At Call. destruct (direct_shape _ _ Call) as (args & ->).
  destruct Share as [(name & a & b & body & d & _ & _ & _ & W & _ & Eq & _ & R & _ & Plt & Args)|
                     (name & b & a & body & d & _ & _ & _ & _ & W & _ & Eq & R & _ & Plt & Args)];
    destruct (Shape Good name a body W) as (_ & _ & Together & _);
    pose proof (member_at name a body p _ W (proj2 (Together p _ _ At) ltac:(lia)) At) as Member;
    rewrite (Plt _ _ Member Call) in Member; specialize (Args _ _ _ Member); apply Forall_inv in Args.
  - destruct Args as (x & X & _ & Miss & _). now exists x.
  - destruct Args as (x & _ & X & Miss & _). now exists x.
Qed.

Lemma away p u l h j q v : step files locate relocate i p h l u = Some (next j q (Some (into i p u j q)),v) ->
  foreign files locate relocate i l u = Some (j,q) /\ S p < List.length (code A).
Proof.
  unfold step. destruct (foreign _ _ _ _ _ _) as [[k r]|] eqn:Away.
  - unfold enter_local. destruct (Nat.ltb _ _ && _)%bool eqn:Check; [|discriminate].
    intro Eq. split; [congruence|]. apply Bool.andb_true_iff in Check. now apply Nat.ltb_lt.
  - destruct (file_step _ _ _ _ _) as [[[n|why] t]|]; try discriminate.
    destruct why as [[x| |]| | | |]; try discriminate. destruct (locate x) as [[k r]|]; discriminate.
Qed.

Lemma named_or_indirect l u j q : foreign files locate relocate i l u = Some (j,q) ->
  (exists a, file_decode (code A) l = Some (Extra (Indirect a)) /\ locate (word_at u (effective_address a u)) = Some (j,q)) \/
  exists s x, helper_form l = ins0 "call" [plt s] /\ relocate i s = Some x /\ locate x = Some (j,q).
Proof.
  unfold foreign. destruct (destination _ _ _ _ _ _) as [[k r]|] eqn:Dst; [|discriminate].
  destruct (Fin.eq_dec i k) as [|Diff]; [discriminate|]. injection 1 as <- <-.
  assert (Found : forall x, lookup files locate i x = Some (k,r) -> locate x = Some (k,r)).
  { intro x. unfold lookup. destruct (line_at _ _); congruence. }
  unfold destination in Dst. fold A in Dst.
  assert (Direct : (match helper_form l with
     | Ins "call" None [OPlt (LSym s)] => match relocate i s with Some x => lookup files locate i x | None => None end
     | _ => None end) = Some (k,r) -> exists s x, helper_form l = ins0 "call" [plt s] /\
       relocate i s = Some x /\ locate x = Some (k,r)).
  { destruct (helper_form l) as [| |op suf args|]; try discriminate.
    repeat match goal with |- (match ?x with _ => _ end) = _ -> _ => destruct x eqn:?; try discriminate end.
    intro Look. apply Found in Look. unfold ins0,plt. eauto 8. }
  destruct (file_decode _ _) as [[| |e]|] eqn:Dec; try (right; now apply Direct).
  destruct e; try (right; now apply Direct).
  destruct (accessible _ _ _); [|discriminate]. left. eexists. split; [reflexivity|now apply Found].
Qed.

Theorem continuation_unique : weak_structure files i -> unique_continuation files locate units relocate V L i D c.
Proof.
  intros Shape Good Entry Link inv Direct Getter Thunk p u l h j q v Active At Step.
  destruct (away _ _ _ _ _ _ _ Step) as [Away Bound].
  destruct (named_or_indirect _ _ _ _ Away) as [(a & Dec & Here)|(s & x & Call & Rel & Here)].
  - destruct (Thunk _ _ _ _ _ _ Active At Dec Away) as [_ [(Eq & site & b & xs & m & F & thread & R & sig & Ask & _)|(_ & site & b & xs & m & F & thread & R & r & Ask & GetterAt & Def & _)]].
    2: { destruct Entry as (_ & Links & Start). destruct (Links D c Start) as ((_ & Packets & _) & _).
         destruct (Packets _ _ _ _ _ _ _ _ _ _ _ Ask GetterAt Def) as (t & _ & _ & Unique & _). exact Unique. }
    subst l. change (Some (Extra (Indirect (mkAddress RSI 0))) = Some (Extra (Indirect a))) in Dec.
    injection Dec as <-. unfold effective_address in Here. cbn [address_base address_displacement] in Here.
    rewrite Z.add_0_r, wrap_small in Here by apply get_reg_range.
    destruct Entry as (_ & Links & Start).
    destruct (Links D c Start) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Calls).
    destruct (Calls _ _ _ _ _ _ _ _ _ Ask) as [(t & r & _ & _ & _ & _ & _ & _ & _ & _ & Unique & _)|(_ & Miss & _)];
      [exact Unique|congruence].
  - apply unshared; [exact (proj1 Entry)| |].
    { destruct (direct_shape _ _ Call) as (args & ->). eapply Amd64File.returns_to; eassumption. }
    intros k r Share.
    destruct (direct_out _ _ _ _ _ Shape Good Share At Call) as (y & Y & Miss). congruence.
Qed.
End Image.

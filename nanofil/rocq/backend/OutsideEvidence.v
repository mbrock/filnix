(** The caller prepares arguments before dispatch. The loader owes a
    contract for the entry that the object selects. A compiled owner
    never obtains a library contract from this evidence. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectRuntime SelectCrossEdge ImageViews Amd64Machine.
From Backend Require NextChoice DirectManifest OutsideRow OutsideChoice OutsideService
  OutsideEntry Hit Provider Inventory OpenIR.
Local Open Scope Z_scope.

Section Evidence.
Context {count:nat} {extra:list Values.ptr} (raw:Fin.t count -> file)
  (locate:Z -> option (Fin.t count * nat)) (V : @views count) (providers:list (name * Fin.t count))
  (abort:string -> machine -> Provider.refusal -> Prop) (shared:Z -> option string) (i:Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let w := at_file V i.

(** The adapter keeps its old row, including the separate rule for free.
    A fast call must bind the exact key before asking for its service. *)
Definition adapter n b d args := exists g generic key, OutsideRow.lookup w n = Some g /\
  forall D, OutsideRow.row (OpenIR.E_roots extra) files locate i (active_world V i D) abort
    n b g generic key OutsideRow.Adapter (OutsideRow.object_tag w n) d args.

(** The caller supplies the PC of the final call in the fast send.
    The provider need not answer at other instructions. *)
Variable pc : nat.
Definition row n b tag d args :=
  match OutsideChoice.choose owner n tag (OutsideRow.object_tag w n) with
  | OutsideChoice.compiled _ => False
  | OutsideChoice.adapter => adapter n b d args
  | OutsideChoice.matching =>
      exists g x key, forall D s, site_name s = n -> site_result s = d -> site_args s = args ->
        OutsideChoice.selected owner files locate i (active_world V i D) shared s tag g x key /\
        forall how c l xs v, OutsideService.service (extra:=extra) files locate i (active_world V i D)
          shared how c l s xs g tag x key pc v
  end.

Definition outside T tag d args := forall n b, Inventory.outside T n b -> owner n = None -> row n b tag d args.

Lemma mismatch n b tag d args : owner n = None -> tag <> OutsideRow.object_tag w n ->
  (row n b tag d args <-> adapter n b d args).
Proof.
  intros Own Miss. unfold row,OutsideChoice.choose,OutsideRow.route.
  rewrite Own,(proj2 (Z.eqb_neq _ _) Miss). reflexivity.
Qed.

Lemma owned n b tag d args j : owner n = Some j -> ~ row n b tag d args.
Proof. intros Own. unfold row,OutsideChoice.choose. rewrite Own. easy. Qed.

Lemma hit n b tag d args : owner n = None -> tag = OutsideRow.object_tag w n -> row n b tag d args ->
  exists g x key, forall D s, site_name s = n -> site_result s = d -> site_args s = args ->
    is_free_name n = false /\ shared x = Some key /\
    OutsideChoice.selected owner files locate i (active_world V i D) shared s tag g x key /\
    forall how c l xs v, OutsideService.service (extra:=extra) files locate i (active_world V i D)
      shared how c l s xs g tag x key pc v.
Proof.
  intros Own Same. unfold row,OutsideChoice.choose,OutsideRow.route. rewrite Own,<- Same,Z.eqb_refl.
  intros (g & x & key & Fast). exists g,x,key. intros D s Name Res Args.
  specialize (Fast D s Name Res Args). pose proof Fast as ((_ & _ & Key & Good) & _).
  split; [rewrite <- Name; exact (Hit.not_free _ _ Good)|].
  split; [exact (proj1 (OutsideEntry.coherent _ _ _ _ _ _ Key))|exact Fast].
Qed.

(** A free call cannot use a named fast service. Its only possible
    row names the registered deallocation adapter and its signature. *)
Lemma deallocation s b tag :
  let n := site_name s in let d := site_result s in let args := site_args s in
  owner n = None -> row n b tag d args -> is_free_name n = true ->
  tag <> OutsideRow.object_tag w n /\
  n = free_name /\ exists generic, forall D, OutsideRow.row (OpenIR.E_roots extra) files locate i
    (active_world V i D) abort n b (free_signature n) generic OutsideRow.free_adapter OutsideRow.Adapter
      (OutsideRow.object_tag w n) d args.
Proof.
  intros n d args Own Row Free. destruct (Z.eqb_spec tag (OutsideRow.object_tag w n)) as [Same|Miss].
  - destruct (hit n b tag d args Own Same Row) as (g & x & key & Offer).
    destruct (Offer empty_frame s eq_refl eq_refl eq_refl) as (Ordinary & _). congruence.
  - split; [exact Miss|].
    destruct (proj1 (mismatch n b tag d args Own Miss) Row) as (g & generic & key & _ & Rows).
    pose proof (Rows empty_frame) as (_ & _ & _ & _ & _ & _ & Special & _).
    rewrite Free in Special. destruct Special as (Name & -> & ->). split; [exact Name|now exists generic].
Qed.
End Evidence.

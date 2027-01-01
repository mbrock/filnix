(** A program can call a [[getter]] that relocates a read-only table
    and also call a function through a pointer. One loader check has to
    accept the whole image, because a table getter that the ordinary
    getter test refuses would also make the ordinary image check fail.
    We run the image check with the wider getter test and with the
    memory that the loader describes after it has filled in the tables. *)
From Stdlib Require Import List Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics.
From Backend Require Import Amd64Word Amd64Machine SelectTerms SelectCrossEdge FunctionImage ImageViews
  Frozen Physical EntryPacket EntryBridge.
From Backend Require DirectManifest NextChoice Joint JointFamilies MixedCalls MixedStart Ownership Resolution
  Placement PacketManifest DirectEntry LinkedSafety ImageBuild ImageEnvironment Indirect IndirectStartup
  LocalStartup RemoteFixedSite PortableCrossing PortableStart CheckedStart DirectInventory
  ColdAlternative ColdMemory ColdScan ColdPlanScan ColdAgreement ColdShadow ColdStartup.

Section Start.
Context (image : LinkedSafety.linked_image) (choices : LinkedSafety.routing_choices image)
  (runtime : ImageEnvironment.helpers) (V : @views (LinkedSafety.size image))
  (start : Fin.t (LinkedSafety.size image)).
Context (data : list object) (hs : list handle) (s : store) (machine0 : machine)
  (label : String.string) (f : func) (n : Z) (a : oid).
Let v := set_bytes (byte_at s) machine0.
Let T := LinkedSafety.symbols image.
Let base := LinkedSafety.image_base image.
Let count := LinkedSafety.size image.
Let points := LinkedSafety.addresses image.
Let names := LinkedSafety.providers image choices.
Let marks := LinkedSafety.marks image choices.
Let library := LinkedSafety.library image choices.
Let locate := Ownership.locate count points base.
Let units i := LinkedSafety.link_unit image (Ownership.number count i).
Let relocate i := Resolution.resolve T (LinkedSafety.relocations image) (Ownership.number count i).
Variable ok : ImageBuild.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count = true.
Context (abort : Indirect.decoder) (shared : Z -> option String.string)
  (extra : list Values.ptr) (e : oid) (frames : list Frozen.frame) (gs : list Frozen.global).
Let raw := ImageBuild.files T base (LinkedSafety.modules image) (LinkedSafety.listings image)
  points count ok (LinkedSafety.choose image choices) runtime (fun _ _ => None).
Let files := NextChoice.image raw (DirectManifest.owner names) V.
Let ks := retained data frames gs hs.

(** The list of accepted getter names is the only routing choice that
    changes. The provider list, the library and the marks still come
    from the image. The wider list does not depend on the list that it
    replaces, so the loader can compute it before any other check. *)
Definition provide := ColdAlternative.provided files locate relocate V T data hs s frames gs.
Definition wider : LinkedSafety.routing_choices image := {|
  LinkedSafety.choose := LinkedSafety.choose image choices;
  LinkedSafety.providers := names;
  LinkedSafety.library := library;
  LinkedSafety.provide := provide;
  LinkedSafety.marks := marks |}.

(** The image check reads the logical contents of the tables, but it
    keeps the original machine bytes and the original retained objects.
    The [nested] flag chooses between the two existing dispatch checks. *)
Definition tests nested ps marker os functions sample :=
  PortableStart.check_by image wider runtime V start ok nested (ColdMemory.shadows data ps) hs
    (ColdMemory.payload s ps) v label f n a abort shared extra ks e frames gs marker os functions sample.

(** The loader uses the IR to find which tables each file requests.
    It checks those same rows against the packet that the caller sends,
    including the environment pointer that the first function never receives. *)
Definition isolated (ps : list ColdMemory.patch) :=
  forallb (fun r => ColdScan.isolated raw V names data start (sent n a e) (fst r) (List.length (snd r))) ps.
Definition prepare nested marker os functions sample :=
  match ColdPlanScan.inventory raw locate relocate V names T data hs s frames gs with
  | Some ps => if isolated ps && ColdMemory.check data hs s ps && tests nested ps marker os functions sample
               then Some ps else None
  | None => None end.

(** Once the linker has placed the files, requests for the same table
    agree. If the old [[shadow]] words fit their tables, the loader need
    only establish isolation and the remaining image checks. We keep
    the memory comparison for inputs that lack this bound. *)
Theorem placed :
  Placement.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count
    (LinkedSafety.link_unit image) (Resolution.resolve T (LinkedSafety.relocations image)) (LinkedSafety.spans image) = true ->
  exists ps, ColdPlanScan.inventory raw locate relocate V names T data hs s frames gs = Some ps /\
    (ColdShadow.bounded data ps -> forall nested marker os functions sample,
      prepare nested marker os functions sample = Some ps <->
      isolated ps = true /\ tests nested ps marker os functions sample = true).
Proof.
  intro Place.
  destruct (ColdAgreement.from_build _ _ _ _ _ _ ok (LinkedSafety.choose image choices) runtime
    (fun _ _ => None) _ _ _ V names data hs s frames gs Place) as [ps Rows].
  exists ps. split; [exact Rows|]. intros Bound nested marker os functions sample.
  unfold prepare. fold raw locate relocate in Rows. rewrite Rows.
  destruct (isolated ps) eqn:Alone; [|split; [discriminate|intros [H _]; discriminate]].
  rewrite (ColdPlanScan.inventory_exact raw locate relocate V names T data hs s frames gs
    (ColdPlanScan.from_build _ _ _ _ _ _ ok (LinkedSafety.choose image choices) runtime (fun _ _ => None))) in Rows.
  assert (Scan : ColdScan.check raw locate relocate V names T data hs s frames gs start (sent n a e) = true).
  { unfold ColdScan.check. rewrite Rows. exact Alone. }
  rewrite (ColdShadow.from_scan raw _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Scan Bound).
  destruct (tests _ _ _ _ _ _); simpl; intuition discriminate.
Qed.

Let request := @IndirectStartup.calls count.
Let ptr := PortableStart.pointer raw V names marks.
Let read := RemoteFixedSite.loaded raw V names T request ptr v.
Let arms := MixedCalls.arms raw units relocate V names ptr abort.

(** The startup check for relocated tables never reads the list of
    accepted getter names. We can therefore state its entry test with
    the wider list, which is the list that the image check uses. *)
Lemma startup marker os functions sample :
  ColdStartup.prepare image choices runtime V start data hs s machine0 label f n a ok extra e frames gs marker os functions sample =
  match ColdScan.inventory raw locate relocate V names T data hs s frames gs with
  | Some ps => if isolated ps && (ColdMemory.check data hs s ps && DirectInventory.check (at_file V start) (program (files start)) v &&
      CheckedStart.tests image wider runtime V start (ColdMemory.shadows data ps) hs (ColdMemory.payload s ps) v
        label f n a ok extra ks e frames gs marker os functions sample) then Some ps else None
  | None => None end.
Proof.
  unfold ColdStartup.prepare,ColdStartup.scan,ColdScan.check.
  unfold raw,locate,relocate,names,points,count,base,T.
  match goal with |- (match ?rows with _ => _ end) = _ => destruct rows; reflexivity end.
Qed.

(** The combined check says exactly what its parts say. Each part is a
    boolean test, so this result assumes nothing about the runtime. The
    first part is the startup check that already supplies the admission
    of the first call and the history of the tables. *)
Theorem exact nested marker os functions sample ps :
  prepare nested marker os functions sample = Some ps <->
  ColdStartup.prepare image choices runtime V start data hs s machine0 label f n a ok extra e frames gs
    marker os functions sample = Some ps /\
  Resolution.check T base (LinkedSafety.listings image) points count (LinkedSafety.link_unit image)
    (LinkedSafety.relocations image) (LinkedSafety.choose image choices) = true /\
  Placement.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count
    (LinkedSafety.link_unit image) (Resolution.resolve T (LinkedSafety.relocations image)) (LinkedSafety.spans image) = true /\
  PacketManifest.providers_ok raw units V names locate relocate = true /\
  forallb (fun i => DirectEntry.check V (ColdStartup.first data hs s machine0 label f n a ps) i (program (files i)))
    (Ownership.enumerate count) = true /\
  Joint.checked_with raw units V names locate relocate library provide marks
    (JointFamilies.dyn arms) (JointFamilies.local arms) = true /\
  PortableStart.valid raw locate V names marks T shared v = true /\
  (if nested then PortableCrossing.loader raw locate units relocate V names library read ptr &&
       PortableStart.listings raw locate units relocate V names library marks read
   else RemoteFixedSite.loader raw locate V names T request ptr v) = true /\
  LocalStartup.check raw units relocate V names v = true /\
  IndirectStartup.check raw V names T request v = true.
Proof.
  rewrite startup. unfold prepare.
  rewrite (ColdPlanScan.inventory_exact raw locate relocate V names T data hs s frames gs
    (ColdPlanScan.from_build _ _ _ _ _ _ ok (LinkedSafety.choose image choices) runtime (fun _ _ => None))).
  destruct (ColdScan.inventory raw locate relocate V names T data hs s frames gs) as [rows|];
    [|split; [discriminate|intros [No _]; discriminate]].
  split.
  - destruct (isolated rows && ColdMemory.check data hs s rows && tests nested rows marker os functions sample) eqn:Pass; [|discriminate].
    intro Eq. injection Eq as Eq. subst rows. rewrite !andb_true_iff in Pass. destruct Pass as [[Packet Memory] Tests].
    unfold tests,PortableStart.check_by,MixedStart.check_by in Tests. rewrite !andb_true_iff in Tests.
    destruct Tests as [[[[[[[[Resolve Place] Providers] Inventory] [Valid Dispatch]] JointCheck] LocalTest] Objects] Checked].
    pose proof (proj1 (forallb_forall _ _) Inventory start (Ownership.full _ start)) as Row.
    pose proof (proj1 (proj1 (andb_true_iff _ _) Row)) as Direct.
    split; [|exact (conj Resolve (conj Place (conj Providers (conj Inventory (conj JointCheck
      (conj Valid (conj Dispatch (conj LocalTest Objects))))))))].
    match goal with |- (if ?b then _ else _) = _ => assert (b = true) as ->; [|reflexivity] end.
    rewrite !andb_true_iff. exact (conj Packet (conj (conj Memory Direct) Checked)).
  - intros (Start & Resolve & Place & Providers & Inventory & JointCheck & Valid & Dispatch & LocalTest & Objects).
    match type of Start with (if ?b then _ else _) = _ => destruct b eqn:Pass; [|discriminate] end.
    injection Start as Eq. subst rows. rewrite !andb_true_iff in Pass. destruct Pass as [Packet [[Memory _] Checked]].
    match goal with |- (if ?b then _ else _) = _ => assert (b = true) as ->; [|reflexivity] end.
    rewrite !andb_true_iff. split; [exact (conj Packet Memory)|].
    unfold tests,PortableStart.check_by,MixedStart.check_by. rewrite !andb_true_iff.
    exact (conj (conj (conj (conj (conj (conj (conj (conj Resolve Place) Providers) Inventory)
      (conj Valid Dispatch)) JointCheck) LocalTest) Objects) Checked).
Qed.

(** A proof about the running image starts from a successful check and
    needs only this direction. *)
Definition parts nested marker os functions sample ps := proj1 (exact nested marker os functions sample ps).
End Start.

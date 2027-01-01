(** An indirect call can reach a library entry or a variadic function
    in another file. Startup checks both routes against the same loaded
    words. The runtime must still preserve those words, supply the
    library services and rule out unnamed targets. *)
From Stdlib Require Import List ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values.
From Backend Require Import Regs Amd64Compiled Amd64Machine SelectCrossEdge ImageViews SelectDriver FunctionImage.
From Backend Require CallerTag DirectManifest ImageBuild ImageEnvironment Indirect IndirectStartup
  LinkedSafety MixedStart NextChoice OutsideCheck Ownership PointerLocal RemoteFixedSite Sites
  Joint JointFamilies LocalRule MarkCall MarkRoute MixedCalls SiteMarks LibraryOffer.

Section Calls.
Context {count:nat} (raw:Fin.t count -> file) (locate:Z -> option (Fin.t count * nat))
  (V : @views count) (providers:list (name * Fin.t count)) (marks:Fin.t count -> bool)
  (T:ImageEnvironment.table) (shared:Z -> option String.string) (v:machine).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let request := @IndirectStartup.calls count.

(** The routing proof needs the edges even before it identifies the
    listing. A missing edge must also fail the scan of requested calls. *)
Definition pointer i os x := request i os x && forallb (Sites.edge_ok raw V providers marks i) providers.

(** A call by name never decodes as a pointer dispatch. A call through
    a pointer can reach only a provider that passed the edge check. *)
Section Routing.
Context (units:Fin.t count -> nat) (relocate:Fin.t count -> String.string -> option Z)
  (library:Fin.t count -> LibraryOffer.manifest) (provide:Fin.t count -> name -> bool)
  (abort:Indirect.decoder).
Let arms := MixedCalls.arms raw units relocate V providers pointer abort.
Lemma checked_calls : Joint.checked_with raw units V providers locate relocate library provide marks
    (JointFamilies.dyn arms) (JointFamilies.local arms) = true ->
  JointFamilies.checked_calls arms raw locate units relocate V providers library provide marks.
Proof.
  intro Checked. split; [exact Checked|]. intros i os n d args a idx p f pl rc ord eb off Act Miss.
  unfold JointFamilies.dyn. apply orb_false_iff. split; [eapply LocalRule.missing; eassumption|].
  cbn [arms MixedCalls.arms JointFamilies.ptr]. unfold pointer,request,IndirectStartup.calls.
  inversion Act; subst; cbn [SelectDriver.action]; unfold MarkCall.invokes; destruct r; reflexivity.
Qed.
Lemma routed : (forall i, built (files i)) -> MarkRoute.routed raw V providers marks (JointFamilies.dyn arms).
Proof.
  intro Good. apply MarkRoute.combine.
  - exact (LocalRule.routed raw units relocate V providers marks Good).
  - intros i os n op a idx p f pl rc ord eb off k Act Hit Own Absent.
    apply andb_true_iff in Hit as [_ Edges]. exact (SiteMarks.edges raw V providers marks i Edges n k Own Absent).
Qed.
End Routing.

Let read := RemoteFixedSite.loaded raw V providers T request pointer v.
Definition caller i := OutsideCheck.check raw locate V providers marks T shared i
  (CallerTag.mixed raw locate V providers marks read i).

Definition valid := forallb (fun i => let md := program (files i) in
  match force_pieces (module_code_allocated md) with
  | Some os => forallb (fun x => if request i os x then caller i os x else true) (items md)
  | None => false end) (Ownership.enumerate count).

(** The local branch uses the same object headers that the remote
    reader uses. The loader checks those headers for every request. *)
Theorem supply i os x : valid = true -> IndirectStartup.check raw V providers T request v = true ->
  IndirectStartup.preserved raw V providers T request v ->
  force_pieces (module_code_allocated (program (files i))) = Some os ->
  In x (items (program (files i))) -> pointer i os x = true ->
  caller i os x = true /\ PointerLocal.loaded raw V providers T i x.
Proof.
  intros Pass Words Keep Build Member On. apply andb_true_iff in On as [Ask _].
  split.
  - unfold valid in Pass. apply forallb_forall with (x:=i) in Pass; [|apply Ownership.full].
    cbn beta zeta in Pass. rewrite Build in Pass.
    apply forallb_forall with (x:=x) in Pass; [|exact Member]. now rewrite Ask in Pass.
  - exact (IndirectStartup.local_words raw V providers T request v Words Keep i os x Build Member Ask).
Qed.
End Calls.

(** The provider scan checks the extra body words that a remote
    adapter can load. Both scans must pass before the joint file check. *)
Section Start.
Context (image:LinkedSafety.linked_image) (choices:LinkedSafety.routing_choices image)
  (runtime:ImageEnvironment.helpers) (V : @views (LinkedSafety.size image))
  (start:Fin.t (LinkedSafety.size image)).
Let T := LinkedSafety.symbols image.
Let count := LinkedSafety.size image.
Let base := LinkedSafety.image_base image.
Let points := LinkedSafety.addresses image.
Let names := LinkedSafety.providers image choices.
Let marks := LinkedSafety.marks image choices.
Let locate := Ownership.locate count points base.
Variable ok : ImageBuild.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count = true.
Let raw := ImageBuild.files T base (LinkedSafety.modules image) (LinkedSafety.listings image)
  points count ok (LinkedSafety.choose image choices) runtime (fun _ _ => None).
Let ptr := pointer raw V names marks.
Let request := @IndirectStartup.calls count.
Definition check data hs storage v label f n a (abort:Indirect.decoder) shared :=
  MixedStart.check_by image choices runtime V start data hs storage v label f n a ok request abort ptr
    (valid raw locate V names marks T shared v && RemoteFixedSite.loader raw locate V names T request ptr v).
End Start.

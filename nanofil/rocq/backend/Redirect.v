(** The linker can send a direct call past its local [[thunk]] to a
    registered library function. We check both the destination address
    and the service the machine will invoke there.
    No top theorem uses this route yet. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop Amd64File SelectCrossEdge FunctionImage
  SelectDriver SelectFamilies ImageViews LibraryMixed.
From Backend Require ImageBinding ImageLibrary DirectManifest SelectOutsideForm LibraryChoice LibraryOffer
  DirectSelect DirectFrame SelectScope ImageLocalBindings ImageRedirect PacketChoice SelectInvoke NextChoice.
Import ListNotations.
Local Open Scope string_scope.
Section Check.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable i : id.
Definition redirected target dst service :=
  match relocate i target, outside_call files locate relocate i (ins0 "call" [sym target]) with
  | Some x, Some k => Z.eqb x dst && String.eqb k service
  | _,_ => false end.
Lemma actual target dst service : image_linked files locate units relocate ->
  redirected target dst service = true ->
  bound_outside files locate units relocate i target dst /\
  external_at (addr (files i)) dst = Some service /\
  outside_call files locate relocate i (ins0 "call" [sym target]) = Some service /\
  forall u, foreign files locate relocate i (ins0 "call" [sym target]) u = None.
Proof.
  intros Link. unfold redirected. destruct (relocate i target) as [x|] eqn:Rel; [|discriminate].
  destruct (outside_call _ _ _ _ _) as [k|] eqn:Call; [|discriminate].
  rewrite andb_true_iff,Z.eqb_eq,String.eqb_eq. intros [-> ->].
  destruct (ImageBinding.agree _ _ _ _ _ _ _ Link Call) as [y Bound].
  pose proof Bound as (p & s & _ & _ & Y & _). rewrite Rel in Y. injection Y as <-.
  destruct (ImageBinding.reroutes _ _ _ _ _ _ _ Bound) as (label & H & Key).
  rewrite Call in H. injection H as <-. split; [exact Bound|]. split; [exact (proj1 Key)|].
  split; [reflexivity|]. intro u. now apply (ImageBinding.missed files locate units relocate i target dst).
Qed.
End Check.
Lemma monotone a b md s : (forall x, a md x = true -> b md x = true) ->
  SelectScope.all_on a md s = true -> SelectScope.all_on b md s = true.
Proof.
  unfold SelectScope.all_on. intro Imp. generalize (Abi.module_symbols md). intros sy.
  generalize 0%nat. generalize md at 2 4. intros xs.
  induction xs as [|it xs IH]; intro j; [auto|].
  cbn [numbered]. destruct (SelectScope.includes s it); cbn [app forallb]; [|apply IH].
  rewrite !andb_true_iff. intros [H T]. split; [|now apply IH].
  destruct (items_of sy j it) as [ls|]; [|discriminate].
  rewrite forallb_forall in H |- *. intros x X. now apply Imp,H.
Qed.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable i : id.
Let files := DirectManifest.image raw V providers.
Let md := program (files i).
Definition additional n sig d args :=
  match DirectManifest.owner providers n,library i n,Abi.call_signature d args with
  | None,Some r,Some tag => Z.eqb sig (signature r) && Z.eqb tag sig && abi r d args &&
    exact_entry raw V providers i n r && ImageLibrary.external_fast files locate i (at_file V i) n sig &&
    redirected files locate relocate i (SelectOutsideForm.target n sig) (destination r) (key n r)
  | _,_,_ => false end.
Definition extra x := match ImageRedirect.request x with
  | Some (n,sig,d,args) => additional n sig d args
  | None => false end.
Definition wider (packet:bool) x := (if packet then PacketChoice.route raw locate units relocate V providers library i x
  else LibraryChoice.check raw locate units relocate V providers library i x) || extra x.
Let enabled := LibraryChoice.enabled raw locate relocate V providers library i.
Definition check_file (packet:bool) provide s os :=
  let nested := if packet then SelectInvoke.no_local_objects else DirectSelect.nested in
  let t := fun f => s f && nested f in
  ((DirectFrame.flat md s && SelectScope.all_on (family_with true false) md s &&
    SelectScope.all_on (DirectSelect.selected_by enabled provide os) md s) ||
   (forallb (SelectScope.includes (fun f => negb (s f) || nested f)) md &&
    SelectScope.closed_calls md t && ImageLocalBindings.checked md (code (files i)) t &&
    SelectScope.all_on (family_with true false) md t && SelectScope.all_on (DirectSelect.mixed_by enabled provide os) md t)) &&
  SelectScope.all_on (fun prog x => negb (fam_outside prog x) || wider packet x) md s.
Lemma keep provide s os : LibraryChoice.checks_with raw locate units relocate V providers library i provide s os = true ->
  check_file false provide s os = true.
Proof.
  unfold LibraryChoice.checks_with,check_file. rewrite !andb_true_iff. intros [Body Routes]. split; [exact Body|].
  eapply monotone; [|exact Routes]. intros x H. unfold wider. cbn beta iota.
  now rewrite orb_assoc,H.
Qed.
End Image.

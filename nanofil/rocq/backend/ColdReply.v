(** A runtime call can return through a [[thunk]] or replace a direct
    call to a weak symbol. In either case the same returned memory must
    satisfy the caller's delivery contract and preserve the atomic map
    of tables the helper cannot reach. A stopped helper has no reply. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Gimso SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews LibraryMixed.
From Backend Require DirectManifest NextChoice Joint JointFamilies SelectSignatures BufferedOrigin
  LibraryChoice LibraryOffer DeliveryDesign ColdProduce ImageRedirect ImageBinding SelectOutsideForm.
Import ListNotations.
Local Open Scope Z_scope.
Section Replies.
Context {extra : list Values.ptr}.
Definition receive w ge site xs m F D inner k v := exists o t,
  LibraryOffer.delivery F (rebind w D) inner k v o t /\ ColdProduce.leaf extra ge site xs m o t.

Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable marks : id -> bool.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.
Let grant := SelectSignatures.grant (extra:=extra) raw locate units relocate V providers library marks i D c how.

Definition reply kind x := forall site b xs m k v F thread childD y,
  let inner := invoke b xs m v k in
  grant x kind site ->
  DeliveryDesign.entry w (addr A) (env A) (LibraryChoice.named library i (site_name site)) (program A) c how site b xs m k v F ->
  registered_at w thread inner F childD -> call_helper (rt A) (symbol_name b) v = Some y ->
  receive w (env A) site xs m F childD inner k y.

(** The loader reroutes the direct call to the service in the binding.
    The original grant accounts for a stop. On success the machine step
    identifies the reply whose memory the caller can use. *)
Theorem redirect x site sig p u b xs m F thread childD :
  let n := site_name site in let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  let line := ins0 "call" [sym (SelectOutsideForm.target n sig)] in
  JointFamilies.Redirect (extra:=extra) raw locate units relocate V providers library marks ->
  image_linked files locate units relocate -> reply Joint.redirect x ->
  Joint.choose_route raw units V providers locate relocate library marks i x = Joint.redirect ->
  Joint.grant_roots (extra:=extra) raw units V providers locate relocate library marks i D c how x ->
  ImageRedirect.request x = Some (n,sig,site_result site,site_args site) ->
  DeliveryDesign.entry w (addr A) (env A) (LibraryChoice.named library i n) (program A) c how site b xs m k u F ->
  registered_at w thread child F childD -> nth_error (code A) p = Some line ->
  (S p < List.length (code A))%nat -> get_reg S64 RSI u = 0 ->
  DeliveryDesign.local_answer files locate relocate i p line u (receive w (env A) site xs m F childD child k).
Proof.
  intros n k child line Runtime Linked Reply Route Grant Request Entry Reg At Size Zero.
  destruct (Runtime i D c how x n sig _ _ Route Grant Request Linked) as (r & Spec & Tag & _ & _ & Bound & Answer).
  destruct (Answer p u site b xs m F thread childD eq_refl Entry Reg At Size Zero) as (service & Foreign & Outside & Step).
  exists service. split; [exact Foreign|]. split; [exact Outside|]. intros h.
  destruct (Step h) as [(y & Go & _)|Stop]; [|now right]. left. exists y. split; [exact Go|].
  refine (Reply site b xs m k u F thread childD y (conj Route (conj Grant (ex_intro _ sig Request))) Entry Reg _).
  destruct Entry as [(s & Found & _ & Key & _ & _ & _ & Ext & [_ (key' & Seen & Plain & Other & _)] & _) _].
  unfold LibraryChoice.named in Found. rewrite term_eqb_refl,Spec in Found. injection Found as <-.
  rewrite Ext in Seen. injection Seen as <-.
  destruct (ImageBinding.reroutes _ _ _ _ _ _ _ Bound) as (z & Target & Address & Native).
  change (external_at (addr A) (destination r) = Some z) in Address.
  rewrite Ext in Address. injection Address as <-.
  change (outside_call files locate relocate i line = Some (key n r)) in Target.
  change (file_step (addr A) h p (routed_line files locate relocate i line) u = Some (Amd64File.Go (S p),y)) in Go.
  fold n in Plain,Key. unfold routed_line in Go. rewrite Target,external_plt,Plain in Go
    by (try exact Other; try exact Native; exact (proj2 (@external_linked _ _ (addr (files i)) _ _ Ext))).
  rewrite Key. unfold helper_result,without_return,runtime_stop in Go.
  destruct (call_helper _ _ _) as [v|]; [congruence|].
  destruct (helper_stop _ _ _); [discriminate|]. destruct (helper_resume _ _ _); discriminate.
Qed.
End Replies.

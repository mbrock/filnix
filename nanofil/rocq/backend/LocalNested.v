(** A compiled call can suspend a frame that owns live stack objects.
    We follow the objects through the actual linked IR execution, including
    calls to other compiled functions and to registered helpers. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Identity ExternalCalls ExternalMachine.
From Backend Require Import SelectFootprint OpenIR LinkedIR LocatedMemory LocatedResult InitialCaps SelectTerms SelectCrossEdge.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained SelectLibraryLocals LocatedBindings Marked ImageExtended.
Import ListNotations.
Local Open Scope Z_scope.

(** The source argument imposes no extra mark on an object identity. *)
Definition clear (_:oid) (_:bool) := True.
(** A pointer in an ordinary word must still name a permitted region. *)
Definition clean := Marked.clean clear.
(** A single result and a tuple both supply words to the caller. *)
Definition returned_words (o:outcome) := match o with Ret x => [x] | Rets xs | RetData xs => xs | _ => [] end.
(** The callee cannot claim any object that was on the stack at entry. *)
Definition hidden := plain (fun _:oid => False).
(** Each older object keeps its region, exclusive bytes and shadow slots. *)
Definition intact := SelectRetained.keeps_rows hidden.
(** Protecting every older object covers any list of suspended calls. *)
Lemma scoped m t : intact m t -> forall cs, SelectLibraryLocals.scoped cs m t.
Proof. intros H cs. apply SelectLibraryLocals.scope_rows with (K:=hidden); [unfold hidden; tauto|auto]. Qed.
(** A library helper can grow memory, but its writes cannot reach a suspended local. *)
Lemma helpers ge site xs m o t : sources_ok ge xs m -> E_safe ge site xs m o t -> intact m t.
Proof.
  intros Good Effect b n _ At Own.
  destruct (library_rows ge site xs m o t Effect) as [[Keep _] _].
  assert (After : object_region b (m_regions t) = Some (mkRegion b (Values.addr b+n) Stack Live)).
  { apply Keep; [exact At|left; discriminate]. }
  split.
  - exact After.
  - intros i I. split; [|exact (library_local _ _ _ _ _ _ _ _ _ Good At eq_refl eq_refl (Own i I) Effect)].
    destruct Effect as (born & u & src & wr & rel & ys & Grow & _ & _ & (_ & Rows & _) & _).
    destruct (SelectLocalFrame.grow_other _ _ _ _ _ _ Grow At eq_refl eq_refl (Own i I)) as (Still & Ex & _).
    split.
    + exists b,(mkRegion b (Values.addr b+n) Stack Live). split; [exact After|cbn; lia].
    + intros d r F Range. destruct (Rows _ _ F) as (s & Was & [->|(_ & _ & _ & ->)]).
      * exact (proj2 Ex _ _ Was Range).
      * cbn [r_end] in Range. lia.
Qed.
Section Image.
Context {count:nat} (files:Fin.t count -> file) (L:links).
(** Each link must identify a validated body and the file that supplies its globals. *)
Definition targets := forall ge n dst f, L ge n = Some (dst,f) ->
  (exists j, dst = env (files j)) /\ valid (ge_module dst) = Some true /\ In (IFunc f) (ge_module dst) /\
  ge_free dst = free_res /\ canonical_environment dst.
(** The caller checks the arguments against the site and accounts for every file's globals. *)
Definition input ge s xs m := canonical_memory m /\ freed_empty (m_regions m) /\ ImageExtended.identities files m /\
  sources_ok ge xs m /\ Forall2 form (map arg_class (site_args s)) xs /\ LocatedBindings.ordinary (site_result s).
(** The returned words and the protected objects must agree on one memory after cleanup. *)
Definition answer ge s m o t := canonical_memory t /\ LinkedRows.book m t [] /\ ImageExtended.identities files t /\
  sources_ok ge (returned_words o) t /\ intact m t /\
  ((exists ys, result_packet (site_result s) o ys) \/
   exists ys, o = words_outcome ys /\ (site_result s = CVoid \/ Forall2 LocatedBindings.accepts (result_words (site_result s)) ys)).
(** We ask for preservation only on calls that satisfy the typed input conditions. *)
Definition protects (E:OpenIR.effect) := forall ge s xs m o t, E ge s xs m o t -> input ge s xs m -> answer ge s m o t.
(** Global identities survive a change that retains existing regions and their kinds. *)
Lemma retained m t : persists m t -> ImageExtended.identities files m -> ImageExtended.identities files t.
Proof. intros P G j p H. exact (InitialStep.transport _ _ _ _ P (G j p H)). Qed.
(** At depth zero every successful call uses the library contract. *)
Lemma leaf : protects E_safe.
Proof.
  intros ge s xs m o t Eff (Bytes & Empty & G & Src & _).
  destruct (LinkedRows.leaves _ _ _ _ _ _ Eff Bytes Empty) as [M B].
  destruct (InitialStep.safe_keeps _ _ _ _ _ _ Eff Src) as (P & ys & Packet & After).
  split; [exact M|]. split; [exact B|]. split; [exact (retained _ _ P G)|]. split.
  - assert (returned_words o = ys) as -> by (clear -Packet; destruct (site_result s),o; cbn in Packet |- *; intuition congruence). exact After.
  - split; [exact (helpers _ _ _ _ _ _ Src Eff)|left; now exists ys].
Qed.
(** The body proof may use preservation for each call that the callee makes. *)
Definition body_case := forall E, protects E -> forall ge s xs m o t dst f,
  L ge (site_name s) = Some (dst,f) -> fn_name f = site_name s -> find_fn dst (site_name s) = Some (Defined f) ->
  crossing E dst f s xs m o t -> input ge s xs m -> answer ge s m o t.
(** Each compiled crossing consumes one level of the depth bound. *)
Theorem nested_by : body_case -> forall n, protects (E_n L n).
Proof.
  intros Body n. induction n; intros ge s xs m o t Eff H.
  - exact (leaf _ _ _ _ _ _ (proj2 Eff) H).
  - change (extend L (E_n L n) ge s xs m o t) in Eff. unfold extend,extend_roots in Eff.
    destruct (L ge (site_name s)) as [[dst f]|] eqn:F; [|exact (leaf _ _ _ _ _ _ Eff H)].
    destruct Eff as (Name & Found & Path). exact (Body _ IHn _ _ _ _ _ _ _ _ F Name Found Path H).
Qed.
(** The linked execution supplies its own finite depth witness. *)
Theorem linked_by : body_case -> protects (E_link L).
Proof. intros Body ge s xs m o t [n H]. exact (nested_by Body n _ _ _ _ _ _ H). Qed.
End Image.

From Nanofil Require Import Steps.
From Backend Require Import FunctionImage Gimso.
From Backend Require NextChoice.

(** A lookup in the provider table already identifies a compiled file.
    Its build proof supplies the body and its environment. *)
Lemma next_targets {count : nat} (files : Fin.t count -> file) (owner : name -> option (Fin.t count)) :
  (forall j, built (files j)) -> (forall j, ge_free (env (files j)) = free_res) ->
  targets files (NextChoice.links files owner).
Proof.
  intros Built Free ge n dst f Hit. unfold NextChoice.links in Hit.
  destruct (find_fn ge n); [discriminate|]. destruct (owner n) as [j|]; [|discriminate].
  destruct (find_fn (env (files j)) n) as [[g|]|] eqn:Found; try discriminate. injection Hit as <- <-.
  destruct (Built j) as (Valid & _ & _ & Env). pose proof (environment_base _ _ _ Env) as [Module Canon].
  split; [now exists j|]. split; [rewrite Module; exact Valid|]. split; [exact (find_fn_in _ _ _ Found)|].
  exact (conj (Free j) Canon).
Qed.

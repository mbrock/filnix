(** Before the processor leaves the file, the caller records which
    results it can accept. It needs no prediction about whether the
    callee returns. A getter supplies an address instead of an IR
    result, so it has a separate rule. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEntry SelectCrossEdge FunctionImage FileCuts.
From Backend Require SelectRun SelectRouting SelectExternal LinkedIR Abi SelectOutsideForm OpenIR.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Policy.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable unit_of : id -> nat.
Variable relocate : id -> string -> option Z.
Variable w : world.
Variable L : LinkedIR.links.
Variable i : id.
Let A := files i.

Definition prefix c p u := exists log, reaches files locate relocate i c log i p u /\ depth log O.
Definition leaves l u := match foreign files locate relocate i l u, outside_call files locate relocate i l with
  | None, None => false
  | _, _ => true end.

Definition delivery p u site b xs m F D' v :=
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in let E := LinkedIR.E_link L in
  exists o t, delivered_open_with E F (rebind w D') (environment b) child k v o t /\
    LinkedIR.accepted E (env A) site xs m o t.

Inductive offer (c : function_call) (p : nat) (u : machine) : line -> (machine -> Prop) -> Prop :=
| public_call name j q site b xs m F thread D' :
    overrides files unit_of i name j q -> direct_ask w A c site b xs m p u F thread D' name ->
    offer c p u (ins0 "call" [sym name]) (delivery p u site b xs m F D')
| outside_entry name x site b xs m F thread D' :
    bound_outside files locate unit_of relocate i name x ->
    direct_ask w A c site b xs m p u F thread D' name ->
    SelectImport.entry_for (addr A) x (symbol_name b) ->
    SelectCrossEdge.answer (LinkedIR.E_link L) w A site b xs m p u F D' ->
    offer c p u (ins0 "call" [sym name]) (delivery p u site b xs m F D')
| getter_call l n j q m receive :
    local_call (code A) l = None -> helper_form l = ins0 "call" [plt (getter_symbol (name_text n))] ->
    foreign files locate relocate i l u = Some (j,q) -> getter_route files locate i j q n ->
    stack u mod 16 = 0 -> limit u = limit (call_machine c) ->
    limit u - stack_slack <= stack u - 8 -> stack u <= stack (call_machine c) ->
    represents_memory w u m ->
    getter_request files w c i j n l u receive -> offer c p u l receive
| fast_call site b xs m F thread D' sig :
    ask w A c site b xs m p u F thread D' ->
    (exists d, OpenIR.open_ir_reaches (LinkedIR.E_link L) (env A) c d /\ c_mem d = m) ->
    Abi.call_signature (site_result site) (site_args site) = Some sig ->
    nth_error (code A) (S p) = Some (ins0 "jmp" [sym (SelectOutsideForm.out (site_name site) sig)]) ->
    offer c p u fast_line (delivery p u site b xs m F D')
| generic_call site b xs m F thread D' j q r :
    let k := address_of (addr A) (S p) in
    SelectLibrary.generic_ask w (program A) (addr A) (table A) c site b xs m p u F thread D' ->
    (exists d, OpenIR.open_ir_reaches (LinkedIR.E_link L) (env A) c d /\ c_mem d = m) ->
    getter_route files locate i j r (site_name site) -> defines_packet (files j) site ->
    foreign files locate relocate i SelectIndirectLink.generic_line u = Some (j,q) ->
    offer c p u SelectIndirectLink.generic_line
      (generic_receives L A (files j) w D' F (invoke b xs m u k) k site xs m).

Definition policy := SelectRun.Policy prefix leaves
  (fun c p l u accept => pushable files i p u /\ offer c p u l accept) (fun _ _ => True).

Lemma extend : SelectRun.extends_here (addr A) policy.
Proof.
  split.
  - intros c p At. exists []. split; [now apply begin_at|constructor].
  - split.
    + intros c p u n (log & Run & Depth) At. exists log. split; [eapply skip; eassumption|exact Depth].
    + intros c p u op suf args h j v l (log & Run & Depth) At Here Step.
      change (leaves l u = false) in Here. unfold leaves in Here.
      destruct (foreign files locate relocate i l u) eqn:Route; [discriminate|].
      destruct (outside_call files locate relocate i l) eqn:Local; [discriminate|].
      exists log. split; [|exact Depth].
      apply (execute files locate relocate i c log i p u op suf args h i j None v Run At).
      unfold step,routed_line. fold l A. now rewrite Route,Local,Step.
Qed.

(** The runtime contract concerns only calls that this invocation
    makes itself. A nested caller supplies its own contract. *)
Definition selected_sites c :=
  sites_for_by (fun p u => @SelectRouting.needs (code A) w p /\ prefix c p u /\
    forall l, nth_error (code A) p = Some l -> leaves l u = false)
    (fun x => locate x = None) w (program A) c (addr A).

Lemma sites c : image_sites files locate relocate w i c -> selected_sites c.
Proof.
  intros Sites p l name u m Honest Built Outside [_ [(log & Run & Depth) Here]] At Kind Mem Site Lock _.
  refine (let R := Sites log i p l name u m Honest Built Outside Run (conj eq_refl Depth) At _ Mem Site Lock in
    conj (proj1 R) (proj1 (proj2 R))).
  destruct Kind as [[Local Form]|Indirect]; [|now right].
  left. split; [exact Local|]. split; [exact Form|]. specialize (Here l At).
  unfold leaves in Here. destruct (foreign files locate relocate i l u); [discriminate|reflexivity].
Qed.

(** An adapter takes its arguments from a buffer. Its helpers borrow
    no incoming stack words, but the run still starts at the public entry. *)
Lemma lender_sites c : image_sites files locate relocate w i c ->
  sites_for_by (fun p u => prefix c p u /\ forall l, nth_error (code A) p = Some l -> leaves l u = false)
    (fun x => locate x = None) w (program A) (ImageOrigin.lender c) (addr A).
Proof.
  intros Sites p l name u m Honest Built Outside [(log & Run & Depth) Here] At Kind Mem Site Lock _.
  assert (Same : call_machine (ImageOrigin.lender c) = call_machine c)
    by (unfold ImageOrigin.lender; destruct (PacketRoot.adapter c); reflexivity).
  unfold returns_outside in Outside. unfold data_getter_site in Site. rewrite Same in Outside,Site,Lock.
  refine (let R := Sites log i p l name u m Honest Built Outside Run (conj eq_refl Depth) At _ Mem Site Lock in
    conj (proj1 R) (proj2 (proj2 R))).
  destruct Kind as [[Local Form]|Indirect]; [|now right].
  left. split; [exact Local|]. split; [exact Form|]. specialize (Here l At).
  unfold leaves in Here. destruct (foreign files locate relocate i l u); [discriminate|reflexivity].
Qed.

Lemma push p u j q l : foreign files locate relocate i l u = Some (j,q) -> pushable files i p u ->
  forall h, exists action v, step files locate relocate i p h l u = Some (action,v).
Proof.
  intros Route (Bound & Low & Page) h. unfold step. rewrite Route. unfold enter_local.
  change (8 <= get_reg S64 RSP u) in Low. unfold stack in Page.
  pose proof (get_reg_range S64 RSP u) as Range.
  rewrite (wrap_small S64 (get_reg S64 RSP u - 8)) by lia.
  rewrite (proj2 (Nat.ltb_lt _ _) Bound),Page. eexists. eexists. reflexivity.
Qed.
End Policy.

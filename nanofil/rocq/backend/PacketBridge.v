(** Calling a variadic function in another file takes two round trips.
    The caller first asks a [[getter]] for the function's address.
    Then it calls the function and waits for a result in the thread
    buffer. Each trip must return to the right instruction. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRuntime SelectImport SelectRep SelectFile
  SelectCrossEdge SelectIndirectLink FunctionImage ImageViews SelectContext FileCuts NextChoice Located OpenLocated SelectDriver.
From Backend Require NextBranch NextRequest BufferedOrigin SelectRun SelectLibrarySpan SelectThunkPacket
  LinkedIR LinkedRows ExitHistory Ledger SelectCrossProtect PacketRoot ImagePolicy History.
From Backend Require LinkedExact LinkedPacket NextThrough ViewTransport SelectFramedSafety.
From Backend Require Import Amd64AuditDecode Amd64AuditTransfer SelectRouting.
From Backend Require BufferedEvent SelectLibrary OpenIR.
From Backend Require PacketManifest PacketVisit PacketSend PacketAccessChange.
Import ListNotations.
Local Open Scope Z_scope.
Section Send.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Let E := LinkedIR.E_link L.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Let pol := PacketManifest.policy (extra:=nil) raw units V providers locate relocate i D.
Variable site : call_site.
Variable sig : Z.
Let n := site_name site.
Let args := site_args site.
Let tag := SigNumber sig.
Variable entry send : nat.
Let p := (send + List.length (SelectThunkPacket.setup args))%nat.
Hypothesis Built : forall j, built (files j).
Hypothesis Check : NextChoice.check files provider locate relocate V i site sig = true.
Hypothesis Load : NextChoice.loader files provider locate relocate V i site sig.
Hypothesis At : label_pc (code A) (SelectLibrarySpan.symbol_for n tag) = Some entry.
Hypothesis Send : SelectLibrarySpan.send_pc (code A) n tag args entry = Some send.
Let static := NextBranch.static raw provider locate relocate V i site sig entry send Built Check At Send.

Variable origin : function_call.
Variable result : FileCall.exit_contract.
Variable cut : nat -> bool.
Variable rep : function_call -> lconfig -> nat -> machine -> Prop.
Let lo := layout_of (program A).
Let ge := env A.
Let run (B : file) := SelectRun.tree (addr B) E pol FileCall.owned result ge lo origin cut rep.

(** The loader identifies the getter and the address where it returns.
    Both kinds of caller use this visit, even though they keep different
    records of the calls that have already returned. *)
Lemma getter_visit m x obj : let g := getter_pc entry args in let s := call_machine origin in
  let key := getter_symbol (name_text n) in let line := ins0 "call" [plt key] in
  image_linked files locate units relocate -> outside_name (program A) n ->
  imported w n = true -> function_lower w n = Some obj ->
  limit x = limit s -> represents_memory w x m -> pushable files i g x ->
  stack x <= stack s -> limit s - stack_slack <= stack x-8 ->
  file_decode (code A) line = Some (Basic (Invoke key)) /\
  (exists j r, foreign files locate relocate i line x = Some (j,r)) /\
  PacketVisit.visit files locate relocate V i D origin g line x (PacketVisit.pair x obj).
Proof.
  intros g s key line [Link _] Outside Imported Lower Limit Mem Push High Floor.
  destruct static as (j & b & q & r & base & _ & _ & Pin & _ & _ & _ & Route & _ & _ &
    (_ & _ & _ & _ & Name & _) & [Hit Apart] & Symbol & Shape & _ & _ & _ & _ & _ & Remote & _).
  change (function_lower w n = Some base) in Pin. rewrite Lower in Pin. injection Pin as <-.
  pose proof Route as (Ne & _ & z & Addr & Found).
  change (match label_pc (code A) key,symbol_address (rt A) key with
    | None,Some a => match line_at (addr A) a with None => true | _ => false end | _,_ => false end = true) in Remote.
  change (symbol_address (rt A) key = Some z) in Addr. rewrite Addr in Remote. destruct (label_pc (code A) key) eqn:Miss; [discriminate|].
  destruct (line_at (addr A) z) eqn:Local; [discriminate|].
  assert (Rel : relocate i key = Some z).
  { destruct (Link i key) as [(k' & t & (_ & _ & (h & _ & _ & Bad) & _) & _)|[[_ Eq]|(_ & h & _ & (_ & _ & Bad) & _)]].
    - fold A in Bad. congruence.
    - now rewrite Eq.
    - fold A in Bad. congruence. }
  assert (Decode : file_decode (code A) line = Some (Basic (Invoke key))).
  { unfold file_decode. change (local_call _ _) with (label_pc (code A) key). now rewrite Miss. }
  assert (Away : foreign files locate relocate i line x = Some (j,r)).
  { unfold foreign,destination. fold A. rewrite Decode. unfold line. cbn [helper_form ins0 plt].
    rewrite Rel. unfold FunctionImage.lookup. fold A. rewrite Local,Found. now destruct (Fin.eq_dec i j). }
  unfold shape in Shape. rewrite !andb_true_iff in Shape. destruct Shape as [[_ Ok] _]. rewrite Name in Ok.
  split; [exact Decode|]. split; [now exists j,r|].
  exists j,r,n,m,obj. split; [reflexivity|]. split; [exact Away|].
  split; [exact Push|]. split; [exact Route|]. split; [exact (conj Hit (Apart j Ne))|].
  split; [exact (conj (or_introl Outside) (conj Ok (conj Imported (conj Lower Symbol))))|].
  split; [exact Mem|]. split; [exact Limit|]. split; [lia|]. now split.
Qed.

Lemma getter (B : file) l x obj : let g := getter_pc entry args in let s := call_machine origin in
  A = B -> image_linked files locate units relocate -> outside_name (program A) n ->
  imported w n = true -> function_lower w n = Some obj ->
  nth_error (code B) g = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
  (S g < List.length (code B))%nat -> cut (S g) = false -> limit x = limit s -> represents_memory w x (lc_mem l) ->
  accessible S64 (stack x-8) x = true -> 8 <= stack x <= stack s -> limit s - stack_slack <= stack x-8 ->
  (forall y, PacketVisit.pair x obj y -> run B false l (S g) y) -> run B false l g x.
Proof.
  intros g s <- Link Outside Imported Lower Call Bound Quiet Limit Mem Map Range Floor Resume.
  destruct (getter_visit _ _ _ Link Outside Imported Lower Limit Mem (conj Bound (conj (proj1 Range) Map))
    (proj2 Range) Floor) as (Decode & (j & r & Away) & Visit).
  set (key := getter_symbol (name_text n)) in *.
  set (line := ins0 "call" [plt key]) in *.
  eapply SelectRun.transfer with (accept:=PacketVisit.pair x obj); [exact Call| | | |].
  - exists (Basic (Invoke key)). split; [exact Decode|].
    + intros a len need Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
      left. left. fold (stack x) s. rewrite wrap_small; [lia|]. pose proof (get_reg_range S64 RSP x). unfold stack in *. lia.
  - change (ImagePolicy.leaves files locate relocate i line x = true). unfold ImagePolicy.leaves. now rewrite Away.
  - right. now left.
  - intros y Pair _. exists l. split; [constructor 2|rewrite Quiet; now apply Resume].
Qed.

Lemma handoff (B : file) l u b xs m F thread childD first :
  let c := invoke b xs m u (address_of (addr B) (S p)) in
  A = B -> LinkedRows.environments L -> SelectCrossProtect.stack_space w (BufferedOrigin.lender origin) ->
  ExitHistory.trace w E first m -> honest w (rt A) -> SelectRuntime.ready w (program A) origin ->
  SelectLibrary.generic_ask w (program A) (addr B) (table A) origin site b xs m p u F thread childD ->
  (exists d, OpenIR.open_ir_reaches E ge origin d /\ c_mem d = m) ->
  (S p < List.length (code B))%nat -> accessible S64 (stack u-8) u = true ->
  limit (call_machine origin) - stack_slack <= stack u - 8 -> 8 <= stack u <= stack (call_machine origin) ->
  (forall j v o t, provider n = Some j ->
    PacketRoot.packet_delivery E (fun K => SelectFramedSafety.returned_slots (rebind w childD) F c v K t)
      F (rebind w childD) (env (files j)) c (address_of (addr B) (S p)) v o t ->
    LinkedIR.accepted E ge site xs m o t -> History.paid w m t -> ExitHistory.trace w E first t ->
    ImagePolicy.prefix files locate relocate i origin (S p) v ->
    exists next, open_lreachable E ge lo l next /\ run B (cut (S p)) next (S p) v) -> run B false l p u.
Proof.
  intros c <- Envs Space Before Honest Ready Ask Path Bound Map Low Range Resume.
  apply (proj2 (PacketAccessChange.fixed _ _ _ _ _ _ _ _ _ _ _ Ready _ _ _ _)).
  apply (proj2 (BufferedOrigin.generic_ask_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (BufferedEvent.fixed _ _ _ Ready))) in Ask.
  refine (PacketSend.receive raw units V providers locate relocate i D site sig entry send Built Check Load At Send
    origin result cut rep l u b xs m F thread childD first Envs Space Before Honest Ask Path
    (conj Bound (conj (proj1 Range) Map)) Low (proj2 Range) _).
  intros j v o t Owner Done Accepted Paid Trace Prefix.
  destruct (Resume j v o t Owner Done Accepted Paid Trace Prefix) as (next & Step & Tail).
  exists next. split; [exact Step|]. now apply (proj1 (PacketAccessChange.fixed _ _ _ _ _ _ _ _ _ _ _ Ready _ _ _ _)).
Qed.
End Send.

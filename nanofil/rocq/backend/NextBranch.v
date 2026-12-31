(** The instruction after the packet copies calls the address stored
    in the function object. We check the getter and the callee together
    so that both crossings select the same file. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Steps.
From Backend Require Import SelectRep SelectFramedSafety Amd64Step.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRuntime SelectImport
  SelectCrossEdge SelectIndirectLink FunctionImage ImageViews SelectContext FileCuts NextChoice.
From Backend Require BufferedOrigin BufferedEvent.
From Backend Require DirectProvider SelectLibrarySpan SelectThunkPacket SelectLibrary BufferEntry Receipt
  LinkedIR PacketRoot SelectCrossProtect Ledger SelectVariadicDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Derive.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable provider : name -> option id.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Let files := image raw provider V.
Variable i : id.
Let A := files i.
Let w := at_file V i.
Let L := links files provider.
Variable site : call_site.
Variable sig : Z.
Let n := site_name site.
Let args := site_args site.
Let tag := SigNumber sig.
Let t := SelectLibrarySpan.symbol_for n tag.
Variable entry send : nat.
Let p := (send + List.length (SelectThunkPacket.setup args))%nat.
Let symbol := impl_symbol 0 (name_text n).
Hypothesis Built : forall j, built (files j).
Hypothesis Check : check files provider locate relocate V i site sig = true.
Hypothesis Load : loader files provider locate relocate V i site sig.

Lemma positions : exists e s, label_pc (code A) t = Some e /\
  SelectLibrarySpan.send_pc (code A) n tag args e = Some s.
Proof.
  pose proof Check as H. unfold check in H. cbv zeta in H. fold n args tag t A w in H.
  destruct (provider n) as [j|]; [|discriminate]. destruct (find_fn (env A) n); [discriminate|].
  destruct (fast_object w n), (function_lower w n); try discriminate.
  destruct (label_pc (code A) t) as [e|]; [|discriminate]. destruct (relocate i t); [|discriminate].
  destruct (Abi.call_symbol_signature _ _) as [[s|]|]; try discriminate.
  destruct (find_fn (env (files j)) n) as [[f|]|]; try discriminate.
  destruct (SelectLibrarySpan.send_pc (code A) n tag args e) as [pos|] eqn:Eq; [|discriminate].
  exists e,pos. now split.
Qed.

Hypothesis At : label_pc (code A) t = Some entry.
Hypothesis Send : SelectLibrarySpan.send_pc (code A) n tag args entry = Some send.

Lemma static : exists j b q r base,
  let B := files j in let y := address_of (addr B) q in
  table A n = Some b /\ fast_object w n = None /\ function_lower w n = Some base /\
  provider n = Some j /\ line_at (addr A) y = None /\ locate y = Some (j,q) /\
  getter_route files locate i j r n /\ defines_packet B site /\
  generic_route L A B site b q /\ Receipt.resolved files locate L i j p site b q /\
  unique_line files locate i (S (getter_pc entry args)) /\
  symbol_address (rt B) (function_object_symbol (name_text n)) = Some (base-16) /\
  shape (program B) (callee b) site = true /\ compatible_calls (program A) (callee b) = true /\
  find_fn (env A) n = None /\ external_target (env A) n = true /\ is_free_name n = false /\
  DirectProvider.unambiguous (program A) n = true /\ remote A n = true /\
  relocate j symbol = Some y /\ relocate i t = Some (address_of (addr A) entry) /\
  Abi.call_signature (site_result site) args = Some sig.
Proof.
  pose proof Check as Test. unfold check in Test. cbv zeta in Test. fold n args tag t A w symbol in Test.
  rewrite At,Send in Test. destruct (provider n) as [j|] eqn:Owner; [|discriminate].
  destruct (find_fn (env A) n) eqn:No; [discriminate|]. destruct (fast_object w n) eqn:Fast; [discriminate|].
  destruct (function_lower w n) as [base|] eqn:Base; [|discriminate].
  destruct (relocate i t) as [x|] eqn:Rel; [|discriminate]. destruct (Abi.call_symbol_signature _ _) as [[s|]|] eqn:Sig; try discriminate.
  set (B := files j) in *. destruct (find_fn (env B) n) as [[f|]|] eqn:Found; try discriminate.
  destruct (BufferEntry.label f) as [key|] eqn:Label; [|discriminate].
  destruct (label_pc (code B) symbol) as [q|] eqn:Pc; [|discriminate].
  rewrite !andb_true_iff in Test.
  destruct Test as [[[[[[[[[[[[[[[[Ne Tag] Unique] Addr] Ext] Free] Name] Shape] Compat] Get] Gu] Key] U] Dest] Remote] Target] Here].
  destruct Compat as [Compat Named].
  apply Z.eqb_eq in Tag,Addr. subst s x. apply negb_true_iff in Free.
  unfold DirectProvider.located_at in Target. destruct (relocate j symbol) as [y|] eqn:To; [|discriminate].
  apply Z.eqb_eq in Target. subst y.
  apply negb_true_iff in Ne. assert (Diff : i <> j) by (rewrite <- Fin.eqb_eq; congruence).
  apply term_eqb_eq in Name. apply String.eqb_eq in Key. subst key.
  assert (Code : Abi.call_signature (site_result site) args = Some sig).
  { unfold Abi.call_symbol_signature in Sig. destruct (Abi.call_signature _ _) as [z|]; [|discriminate].
    destruct (z =? Abi.never_signature); [destruct (Abi.word_codes _ _); discriminate|]. now injection Sig as ->. }
  unfold getter in Get. cbv zeta in Get. fold A B in Get.
  set (gs := getter_symbol (name_text n)) in Get.
  destruct (symbol_address (rt A) gs) as [g|] eqn:G; [|discriminate Get].
  destruct (label_pc (code B) gs) as [r|] eqn:R; [|discriminate Get].
  destruct (label_pc (code A) gs); [discriminate Get|].
  destruct (symbol_address (rt B) (function_object_symbol (name_text n))) as [a|] eqn:Object; [|discriminate Get].
  apply andb_true_iff in Get as [Hit Eq]. apply Z.eqb_eq in Eq. subst a.
  apply located in Hit,Dest. apply single in Gu,U. destruct (line_at _ _) eqn:Miss in Here; [discriminate|].
  assert (Member : In (IFunc f) (program B)).
  { pose proof (find_fn_in _ _ _ Found) as InF.
    unfold B in InF. rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built j)))))) in InF. exact InF. }
  pose proof (packet B f site Member Name Shape) as Packet.
  pose proof Shape as Parts. unfold shape,allowed in Parts. rewrite !andb_true_iff in Parts.
  destruct Parts as [[[[[[Var Allowed] _] _] _] _] _].
  assert (Link : L (env A) n = Some (env B,f)).
  { unfold L,links. rewrite No,Owner. fold B. now rewrite Found. }
  exists j,(Binding symbol f (env B)),q,r,base. split.
  - change (match L (env A) n with
      | Some (g,h) => match fast_object w n with
        | Some (z,_) => Some (Binding (impl_symbol z (name_text n)) h g)
        | None => if variadic_func h && named (program A) n then Some (Binding symbol h g) else None end
      | None => None end = Some (Binding symbol f (env B))). now rewrite Link,Fast,Var,Named.
  - do 5 (split; [first [assumption|reflexivity]|]). split; [exact (conj Diff (conj R (ex_intro _ g (conj G Hit))))|].
    split; [exact Packet|]. split; [exact (conj Link (conj eq_refl (conj Found (conj eq_refl Pc))))|].
    split; [exact (conj U (conj Link (conj eq_refl (conj Found (conj Name (conj Allowed (conj Label Pc)))))))|].
    now repeat first [assumption|reflexivity|split].
Qed.

Lemma ordinary cfg : fr_doomed (c_frame cfg) = None ->
  fr_at (c_frame cfg) = Exec (site_label site) (Call (site_result site) (Global n) args :: site_rest site) (site_jump site) ->
  external_site (env A) cfg site.
Proof.
  intros Live Next. destruct static as (j & b & q & r & base & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & No & Ext & Free & _).
  exact (conj Live (conj Next (conj No (conj Ext Free)))).
Qed.

Lemma alternate b other f block : table A n = Some b -> In (IFunc f) (program A) -> In block (fn_blocks f) ->
  In (Call (site_result other) (Global n) (site_args other)) (b_insts block) -> allowed (callee b) other = true.
Proof.
  intros Row Member Block Call. destruct static as (j & b' & q & r & base & Hit & _ & _ & _ & _ & _ & _ & _ & _ &
    (_ & _ & _ & _ & Name & _) & _ & _ & _ & Scan & _).
  rewrite Row in Hit. injection Hit as <-. unfold compatible_calls in Scan.
  apply forallb_forall with (x:=IFunc f) in Scan; [|exact Member]. cbn beta iota in Scan.
  apply forallb_forall with (x:=block) in Scan; [|exact Block].
  apply forallb_forall with (x:=Syntax.Call (site_result other) (Global n) (site_args other)) in Scan; [|exact Call].
  cbn beta iota in Scan. rewrite Name,term_eqb_refl in Scan. exact Scan.
Qed.

Lemma table_fast W origin b xs m pc u F thread childD name :
  direct_ask W A origin site b xs m pc u F thread childD name ->
  exists tag x, fast_object (shared_world V) n = Some (tag,x) /\ symbol_name b = impl_symbol tag (name_text n).
Proof.
  intros (Row & _ & _ & _ & _ & (z & Code & _ & Key) & _).
  change (imports raw provider V i n = Some b) in Row. unfold imports in Row.
  destruct (links raw provider (env (raw i)) n) as [[g f]|]; [|discriminate].
  destruct (fast_object (at_file V i) n) as [[a x]|] eqn:Fast.
  - injection Row as <-. exists a,x. exact (conj Fast eq_refl).
  - destruct (variadic_func f && named (program (raw i)) n); [|discriminate]. injection Row as <-.
    exact (False_rect _ (BufferedEvent.symbols _ _ _ (BufferedEvent.positive _ _ _ Code) Key)).
Qed.

Variable D : footprint.
Variable origin : function_call.
Let src := active_world V i D.
Let E := LinkedIR.E_link_roots extra L.
Lemma request u b xs m F thread childD :
  let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
  table A n = Some b -> (exists f block, In (IFunc f) (program A) /\ In block (fn_blocks f) /\
    In (Call (site_result site) (Global n) args) (b_insts block)) ->
  function_lower src n = Some (get_reg S64 RSI u) -> represents_memory src u m ->
  nth_error (code A) p = Some generic_line -> nth_error (code A) (S p) = Some (ins "test" "b" [imm 1;reg "al"]) ->
  pushable files i p u -> limit u <= stack (call_machine c) - 24 + SelectVariadicDepth.promotion_depth args ->
  continuation F = k -> valid_context src F c -> BufferedOrigin.generic src (program A) origin BufferedOrigin.ordinary F c (buffer_args args) ->
  entered_generic F src c (buffer_args args) -> registered_generic src thread c F childD ->
  (exists d, BufferedOrigin.reaches_from BufferedOrigin.ordinary E (env A) origin d /\ c_mem d = m) ->
  exists j q, foreign files locate relocate i generic_line u = Some (j,q) /\
    branch (extra:=extra) files provider locate relocate V i D origin p u (fun v => SelectCrossProtect.slots_at (BufferedOrigin.lender origin) v /\
      exists o last, PacketRoot.result E (active_world V j childD) (env (files j)) c (Returned k) v o last /\
        Ledger.account src m last).
Proof.
  intros k c Row Member Pin Mem Call Test Push Room Cont Context Source Cells Reg Path.
  destruct static as (j & b' & q & r & base & Row' & Zero & Lower & Owner & Miss & Hit &
    Getter & Packet & Route & Resolved & _).
  pose proof Route as (_ & _ & Found & Label & Pc). rewrite Label in Pc.
  destruct (Load Check j base (callee b') q Owner Lower Found Pc) as [[Bound Read] Body].
  rewrite Row in Row'. injection Row' as <-. change (function_lower w n = Some (get_reg S64 RSI u)) in Pin.
  rewrite Pin in Lower. injection Lower as <-.
  destruct (Read _ _ Mem) as (_ & _ & Access & Word).
  assert (Away : foreign files locate relocate i generic_line u = Some (j,q)).
  { unfold foreign. change (match (if accessible S64 (effective_address (mkAddress RSI 8) u) u then
      FunctionImage.lookup files locate i (word_at u (effective_address (mkAddress RSI 8) u)) else None) with
      | Some (a,z) => if Fin.eq_dec i a then None else Some (a,z) | None => None end = Some (j,q)).
    unfold effective_address. cbn [address_base address_displacement]. rewrite wrap_small by (pose proof (get_reg_range S64 RSI u); lia).
    unfold FunctionImage.lookup. fold A. rewrite Access,Word,Miss,Hit. destruct (Fin.eq_dec i j); [contradict e; exact (proj1 Getter)|reflexivity]. }
  exists j,q. split; [exact Away|]. exists site,sig,j,b,xs,m,F,thread,childD,q,r. split; [exact Check|].
  split.
  - assert (Gone : line_at (addr A) (SelectLibrary.target u) = None).
    { unfold SelectLibrary.target,function_object_generic_entry. now rewrite Word. }
    exact (conj Row (conj Zero (conj Member (conj Pin (conj Mem (conj Access (conj Gone (conj Call
      (conj Test (conj Room (conj Cont (conj (proj1 Push) (conj Context (conj Source (conj Cells Reg))))))))))))))).
  - split; [exact Path|]. split; [exact Getter|]. split; [exact Packet|]. split; [exact Route|]. split; [|reflexivity].
    exact (conj Resolved (conj Call (conj Away (conj Push (conj Cont (conj Context
      (conj Source (conj Cells (conj Reg (conj Pin Room)))))))))).
Qed.
Lemma checked u b xs m F thread childD :
  BufferedOrigin.generic_ask src (program A) (addr A) (table A) origin BufferedOrigin.ordinary site b xs m p u F thread childD ->
  (exists d, BufferedOrigin.reaches_from BufferedOrigin.ordinary E (env A) origin d /\ c_mem d = m) ->
  pushable files i p u -> exists j q accept, foreign files locate relocate i generic_line u = Some (j,q) /\
    branch (extra:=extra) files provider locate relocate V i D origin p u accept.
Proof.
  intros (Row & _ & Member & Pin & Mem & _ & _ & Call & Test & Room & Cont & _ & Context & Source & Cells & Reg) Path Push.
  destruct (request u b xs m F thread childD Row Member Pin Mem Call Test Push Room Cont Context Source Cells Reg Path)
    as (j & q & Away & Branch). exists j,q. eexists. exact (conj Away Branch).
Qed.
End Derive.
End PrivateRoots.

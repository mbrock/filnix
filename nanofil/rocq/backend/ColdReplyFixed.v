(** A fixed caller reaches the library through the same [[thunk]] as a
    variadic caller. We recover the binding from the checked function
    object and use the reply for this call site alone. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Gimso SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews LibraryMixed DeliveryDesign.
From Backend Require DirectManifest NextChoice Joint BufferedOrigin BufferedEvent ColdReply LibraryChoice
  LibraryOffer DeliveryProof SelectFile ImageRedirect.
Local Open Scope Z_scope.
Section Fixed.
Context {extra : list Values.ptr}.
Definition contract w {rt code} (a : addresses rt code) ge lib md origin site :=
  forall b xs m pc u F thread D, LibraryOffer.offered w a ge lib md origin site b xs m pc u F ->
  let k := address_of a (S pc) in let inner := invoke b xs m u k in
  registered_at w thread inner F D ->
  match call_helper rt (symbol_name b) u with
  | Some v => ColdReply.receive (extra:=extra) w ge site xs m F D inner k v
  | None => exists why, helper_stop rt (symbol_name b) u = Some why /\
      SelectFile.runtime_exception (RuntimeStop (symbol_name b) why) u
  end.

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
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := NextChoice.image raw (DirectManifest.owner providers) V i.
Let w := active_world V i D.
Let how := BufferedOrigin.ordinary.

Theorem thunk x site sig :
  ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c how Joint.thunk x ->
  Joint.choose_route raw units V providers locate relocate library marks i x = Joint.thunk ->
  Joint.grant_roots (extra:=extra) raw units V providers locate relocate library marks i D c how x ->
  ImageRedirect.request x = Some (site_name site,sig,site_result site,site_args site) ->
  contract w (addr A) (env A) (LibraryChoice.named library i (site_name site)) (program A) c site.
Proof.
  intros Reply Route Grant Request b xs m pc u F thread d Offered k inner Reg.
  pose proof Grant as Runtime. unfold Joint.grant_roots in Runtime. cbn zeta in Runtime. rewrite Route,Request in Runtime.
  destruct (call_helper _ _ _) as [v|] eqn:Call.
  2: { pose proof (DeliveryProof.thunk_corollary (extra:=extra) w _ _ (addr A) (env A) _ (program A) c Runtime
          site b xs m pc u F thread d Offered Reg) as Stop. cbn zeta in Stop. now rewrite Call in Stop. }
  refine (Reply site b xs m k u F thread d v (conj Route (conj Grant (ex_intro _ sig Request))) _ Reg Call).
  destruct Offered as (Id & _ & _ & Cont & Limit & Wire & Valid & Enter & Prov).
  destruct Id as ((r & Row & Key & Fast & _ & Word & Ext & Params & Result) & Find & External & Free &
    Name & Fixed & Ret & Args & (tag & Tag & Sym) & Lower & Addr & Access & Entry).
  rewrite Word,Key in Entry. rewrite Key in Ext,Sym.
  split.
  - exists r. split; [exact Row|]. split.
    + unfold tag_ok. rewrite Tag. apply Z.eqb_eq. symmetry. exact (DeliveryProof.same_tag _ _ _ Sym).
    + do 6 (split; [assumption|]). right. repeat (first [assumption|split]).
  - do 12 (split; [assumption|]). apply BufferedOrigin.fast_fixed; [|exact Prov].
    exact (BufferedEvent.fixed _ _ _ (proj1 (proj2 Prov))).
Qed.
End Fixed.

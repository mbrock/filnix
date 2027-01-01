(** A variadic adapter is a buffered caller with an ordinary binding.
    It uses the same exact thunk signature as every other buffered caller. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Values ExternalMachine.
From Backend Require Import Amd64Flow Amd64File Amd64ProcedureLoop SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require BufferedOrigin BufferedTarget SelectLibrarySpan DirectManifest LibraryOffer PacketChoice PacketRoot NextChoice.
Section Targets.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable marks : id -> bool.
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Definition choice := BufferedTarget.choice (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary.
Definition resolved := BufferedTarget.resolved (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary.
Lemma resolve x label d name args rest jump sig entry :
  let site := mkCallSite label d name args rest jump in let target := SelectLibrarySpan.symbol_for name sig in
  (forall j, built (files j)) -> image_linked files locate units relocate -> NextChoice.loader files provider locate relocate V i site sig ->
  PacketRoot.adapter c = true -> choice x -> PacketChoice.packet_request x = Some (name,sig,d,args) ->
  label_pc (code A) target = Some entry -> (entry < List.length (code A))%nat -> resolved x site sig.
Proof.
  intros site target All Linker Load Test.
  refine (BufferedTarget.resolve (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary
    x label d name args rest jump sig entry All Linker Load _).
  unfold BufferedOrigin.buffered. now rewrite Test.
Qed.
End Targets.

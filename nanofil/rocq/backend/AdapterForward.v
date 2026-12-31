(** A later access may use the result of an earlier [[check]]. We
    recover its permission from the public execution and follow the
    load or store through the private frame. *)
From Backend Require RootForward SelectForwardForm.
From Stdlib Require Import List String Bool ZArith Relations.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64Compiled
  Located Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectRouting SelectFamilies.
From Backend Require JointFamilies JointInvariant LinkedIR BufferedOrigin PacketRoot NextChoice DirectManifest LibraryOffer
  ImageLocalBindings AdapterSplit JointItems RootCallRow ImageLibrary SelectRun.
From Backend Require Import Amd64ProcedureLoop.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let E := LinkedIR.E_link_roots extra (NextChoice.links files owner).
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let gates := JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first.
Section Rows.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Theorem local_forward : gates -> PacketRoot.adapter c = true -> entry i D c BufferedOrigin.ordinary ->
  force_pieces (module_code_allocated md) = Some os ->
  AdapterSplit.row (extra:=extra) raw V providers i D c os a m (fun x => SelectForwardForm.fam_forward x = true).
Proof.
  intros (Good & _) Test (_ & _ & _ & Honest & _) Built x l p u inner Site Cut Prefix Start Now Path Bank Ok.
  destruct (Good i) as (_ & _ & (out & Build & Code & Unique) & _).
  change (force_pieces (module_code_allocated md) = Some out) in Build.
  rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  exact (RootForward.forward_run_by w md os a ge m Honest (proj1 (RootCut.program _ _ _ _ _ _ _ _ _ _ _ _ _ Now))
    Built Unique x c inner l p u Test Ok Site Now Path Bank).
Qed.
End Rows.
End Image.
End PrivateRoots.

(** A caller can retain local objects while another file runs. We save
    the located call and its allocation history. Both kinds of caller
    resume with the memory that the child delivered after cleanup. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Gimso SelectTerms
  SelectRuntime SelectImport SelectCrossEdge FunctionImage FileCuts ImageViews Located SelectDriver.
From Backend Require BufferedOrigin DirectManifest NextChoice LinkedIR SelectCrossProtect
  SelectFramedSafety SelectImportRoots SelectInv SelectReserved ExitHistory.
From Backend Require JointPolicy.
Import ListNotations.
Local Open Scope string_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Calls.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable V : @views count.
Variable providers : list (name * id).
Variable i : id.
Variable D : footprint.
Variable initial_at : function_call -> BufferedOrigin.binding -> lconfig -> Prop.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let E := LinkedIR.E_link_roots extra L.
Let A := files i.
Let w := active_world V i D.
Definition cut how c l site xs := let fr := lc_frame l in let cs := lc_callers l in
  JointPolicy.path (private:=extra) raw V providers i how (initial_at c) l /\
  SelectImportRoots.call_at l site /\
  map_option (arg_x (env A) (fr_env (c_frame (config_of (layout_of (program A)) l)))) (site_args site) = Some xs /\
  ExitHistory.trace w E (call_memory c) (lc_mem l) /\
  SelectInv.balance w true c fr cs (lc_mem l) /\
  SelectReserved.local_rows w (lc_mem l) (lf_locals fr ++ flat_map (fun r => lf_locals (fst r)) cs)%list.
End Calls.
End PrivateRoots.

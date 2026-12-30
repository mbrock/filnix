(** Both files define a private object called str.54. The first file
    also imports the address of a global from the second file. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface
  SelectRuntime SelectImportedExample SelectCrossEdge ImageViews Gimso Amd64Checks SelectTerms.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition src : Fin.t 2 := Fin.F1.
Definition dst : Fin.t 2 := Fin.FS Fin.F1.
Definition consumer (i : Fin.t 2) := if Fin.eq_dec i src then true else false.
Definition str := TAtom "str.54".
Definition spare := TAtom "hidden".
Definition lib := TAtom "stderr".
Definition text := IData str (LRo (TAtom "local")) 16 [Zero 16].
Definition md i := if consumer i then [IFunc address_of_g; text]
  else [IFunc ArenaEntry.f; text; IData key LExport 16 [Zero 16]].
Definition pieces i := match force_pieces (module_code_allocated (md i)) with Some os => os | None => [] end.
Definition listing1 := Eval vm_compute in output_lines (pieces src).
Definition listing2 := Eval vm_compute in output_lines (pieces dst).
Definition listing i := if consumer i then listing1 else listing2.
Lemma cases (i : Fin.t 2) : i = src \/ i = dst.
Proof. refine (Fin.caseS' i (fun x => x = src \/ x = dst) _ _); [now left|]. intro j.
  refine (Fin.caseS' j (fun x => Fin.FS x = src \/ Fin.FS x = dst) _ _); [now right|]. intros k. inversion k. Qed.
Ltac both i := destruct (cases i) as [->| ->].
Lemma compiled i : compiles_to_amd64 (md i) (listing i).
Proof. exists (pieces i). both i; vm_compute; easy. Qed.

Definition private1 := (Cache 816 2192,true).
Definition private2 := (Cache 832 2256,true).
Definition rows i : cache_map := fun n => if name_eqb n key then Some (Cache 16 64,false)
  else if name_eqb n lib then Some (Cache 800 96,false)
  else if name_eqb n str then Some (if consumer i then private1 else private2)
  else if name_eqb n spare then Some (if consumer i then private2 else private1) else None.
Definition origins i : origin_rows := if consumer i then
  (sample_origins "address" 121 ++ [(None,896,1024);(None,960,1280)])%list else
  [(Some ("f","c"),896,1024);(Some ("f","n"),960,1280);
   (None,sample_address 121,sample_address 110);(None,sample_address 136,sample_address 125)].
Definition library := getter_symbol (name_text lib).
Definition V : @views 2.
Proof.
  refine (Views model (fun i name v => consumer i = true /\ name = library /\ v = cold)
    (fun i _ _ _ => consumer i = true) rows (fun i => if consumer i then [key;lib] else []) origins _ _).
  - enough (M : forall i j r, has_row (rows i) r -> has_row (rows j) r) by (split; apply M).
    intros i j r [n E]. unfold rows in E. repeat match type of E with context [if ?b then _ else _] => destruct b end; try discriminate;
      injection E as <-; both i; both j; first [exists key; reflexivity|exists lib; reflexivity|exists str; reflexivity|exists spare; reflexivity].
  - enough (M : forall i j o info, has_origin (origins i) o info -> has_origin (origins j) o info) by (split; apply M).
    intros i j o info [k E]. both i; both j; destruct E as [E|[E|[E|[E|[]]]]]; injection E as A B C; subst;
      first [eexists; left; reflexivity|eexists; right; left; reflexivity|eexists; right; right; left; reflexivity|eexists; right; right; right; left; reflexivity].
Defined.
Definition w i := at_file V i.
Definition addr i (pc : nat) := if consumer i then match pc with
  | 90%nat => sample_address 110 | 101%nat => sample_address 121
  | 105%nat => sample_address 125 | 116%nat => sample_address 136
  | 123%nat => 2176 | 130%nat => 816 | _ => 50000 + 8 * Z.of_nat pc end else match pc with
  | 69%nat => 1024 | 80%nat => 896 | 84%nat => 1280 | 95%nat => 960
  | 102%nat => 2240 | 109%nat => 832 | 140%nat => 48 | 147%nat => 16 | _ => 70000 + 8 * Z.of_nat pc end.
Definition symbols i s := match label_pc (listing i) s with
  | Some p => Some (addr i p)
  | None => if String.eqb s getter then Some (addr dst 153) else
    if String.eqb s ".LpizlonatedGP_hidden" then Some (if consumer i then 832 else 816) else
    if String.eqb s "pizlonatedDO_hidden" then Some (if consumer i then 2240 else 2176) else
    if String.eqb s ".LpizlonatedGP_stderr" then Some 800 else
    if String.eqb s "pizlonatedFO_address" then Some 40960 else
    if String.eqb s "pizlonatedDO_stderr" then Some 80 else sample_symbol [] s end.
(** The library summary supplies a successful lookup for each listed
    [[getter]]. Only the consumer may call the library on a cold cache.
    The other file still protects those cache words. *)
Definition answer := set_reg S64 RAX 96 (set_reg S64 RDX 96
  (set_bytes (fun x => if ((x =? 800) || (x =? 808))%bool then 96 else bytes state x) state)).
Definition rt i := mkLinkage (symbols i) (fun s v => if String.eqb s getter then Some warm else
  if (String.eqb s library && (word_at v 800 =? 96) && (word_at v 808 =? 96))%bool then Some answer else None)
  (fun s _ => if String.eqb s library then Some Exhausted else None).

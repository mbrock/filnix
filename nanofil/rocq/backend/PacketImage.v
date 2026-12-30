(** We compile the sender and the variadic function separately. Their
    listings share a memory image and a helper that copies the arguments
    once. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64ProcedureLoop
  Gimso SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  FunctionImage PacketFixture.
From Backend Require LinkedIR SelectLibrary SharedLayout ImageLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition md := [IFunc sender].
Definition other := [IFunc leaf].
Definition emitted m := match force_pieces (module_code_allocated m) with
  | Some out => output_lines out | None => [] end.
Definition left_code := Eval vm_compute in emitted md.
Definition right_code := Eval vm_compute in emitted other.
Definition origins := [(Some ("sender","c"),12672,11968); (Some ("sender","n"),13632,12928);
  (Some ("leaf","c"),42624,41920); (Some ("leaf","n"),43584,42880)].
Definition image x := match x with
  | 130 => 2 | 11984 | 12944 => 1 | 41936 | 42896 => 5
  | 12672 | 42624 => 192 | 12673 => 46 | 13632 | 43584 => 128 | 13633 => 50
  | 42625 => 163 | 43585 => 167
  | 41024 | 41032 => 80 | 41025 | 41033 => 160 | 41038 => 131
  | 41048 => 128 | 41049 => 141
  | 41472 => 64 | 41473 => 129 | _ => 0 end.
Definition input := mkMachine (fun r => match r with RSP => 132424 | RDI => 128 | _ => 0 end)
  (fun _ => false) image (fun _ => true).
Definition promote_name := "filc_promote_args_to_heap".
Definition zeroes v i := (word_at v (packet v (tls v) (8 * Z.of_nat i) false) =? 0) &&
  (word_at v (packet v (tls v) (8 * Z.of_nat i) true) =? 0).
Definition available v := (128 <=? stack v) && (tls v =? 128) && (reg64_at v RSI =? 72) &&
  (bytes v 0 =? 0) && forallb (zeroes v) (seq 0 9).
Definition grant x := match x with 0 => 96 | 14 => 2 | _ => 0 end.
Definition reply v := set_reg S64 RDX 16 (set_reg S64 RAX 16
  (mkMachine (regs v) (flags v) (fun x => if (0 <=? x) && (x <? 96) then grant x else bytes v x) (mapped v))).
Definition helper name v := if String.eqb name "pizlonated_leaf" then
    Some (set_reg S64 RDX 41040 (set_reg S64 RAX 41040 v))
  else if String.eqb name promote_name && available v then Some (reply v) else None.
Definition loc b p := b + 64 * Z.of_nat p.
Definition labels rows ls name := match label_pc ls name with Some i => Some (ImageLines.offset rows i) | None =>
  if String.eqb name "pizlonated_leaf" then Some 35840 else
  if String.eqb name "pizlonatedFIP0_leaf" then Some 36224 else
  if String.eqb name "pizlonatedFO_leaf" then Some 41024 else sample_symbol origins name end.
Definition runtime rows ls := mkLinkage (labels rows ls) helper
  (fun name _ => if String.eqb name promote_name then Some Exhausted else None).
Definition slots rows ls (Check : ImageLines.checked ls rows = true)
    (ext : Z -> option string) (Ext : forall x n, ext x = Some n ->
      labels rows ls n = Some x /\ label_pc ls n = None) : addresses (runtime rows ls) ls.
Proof.
  refine (ImageLines.build ls rows Check 0 _ (runtime rows ls) ext Ext _).
  - lia.
  - intros name pc H. cbn [runtime symbol_address]. unfold labels. now rewrite H.
Defined.
Definition left_rows := Eval vm_compute in SharedLayout.sample_rows (loc 4096) left_code O None.
Definition right_rows := Eval vm_compute in SharedLayout.sample_rows (loc 32768) right_code O None.
Definition caller := slots left_rows left_code ltac:(vm_compute; reflexivity)
  (fun x => if x =? 36224 then Some "pizlonatedFIP0_leaf" else None)
  ltac:(intros x n; cbv beta; destruct (Z.eqb_spec x 36224); [subst x|discriminate]; intros [= <-]; now split).
Definition target := slots right_rows right_code ltac:(vm_compute; reflexivity)
  (fun _ => None) ltac:(discriminate).
Example both_assembled : assembled caller /\ assembled target.
Proof. split; apply ImageLines.faithful. Qed.
Definition src : Fin.t 2 := Fin.F1.
Definition dst : Fin.t 2 := Fin.FS Fin.F1.
Lemma either_file (i : Fin.t 2) : i = src \/ i = dst.
Proof.
  refine (Fin.caseS' i (fun j => j = src \/ j = dst) (or_introl eq_refl) _).
  intro k. right. refine (Fin.caseS' k (fun j => Fin.FS j = dst) eq_refl _). apply Fin.case0.
Qed.
Definition leaf_env := mkGenv other [] free_res.
Definition binding := Binding "pizlonatedFIP0_leaf" leaf leaf_env.
Definition imports n := if name_eqb n (TAtom "leaf") then Some binding else None.
Definition pair (i : Fin.t 2) := if Fin.eq_dec i src then
  File md left_code _ caller (mkGenv md [] free_res) imports
  else File other right_code _ target leaf_env (fun _ => None).
Definition A := pair src.
Definition B := pair dst.
Definition lookup : LinkedIR.links := fun _ n => if name_eqb n (TAtom "leaf") then Some (leaf_env,leaf) else None.
Definition units (_ : Fin.t 2) := O.
Definition locate x := match line_at caller x with
  | Some p => Some (src,p) | None => option_map (fun p => (dst,p)) (line_at target x) end.
Definition relocate i := symbol_address (rt (pair i)).
Definition null := WPtr (mkPtr 0 CNone).
Definition xs := repeat null 9.
Definition m := ArenaEntry.m.
Definition first := mkFunctionCall "pizlonatedFIP1065_sender" sender [null] m input.
Definition quiet : havoc := fun _ => false.

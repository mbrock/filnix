(** The caller can send two arguments to either function in the
    provider. We change only the fixed adapter word to point at the
    variadic neighbor and check that the fixed row rejects it. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Machine Amd64ProcedureLoop Amd64File SelectTerms
  SelectRuntime SelectCrossEdge ImageViews.
From Backend Require RemoteFixedRow RemoteFixedSite RemoteVariadic MachineReplay SharedLayout ImageBuild DirectManifest Sites
  SelectFamilies SelectDriver JointInvariant Joint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Nanofil Require IRNotation.
Section Functions.
Import IRNotation.
Definition send := ir_fn{ "export" "send"(P %"fn", L %"x") -> (RClass L) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : L = %"q"(L %"x", L %"x") => ret %"r"
} }.
Definition fixed := ir_fn{ "export" "one"(L %"x") -> (RClass L) {
  @"entry": => ret %"x"
} }.
Definition var := ir_fn{ "export" "va"(L %"a") -> (RClass L) {
  @"entry": %"cursor" : P = VaArgs #8 => ret %"a"
} }.
End Functions.
Definition i : Fin.t 2 := Fin.F1.
Definition j : Fin.t 2 := Fin.FS Fin.F1.
Definition md := [IFunc fixed; IFunc var].
Definition src := Eval vm_compute in MachineReplay.listing [IFunc send].
Definition dst := Eval vm_compute in MachineReplay.listing md.
Definition points base ls := SharedLayout.sample_rows (fun p => base + 64 * Z.of_nat p) ls O None.
Definition A := File [IFunc send] src _ (SharedLayout.layout src (points 8192 src) ltac:(vm_compute;reflexivity))
  (mkGenv [IFunc send] [] (fun _ _ => None)) (fun _ => None).
Definition B := File md dst _ (SharedLayout.layout dst (points 65536 dst) ltac:(vm_compute;reflexivity))
  (mkGenv md [] (fun _ _ => None)) (fun _ => None).
Definition raw k := if Fin.eq_dec k i then A else B.
Definition providers := [(fn_name fixed,j);(fn_name var,j)].
Definition locate x := option_map (fun p => (j,p)) (line_at (addr B) x).
Definition address key := match label_pc dst key with Some p => address_of (addr B) p | None => 0 end.
Definition generic := address ".Lone..generic".
Definition adapter := address (impl_symbol 0 "va").
Definition lower n := if name_eqb n (fn_name fixed) then Some 4096 else
  if name_eqb n (fn_name var) then Some 4160 else None.
Definition fast n := if name_eqb n (fn_name fixed) then Some (135,address (impl_symbol 135 "one")) else None.
Definition V := @ImageViews.constant 2 (World (fun _ _ => False) (fun _ _ _ => False) (fun _ _ => True)
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) [] 2064 lower (fun _ => False) (fun _ _ => False)
  fast (fun _ => false) [] empty_frame (0,0)).
Definition read target a := if a =? 4104 then Some target else if a =? 4168 then Some adapter else
  if a =? 4176 then Some 0 else if a =? address (impl_symbol 0 "va" ++ ".body") then
    match Abi.lower_function (Abi.module_symbols md) var with
    | Some pl => Some (address (impl_symbol (pl_sig pl) "va")) | None => None end else None.
Definition args := [Arg L (Tmp (TAtom "x")); Arg L (Tmp (TAtom "x"))].
Definition site := mkCallSite (TAtom "entry") (CResult (TAtom "r") L) (fn_name var) args [] JRetVoid.
Definition rows target := forallb (RemoteFixedRow.row raw V providers (read target) i j args) [fixed;var].
Definition neighbor target := RemoteVariadic.check raw (DirectManifest.owner providers) V locate (read target) i j (fn_name var) var site.
Example mixed : ImageBuild.replay [IFunc send] src = true /\ ImageBuild.replay md dst = true /\
  rows generic = true /\ neighbor generic = true /\
  exists tag, Abi.call_signature (site_result site) args = Some tag /\ tag <> 135 /\
    Sites.destination raw V providers locate i j var (fn_name var) (site_result site) args tag = false.
Proof. vm_compute. repeat split. eexists. split; [reflexivity|]. split; [discriminate|reflexivity]. Qed.
Example wrong : rows adapter = false /\ neighbor adapter = true.
Proof. vm_compute. split; reflexivity. Qed.

(** The actual dispatch must be selected. A bad address and a valid
    address attributed to the wrong file must both fail the check. *)
Definition ptr : JointInvariant.test 2 := fun k _ => SelectFamilies.fam_dynamic_for true (program (raw k)).
Definition checked route target := RemoteFixedSite.check raw route V providers (read target) ptr i.
Definition misroute x := option_map (fun p => (i,p)) (line_at (addr B) x).
Example dispatch : Joint.checked_with raw (fun _ => O) V providers locate (fun _ _ => None)
    (fun _ _ => None) (fun _ _ => false) (fun _ => false) ptr Joint.disabled = true /\
  existsb (SelectFamilies.fam_dynamic_for true [IFunc send]) (SelectDriver.items [IFunc send]) = true /\
  checked locate generic = true /\ checked locate adapter = false /\ checked misroute generic = false.
Proof. vm_compute. repeat split. Qed.

(** The fixed side still passes if the loader omits the variadic
    adapter word. The variadic check must catch that omission. *)
Definition missing a := if a =? 4168 then None else read generic a.
Example separate : RemoteFixedSite.check raw locate V providers missing ptr i = true /\
  RemoteVariadic.check raw (DirectManifest.owner providers) V locate missing i j (fn_name var) var site = false.
Proof. vm_compute. split; reflexivity. Qed.

(** The combined scan needs the fixed adapter word and all three
    variadic words. Each negative control removes just one word. *)
Definition combined words := RemoteFixedSite.combined raw locate V providers words ptr i.
Definition omit x a := if a =? x then None else read generic a.
Example all_words : combined (read generic) = true /\ combined (omit 4104) = false /\
  combined (omit 4168) = false /\ combined (omit 4176) = false /\
  combined (omit (address (impl_symbol 0 "va" ++ ".body"))) = false.
Proof. vm_compute. repeat split. Qed.

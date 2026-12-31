(** Only the manifest tag changes. The call still resolves to the same
    external address, and the declared argument and result stay the same.
    No top theorem uses this route yet. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax ExternalMachine.
From Backend Require Import LibraryPolarity LibraryMixed SelectStubExample.
From Backend Require OverrideExample SelectDriver ImageRedirect DirectManifest DirectGetter SelectNine.
From Backend Require Import Redirect DeliveryDesign.
Import ListNotations.
Local Open Scope Z_scope.
Definition registration tag := Spec tag 8194 8193 (RClass W) [W].
Definition rel (_:Fin.t 1) n := if String.eqb n OverrideExample.symbol then Some 8193 else symbols n.
Definition control tag := check_file reader local_pc (fun _ => O) rel one []
  (fun _ n => if Term.term_eqb n inner then Some (registration tag) else None) single false
  (DirectGetter.library (DirectManifest.image reader one []) one single) everything os.
Definition gate tag := map (fun x => match ImageRedirect.request x with
  | Some (n,sig,d,args) => (sig,tag_ok (registration tag) (mkCallSite n d n args [] JRetVoid))
  | None => (0,false) end) (filter (SelectFamilies.fam_outside md) (SelectDriver.items md)).
Example tag_control : rel single OverrideExample.symbol = Some 8193 /\
  gate 135 = [(135,true)] /\ control 135 = true /\
  gate 136 = [(135,false)] /\ control 136 = false.
Proof. vm_compute. repeat split. Qed.

(** The same numerical tag describes both widths. Only the word
    argument matches the exported function's parameter. *)
Example integer_width :
  let g := SelectNine.Body.nine in
  let accepts k := ImageRedirect.target_ok [IFunc g] g (fn_name g) 135 (CResult (TAtom "r") W) [Arg k (Const 9)] in
  accepts W = true /\ accepts L = false.
Proof. vm_compute. now split. Qed.

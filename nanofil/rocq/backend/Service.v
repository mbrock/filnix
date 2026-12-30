(** A call to another file enters the code in that file. A library
    call instead asks a helper for the result. We keep the library's
    answers unchanged when we supply witnesses for compiled getters. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Layout Amd64Machine Amd64Flow Gimso SelectFootprint SelectRuntime ImageEnvironment.
Local Open Scope Z_scope.

(** The runtime and library contracts must hold for the calls the
    file can make. We supply the getter witnesses separately, since
    the image dispatches those calls before consulting the helpers. *)
Definition services T i w H := forall K,
  (forall s v, compiled T s = false -> answer K s v = answer H s v) -> stop K = stop H ->
  (forall n g ro, compiled T (getter_symbol (name_text n)) = true -> imported_data w n = Some (g,ro) ->
    linked_data_getter (runtime T K i) n (payload_base g) ro) ->
  (forall n b v m, compiled T (getter_symbol (name_text n)) = true -> imported w n = true ->
    function_lower w n = Some b -> represents_memory w v m ->
    answer K (getter_symbol (name_text n)) v = Some (pair_result b v)) ->
  honest w (runtime T K i).

Definition hello_service T i w H :=
  services T i (view_of T i w) H /\ library_sound T H /\
  (forall n b v m, compiled T (getter_symbol (name_text n)) = true -> lower T n = Some b ->
    represents_memory w v m -> function_header v b).
Definition extension_claim := forall T H i md ge rt w,
  candidate T (graft T H) i md = Some (ge,rt) -> hello_service T i w H ->
  honest (view_of T i w) rt /\ environment_of md rt ge.

(** The loader supplies the address of each local or injected label,
    the selected signature and entry of each fast function, and the
    actual cache, payload and permissions of each library data object.
    These facts do not follow from successful construction. *)
Definition loader_fidelity L T (referenced : nat -> list string) (resolved : nat -> string -> option Z)
    (selected : name -> option (Z * Z)) (loaded : name -> option (cache * bool)) (entered : name -> option Z) :=
  (forall i s x, symbol (relocate L T) i s = Some x -> resolved i s = Some x) /\
  (forall i s, In s (referenced i) -> resolved i s <> None -> symbol (relocate L T) i s <> None) /\
  (forall n p, fast (relocate L T) n = Some p -> selected n = Some p) /\
  (forall r, In r (inventory T) -> provider r = None -> match value r with
    | Data _ _ => loaded (key r) = Some (library L (key r))
    | Function _ => entered (key r) = Some (library_function L (key r)) end).

(** On each operand that the code names, the two maps must agree
    even when the loader finds no definition. *)
Lemma referenced_symbol L T refs resolved selected loaded entered i s :
  loader_fidelity L T refs resolved selected loaded entered -> In s (refs i) ->
  symbol (relocate L T) i s = resolved i s.
Proof.
  intros (Sound & Complete & _) Used. destruct (symbol _ _ _) eqn:E.
  - symmetry. now apply Sound.
  - destruct (resolved i s) eqn:R; [|reflexivity]. exfalso.
    apply (Complete i s Used); [rewrite R; discriminate|exact E].
Qed.

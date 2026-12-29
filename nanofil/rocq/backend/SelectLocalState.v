(** How do we tell whether a local still holds the same value after
    an instruction? The compiler puts it in the stack [[frame]] at
    a different address, so we compare each byte by its distance
    from the start of the object. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectLocalSpace SelectLocalPrefix SelectLocalFrame.
From Backend Require SelectRuntime SelectLocalInit.
Import ListNotations.
Local Open Scope Z_scope.

(** The IR must free even a zero-size local when the function returns.
    Its base must lie inside the arena even when its payload fills no bytes. *)
Definition installed space rc s u m x n base :=
  fst space <= base < snd space /\ base+n <= snd space /\ base mod 16 = 0 /\
  object_region base (m_regions m) = Some (mkRegion base (base+n) Stack Live) /\
  (forall i, 0 <= i < n -> exclusive m base (base+i)) /\
  exists obj root, nm_find x (cx_locals (rc_cx rc)) = Some obj /\ ls_size obj = n /\
    slot (rc_cx rc) (KStackAux x) = Some root /\ contents s u root = at_slot s (ls_aux obj) /\
    contents s u (ls_aux obj) = ls_padded obj / 8 /\
    (forall i, 0 <= i < ls_padded obj -> bytes u (at_slot s (ls_aux obj) + 8+i) mod 256 = 0) /\
    (forall i, 0 <= i < n -> bytes u (at_slot s (ls_payload obj) + i) mod 256 = m_bytes m (base+i) mod 256 /\
      m_aux m (base+i) = CNone).

Definition remaining pt := match pt with Exec _ ins _ => declarations ins | _ => [] end.

(** Distinct names have distinct IR bases. A store can therefore
    change only the local that the instruction names. *)
Definition unique_bases f (locals : list (name * option Z)) := forall x n y k b,
  In (x,n) (local_objects f) -> In (y,k) (local_objects f) ->
  lookup x locals = Some (Some b) -> lookup y locals = Some (Some b) -> x = y.

Definition uninstalled rc s u x := rc_framed rc = true -> forall obj root,
  SelectLocalInit.storage rc x = Some (obj,root) -> contents s u root = 0.

Definition live w md c l u :=
  let fr := lc_frame l in let f := lf_fn fr in let s := call_machine c in
  let space := SelectRuntime.local_space w in let m := lc_mem l in
  let later := remaining (lf_at fr) in
  local_objects f <> [] -> lc_callers l = [] /\ f = call_function c /\
  match lf_at fr with
  | Enter _ None => m = call_memory c
  | _ => once f = true /\ unique_bases f (lf_locals fr) /\
      (later <> [] -> exists low, fst space <= low /\ room (low,snd space) m (budget later)) /\
      forall pl rc, lower_function (module_symbols md) f = Some pl ->
        allocated_context (module_symbols md) f pl = Some rc ->
        forall x n, In (x,n) (local_objects f) -> SelectLocalInit.layout_ok f pl rc x n = true /\
          if existsb (fun p => name_eqb x (fst p)) later then lookup x (lf_locals fr) = Some None /\ uninstalled rc s u x
          else exists base, lookup x (lf_locals fr) = Some (Some base) /\ installed space rc s u m x n base
  end.

(** A step that leaves the same allocations pending must preserve both
    the unused space and the objects that the function already owns. *)
Lemma carry w md c l u next v : live w md c l u ->
  lf_fn (lc_frame next) = lf_fn (lc_frame l) -> lc_callers next = lc_callers l ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall label, lf_at (lc_frame l) <> Enter label None) ->
  (forall label, lf_at (lc_frame next) <> Enter label None) ->
  remaining (lf_at (lc_frame next)) = remaining (lf_at (lc_frame l)) ->
  (forall low n, room (low,snd (SelectRuntime.local_space w)) (lc_mem l) n ->
    room (low,snd (SelectRuntime.local_space w)) (lc_mem next) n) ->
  (forall pl rc, let f := lf_fn (lc_frame l) in lower_function (module_symbols md) f = Some pl ->
    allocated_context (module_symbols md) f pl = Some rc -> forall x n,
    SelectLocalInit.layout_ok f pl rc x n = true ->
    (uninstalled rc (call_machine c) u x -> uninstalled rc (call_machine c) v x) /\
    forall base, installed (SelectRuntime.local_space w) rc (call_machine c) u (lc_mem l) x n base ->
    installed (SelectRuntime.local_space w) rc (call_machine c) v (lc_mem next) x n base) ->
  live w md c next v.
Proof.
  unfold live. intros Live Fn CS Locals A B Same Room Keep. rewrite Fn,CS,Locals,Same.
  intro Nonempty. destruct (Live Nonempty) as [Outer [Function State]]. split; [exact Outer|]. split; [exact Function|].
  remember (remaining (lf_at (lc_frame l))) as later in State |- *. clear Heqlater Same.
  destruct (lf_at (lc_frame l)) as [|label [p|]|]; try now elim (A label).
  all: destruct State as (Once & Unique & Future & All); destruct (lf_at (lc_frame next)) as [|label' [p'|]|]; try now elim (B label').
  all: split; [exact Once|]; split; [exact Unique|]; split; [intros H; destruct (Future H) as [low [Lo R]]; exists low; now auto|].
  all: intros pl rc Plan Ctx x n InX; destruct (All pl rc Plan Ctx x n InX) as [Test Value]; split; [exact Test|];
    destruct (Keep pl rc Plan Ctx x n Test) as [Zero Present];
    destruct (existsb _ later); [exact (conj (proj1 Value) (Zero (proj2 Value)))|];
    destruct Value as [base [At Old]]; exists base; split; [exact At|now apply Present].
Qed.

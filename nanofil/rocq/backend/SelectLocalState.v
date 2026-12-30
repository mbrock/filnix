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
Definition installed_at space rc bp u m x n base :=
  fst space <= addr base < snd space /\ addr base+n <= snd space /\ addr base mod 16 = 0 /\
  object_region base (m_regions m) = Some (mkRegion base (addr base+n) Stack Live) /\
  (forall i, 0 <= i < n -> exclusive m base (addr base+i)) /\
  exists obj root, nm_find x (cx_locals (rc_cx rc)) = Some obj /\ ls_size obj = n /\
    slot (rc_cx rc) (KStackAux x) = Some root /\ read_at S64 (bytes u) (bp-root) = bp-ls_aux obj /\
    read_at S64 (bytes u) (bp-ls_aux obj) = ls_padded obj / 8 /\
    (forall i, 0 <= i < n -> bytes u (bp-ls_payload obj + i) mod 256 = m_bytes m (addr base+i) mod 256).

Definition installed space rc s := installed_at space rc (stack s - 8).

Lemma widen lo hi space rc bp v m x n b : fst space <= lo -> hi <= snd space ->
  installed_at (lo,hi) rc bp v m x n b -> installed_at space rc bp v m x n b.
Proof.
  intros Low High (Range & End & Rest). cbn [fst snd] in Range,End.
  split; [lia|]. split; [lia|exact Rest].
Qed.

Definition remaining pt := match pt with Exec _ ins _ => declarations ins | _ => [] end.

(** Distinct names have distinct IR bases. A store can therefore
    change only the local that the instruction names. *)
Definition unique_bases f (locals : list (name * option oid)) := forall x n y k b,
  In (x,n) (local_objects f) -> In (y,k) (local_objects f) ->
  lookup x locals = Some (Some b) -> lookup y locals = Some (Some b) -> x = y.

Definition uninstalled_at rc bp u x := rc_framed rc = true -> forall obj root,
  SelectLocalInit.storage rc x = Some (obj,root) -> read_at S64 (bytes u) (bp-root) = 0.

Definition uninstalled rc s := uninstalled_at rc (stack s - 8).

Lemma active_base md s l u : active md s l u -> get_reg S64 RBP u = stack s - 8.
Proof. intros (pl & rc & _ & _ & Body). exact (proj1 (body_frame _ _ _ _ _ Body)). Qed.

Definition local_return r := match r with RVoid | RClass (W | L) => true | _ => false end.

Definition nested_kind md f := variadic_func f = true \/
  (local_return (fn_ret f) = true /\ SelectRuntime.nested md /\
   forall pl rc, lower_function (module_symbols md) f = Some pl ->
     allocated_context (module_symbols md) f pl = Some rc -> SelectRuntime.local_target f rc = true).

Definition cost f := budget (local_objects f).

Fixpoint local_cursor (a : Z) (cs : list (lframe * Semantics.pending)) :=
  match cs with
  | [] => a
  | (lf,_)::rest => local_cursor a rest + cost (lf_fn lf)
  end.

Definition done_at lf := (local_objects (lf_fn lf) = [] -> lf_locals lf = []) /\
  remaining (lf_at lf) = [].

Definition paid_end w c := fst (SelectRuntime.local_space w) + SelectRuntime.local_credit c.

Definition used_to w l :=
  let fr := lc_frame l in let p := local_cursor (fst (SelectRuntime.local_space w)) (lc_callers l) in
  match lf_at fr,local_objects (lf_fn fr) with
  | Enter _ None,_ | _,[] => p
  | _,ls => p + budget ls - budget (remaining (lf_at fr))
  end.

Definition entry_credit w md c s f cs :=
  let p := local_cursor (fst (SelectRuntime.local_space w)) cs in
  (cs <> [] -> forall pl rc, lower_function (module_symbols md) f = Some pl ->
    allocated_context (module_symbols md) f pl = Some rc -> SelectRuntime.local_target f rc = true) /\
  (SelectRuntime.nested md -> (if cs is nil then p + cost f else p) +
    Z.max 0 (stack s - (limit s - stack_slack)) <= paid_end w c).

Definition body_credit w md c s f cs := SelectRuntime.nested md ->
  forall pl rc, lower_function (module_symbols md) f = Some pl ->
    allocated_context (module_symbols md) f pl = Some rc ->
    local_cursor (fst (SelectRuntime.local_space w)) cs + cost f +
      Z.max 0 (stack s - 8 - depth rc - (limit s - stack_slack)) <= paid_end w c.

Definition live w md c l u :=
  let fr := lc_frame l in let f := lf_fn fr in let bp := get_reg S64 RBP u in
  let space := SelectRuntime.local_space w in let m := lc_mem l in
  let p := local_cursor (fst space) (lc_callers l) in let q := used_to w l in
  let later := remaining (lf_at fr) in
  local_objects f <> [] -> (lc_callers l <> [] -> nested_kind md f) /\
  (f = call_function c \/ SelectRuntime.nested md) /\
  match lf_at fr with
  | Enter _ None => lc_callers l = [] -> m = call_memory c
  | _ => once f = true /\ (unique_bases f (lf_locals fr) /\
      forall x n b, In (x,n) (local_objects f) -> lookup x (lf_locals fr) = Some (Some b) ->
        ~ SelectRuntime.hidden (SelectRuntime.registered_frame w) b) /\
      fst space <= p /\ p <= q <= p + cost f /\ p + cost f <= snd space /\
      (later <> [] -> room (q,snd space) m (budget later)) /\
      forall pl rc, lower_function (module_symbols md) f = Some pl ->
        allocated_context (module_symbols md) f pl = Some rc ->
        forall x n, In (x,n) (local_objects f) -> SelectLocalInit.layout_ok f pl rc x n = true /\
          if existsb (fun p => name_eqb x (fst p)) later then lookup x (lf_locals fr) = Some None /\ uninstalled_at rc bp u x
          else exists base, lookup x (lf_locals fr) = Some (Some base) /\ installed_at (p,q) rc bp u m x n base
  end.

Lemma cursor_low a cs : a <= local_cursor a cs.
Proof.
  induction cs as [|[fr pd] cs IH]; cbn [local_cursor]; [lia|].
  unfold cost. pose proof (budget_nonnegative (local_objects (lf_fn fr))). lia.
Qed.

(** A step that leaves the same allocations pending must preserve both
    the unused space and the objects that the function already owns. *)
Lemma carry w md c l u next v s : live w md c l u ->
  lf_fn (lc_frame next) = lf_fn (lc_frame l) -> lc_callers next = lc_callers l ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall label, lf_at (lc_frame l) <> Enter label None) ->
  (forall label, lf_at (lc_frame next) <> Enter label None) ->
  remaining (lf_at (lc_frame next)) = remaining (lf_at (lc_frame l)) ->
  (forall low n, room (low,snd (SelectRuntime.local_space w)) (lc_mem l) n ->
    room (low,snd (SelectRuntime.local_space w)) (lc_mem next) n) ->
  get_reg S64 RBP u = stack s - 8 -> get_reg S64 RBP v = stack s - 8 ->
  (forall pl rc, let f := lf_fn (lc_frame l) in lower_function (module_symbols md) f = Some pl ->
    allocated_context (module_symbols md) f pl = Some rc -> forall x n,
    SelectLocalInit.layout_ok f pl rc x n = true ->
    (uninstalled rc s u x -> uninstalled rc s v x) /\
    forall base, let space := (local_cursor (fst (SelectRuntime.local_space w)) (lc_callers l),used_to w l) in
    installed space rc s u (lc_mem l) x n base -> installed space rc s v (lc_mem next) x n base) ->
  live w md c next v.
Proof.
  intros Live Fn CS Locals A B Same Room Before After Keep.
  assert (Used : used_to w next = used_to w l).
  { unfold used_to. cbn zeta. rewrite Fn,CS,Same.
    destruct (lf_at (lc_frame l)) as [|label [p|]|]; try now elim (A label).
    all: destruct (lf_at (lc_frame next)) as [|label' [p'|]|]; try now elim (B label').
    all: now rewrite <- ?Same. }
  unfold live in *. rewrite Before in Live. rewrite Fn,CS,Locals,Same,After,Used.
  intro Nonempty. destruct (Live Nonempty) as [Outer [Function State]]. split; [exact Outer|]. split; [exact Function|].
  remember (remaining (lf_at (lc_frame l))) as later in State |- *. clear Heqlater Same.
  destruct (lf_at (lc_frame l)) as [|label [p|]|]; try now elim (A label).
  all: destruct State as (Once & Unique & Low & Span & High & Future & All); destruct (lf_at (lc_frame next)) as [|label' [p'|]|]; try now elim (B label').
  all: split; [exact Once|]; split; [exact Unique|]; split; [exact Low|]; split; [exact Span|]; split; [exact High|]; split; [intros H; now apply Room,Future|].
  all: intros pl rc Plan Ctx x n InX; destruct (All pl rc Plan Ctx x n InX) as [Test Value]; split; [exact Test|];
    destruct (Keep pl rc Plan Ctx x n Test) as [Zero Present];
    destruct (existsb _ later); [exact (conj (proj1 Value) (Zero (proj2 Value)))|];
    destruct Value as [base [At Old]]; exists base; split; [exact At|now apply Present].
Qed.

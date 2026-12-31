(** A C function that calls `c: setjmp` can be returned to twice. The first
    return comes from the call itself. The second comes from a later call to
    `c: longjmp`, which may run in a function that `c: setjmp`'s caller has
    called, or in another compiled file. The core [[machine]] in
    [Semantics](../core/Semantics.v) has no such edge. It gives
    `c: setjmp` its first return and leaves every `c: longjmp` stuck.

    This module adds the missing edge without changing the core step. It
    keeps a table next to each [[frame]]. When the frame calls
    `c: setjmp`, the machine records which buffer it made, the values of
    the frame's temporaries and the place to continue. A jump looks for
    the buffer in the current frame and then in its callers. Every frame
    it passes ends, along with its local objects and its table. When the
    jump finds the buffer, the owning frame continues from the recorded
    place with the recorded values and the new result.

    Fil-C makes this safe because a buffer belongs to the frame that made
    it. Once that frame has returned, no table mentions the buffer, so a
    later jump to it finds no frame to continue in this file. The machine
    then hands the jump to the caller of the file, which may own the
    buffer. When no file owns it, the real runtime stops the program
    instead of running on a dead stack. The model does not describe that
    stop yet. The [[trap]] [Inactive] is its name, and no rule here
    produces it. The final section runs a jump within one function and a
    jump from another file. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics.
From Nanofil Require IRNotation Validate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Frames that remember their buffers

    A buffer needs an identity that survives reuse of its address, because
    the collector may give the same address to a later buffer. The records
    below pair every frame with its table and carry a counter that numbers
    the buffers in the order the program made them. *)

(** An [image] is what one `c: setjmp` leaves behind: the buffer's identity,
    the temporaries as they were before the call, and the point after it.
    A [table] names each image after the temporary that receives the result
    of its `c: setjmp`, so running the same call again replaces the image. *)
Record image := Image { token : oid; saved : env; resume : point }.
Definition table := list (name * image).

(** An [activation] is a frame with its table. A [store] is a heap with the
    number of the next buffer. A [state] is a core configuration in which
    every frame, running or suspended, carries its table. *)
Record activation := Act { running : frame; sites : table }.
Record store := Store { heap : mem; epoch : nat }.
Record state := State { current : activation; older : list (activation * pending);
                        memory : store; budget : Z }.

(** A run can end in the ordinary way, in a trap, or in a jump whose buffer
    belongs to none of its frames. The last case is an answer to the caller
    in another file, which may own the buffer. [Malformed] marks a state in
    which this machine offers no step. *)
Inductive answer := Normal (o : outcome) | Trapped (why : reason) | JumpTo (key : oid) (value32 : Z).
Inductive result := Continue (s : state) | Exit (o : answer) (t : store) | Malformed.

(** Dropping the tables with [erase] gives back the core configuration. The
    pointer that a program finds in its buffer is a [handle]. Its
    [[capability]] is [Special] with the kind [JumpBuffer], and it permits no
    load, store, call or free. The runtime allocates the buffer behind its
    own header, so the handle's address is the address in its identity.
    Other kinds of special object do not promise that.
    By C's rule, [returned] turns a requested result of zero into one. *)
Definition erase s := mkConfig (running (current s))
  (map (fun ap => (running (fst ap),snd ap)) (older s)) (heap (memory s)) (budget s).
Definition active s := current s :: map fst (older s).
Definition handle i := mkPtr (addr i) (Special JumpBuffer i).
Definition returned v := let n := v mod 2^32 in if n =? 0 then 1 else n.
Definition assign f e pc := mkFrame (fr_fn f) e (fr_locals f) None pc.
Definition fault s r := Exit (Trapped r) (memory s).

(** ## Choosing an address for a new buffer

    The runtime allocates each buffer, and the model must not let it pick an
    address that is still in use. This section says which buffers a program
    can still name. *)

(** An activation holds a buffer when one of its temporaries, its table or a
    recorded image mentions it. A state [borrowed] a buffer when any of its
    activations hold it, or when the caller in another file does. *)
Definition in_env e i := exists n a, In (n,WPtr (mkPtr a (Special JumpBuffer i))) (e : env).
Definition held a i := in_env (fr_env (running a)) i \/
  exists h, In h (sites a) /\ (token (snd h) = i \/ in_env (saved (snd h)) i).
Definition borrowed (outer : oid -> Prop) s i := outer i \/ exists a, In a (active s) /\ held a i.

(** Memory can hold a buffer too. A [shadow] is a buffer pointer stored in a
    live object. When neither the frames nor memory mention a buffer, it is
    [retired] and the collector may reuse its address. *)
Definition shadow m i := exists a r, In r (m_regions m) /\ r_life r = Live /\
  r_base r <= a /\ a + 8 <= r_end r /\ a mod 8 = 0 /\ m_aux m a = Special JumpBuffer i.
Definition retired outer s i := ~ borrowed outer s i /\ ~ shadow (heap (memory s)) i.

(** A new buffer may take only a [vacant] address. The address lies outside
    every live object and differs from every buffer still in use. In the
    same way, an ordinary allocation stays [apart] from the buffers. *)
Definition vacant (loan : oid -> Prop) m b :=
  16 <= b < 2^48 /\ b mod 16 = 0 /\
  (forall r, In r (m_regions m) -> r_life r = Live -> r_base r <> b /\ ~ (r_base r <= b < r_end r)) /\
  (forall j, loan j \/ shadow m j -> addr j <> b).
Definition apart (loan : oid -> Prop) m b size := forall i, loan i \/ shadow m i ->
  addr i <> b /\ ~ (b <= addr i < b+size).
Definition site_valid md f d after :=
  Validate.valid md = Some true /\ In (IFunc f) md /\ local_objects f = [] /\
  exists b pre tail k v,
    let op := Let d W (Setjmp k) [v;Const 0] in
    In b (fn_blocks f) /\ b_insts b = pre ++ op :: tail /\
    after = Exec (b_label b) tail (b_jump b) /\
    Validate.valid_inst md (Validate.temp_defs f) op = true /\
    (forall facts, Validate.evidence_after op facts = []) /\ ahead_transparent op = false.

(** In a [coherent] state no two tables claim the same buffer address, every
    image comes from a validated `c: setjmp` in its own function, and every
    buffer was made before the next number. [site_valid] above spells out
    the second condition. *)
Definition coherent md s :=
  let keys := flat_map (fun a => map (fun h => token (snd h)) (sites a)) (active s) in
  NoDup (map addr keys) /\ forall a, In a (active s) -> NoDup (map fst (sites a)) /\
    forall d h, In (d,h) (sites a) -> site_valid md (fr_fn (running a)) d (resume h) /\
      (generation (token h) < epoch (memory s))%nat.

(** ## The first return

    [first] runs a `c: setjmp`. It reuses the buffer that an earlier run of
    the same call made in this activation, or makes one at the given
    address. It stores the handle through the program's pointer with an
    ordinary checked store, records the image and returns zero. *)
Definition first ge s base :=
  let a := current s in let f := running a in let m := memory s in let e := fr_env f in
  match fr_doomed f,fr_at f with
  | None,Exec b (Let d W (Setjmp _) [v;Const 0] :: rest) j =>
    match value_x ge e P v with
    | Some (WPtr p) =>
      let '(i,g) := match lookup d (sites a) with
        | Some old => (token old,epoch m) | None => (Oid base (epoch m),S (epoch m)) end in
      match store_res Wp (heap m) (ptr_addr p) (ptr_cap p) (WPtr (handle i)) with
      | Some (RVal _,m') => let after := Exec b rest j in
          Continue (State (Act (assign f (put d (WInt 0) e) after)
                    (put d (Image i e after) (sites a))) (older s) (Store m' g) (budget s))
      | Some (RTrap r,_) => fault s r | _ => Malformed end
    | _ => Malformed end
  | _,_ => Malformed end.
Definition grant outer s base := match fr_at (running (current s)) with
  | Exec _ (Let d W (Setjmp _) _ :: _) _ => match lookup d (sites (current s)) with
    | Some _ => True | None => vacant (borrowed outer s) (heap (memory s)) base end
  | _ => False end.

(** ## The second return

    [unwind] searches the frames from the innermost outwards. It ends the
    local objects of each frame that it leaves. A table that names the
    buffer stops the search. The frame that owns the table keeps it, so the
    program can jump to the same buffer again. *)
Fixpoint unwind i v a (cs : list (activation * pending)) m fuel : result :=
  match find (fun pair => oid_eqb i (token (snd pair))) (sites a) with
  | Some (d,h) =>
    let f := assign (running a) (put d (WInt (returned v)) (saved h)) (resume h) in
    Continue (State (Act f (sites a)) cs m fuel)
  | None => match invalidate_locals (fr_locals (running a)) (heap m) with
    | None => Malformed
    | Some m' => let t := Store m' (epoch m) in match cs with
      | [] => Exit (JumpTo i (v mod 2^32)) t
      | (parent,_) :: tail => unwind i v parent tail t fuel
      end end end.

(** [request] is what `c: longjmp` does with its two arguments. It loads the
    pointer from the program's buffer with an ordinary checked load. The
    runtime then checks the type in the object's header and the pointer's
    address. Any pointer that is not an exact handle, including a pointer
    to another kind of special object, ends in the trap [WrongSpecial]. *)
Definition request m p v := let b := ptr_addr p in
  match access_res m b (ptr_cap p) 8 Read 8 with
  | Some (RVal _) => match pointer_load_effects m b load_effects with
    | Some (mkPtr a (Special JumpBuffer i)) => Some (if a =? addr i then JumpTo i (v mod 2^32) else Trapped WrongSpecial)
    | Some _ => Some (Trapped WrongSpecial) | None => None end
  | Some (RTrap r) => Some (Trapped r) | _ => None end.

(** ## Running the other instructions

    All other instructions run in the core machine. [follow] puts the tables
    back on the result. The core changes the stack depth by at most one, so
    a call adds one empty table and a return drops one. *)
Definition follow s c := let f := c_frame c in let stack := older s in
  let next a cs := Continue (State (Act f a) cs (Store (c_mem c) (epoch (memory s))) (c_fuel c)) in
  match Nat.compare (List.length (c_callers c)) (List.length stack) with
  | Datatypes.Eq => next (sites (current s)) stack
  | Datatypes.Gt => match c_callers c with (p,pd)::_ => next [] ((Act p (sites (current s)),pd)::stack)
                            | _ => Malformed end
  | Datatypes.Lt => match stack with (p,_)::rest => next (sites p) rest | _ => Malformed end end.
Definition finish s o := match o with
  | Trap r => fault s r
  | Ret _ | Rets _ | RetVoid | RetData _ =>
    match invalidate_locals (fr_locals (running (current s))) (heap (memory s)) with
    | Some m => Exit (Normal o) (Store m (epoch (memory s))) | _ => Malformed end
  | _ => Exit (Normal o) (memory s) end.

(** The core gives a `c: setjmp` its first return without recording a buffer.
    This machine must record one, so [first] alone runs that instruction. *)
Definition at_setjmp f := match fr_doomed f, fr_at f with
  | None, Exec _ (Let _ _ (Setjmp _) _ :: _) _ => true | _, _ => false end.
Definition ordinary ge s := if at_setjmp (running (current s)) then Malformed
  else match step ge (erase s) with
  | Next c => follow s c | Done o => finish s o | _ => Malformed end.

(** ## Calls that leave the file

    A call to an undefined symbol goes to another file or to the C library.
    [opened] finds such a call and evaluates its arguments, and [receive]
    acts on the answer. An answer can now be a jump, which unwinds the
    frames of this file as if the call had been a `c: longjmp`. *)
Record site := Site { target : name; binding : call_result; args : list arg;
                      continuation : point }.
Definition opened ge s := let f := running (current s) in let e := fr_env f in
  match fr_doomed f,fr_at f with
  | None, Exec b (ins :: rest) j =>
    let offer n d xs := match find_fn ge n with
      | None => if external_target ge n && negb (is_free_name n) then
        option_map (fun vs => (Site n d xs (Exec b rest j),vs)) (map_option (arg_x ge e) xs)
        else None | _ => None end in
    match ins with
    | Call d (Global n) xs => offer n d xs
    | RawCall d (Tmp q) xs => match value_x ge e F (Tmp q) with
      | Some (WPtr (mkPtr a (Fn n))) => match function_check_res ge (mkPtr a (Fn n)) with
        | Some (RVal _) => offer n d xs | _ => None end
      | _ => None end
    | _ => None end
  | _,_ => None end.
Definition receive s atcall o t := let a := current s in let f := running a in
  match o with
  | Trapped r => Exit (Trapped r) t
  | JumpTo i n => unwind i n a (older s) t (budget s)
  | Normal raw => match returned_env (binding atcall) raw (fr_env f) with
    | None => Malformed
    | Some e => Continue (State (Act (assign f e (continuation atcall)) (sites a)) (older s) t (budget s)) end end.

(** An [effect] relates a call to the answers it may give. Its first argument
    lists the buffers that the callers still use. [rows] protects them. An
    answer never exposes a new buffer at a protected address. It keeps
    every existing object, except that heap objects may be freed. Any stack
    object that it adds has already ended.

    We also assume that outside code keeps the name of a buffer only where
    the model can see it. If an answer shows a buffer that is older than
    the call, then a caller held its name before the call or live memory
    stored it. A new buffer may take the address of a [retired] one, so
    without this rule an answer could bring back an old name whose address
    now belongs to a live buffer. The real runtime compares addresses and
    would then continue the live buffer's frame.

    Some real programs do not meet the assumption. The runtime's pointer
    tables, exact pointer tables, weak pointers and weak maps keep pointers
    inside special objects, which have no contents in this model. A program
    can keep a buffer's name only there, let the buffer's frame return, and
    take the name out again. The model has no such run. The real machine is
    still safe in it. The collector does not reuse the address of a buffer
    that the program can still name, and a jump to the buffer stops the
    program because no frame owns it. *)
Definition effect := (oid -> Prop) -> genv -> site -> list word -> store -> answer -> store -> Prop.
Definition visible t o i := shadow (heap t) i \/ match o with
  | JumpTo j _ => j = i | Normal (Ret (WPtr p)) => ptr_cap p = Special JumpBuffer i
  | Normal (Rets xs) | Normal (RetData xs) => exists a, In (WPtr (mkPtr a (Special JumpBuffer i))) xs
  | _ => False end.
Definition freed_region r := mkRegion (r_id r) (r_base r) (r_kind r) Freed.
Definition rows (loan : oid -> Prop) m o t := (epoch m <= epoch t)%nat /\
  (forall i, visible t o i -> (epoch m <= generation i)%nat ->
     (generation i < epoch t)%nat /\ (forall j, loan j -> addr j <> addr i)) /\
  (forall i, visible t o i -> (generation i < epoch m)%nat -> loan i \/ shadow (heap m) i) /\
  (forall i r, object_region i (m_regions (heap m)) = Some r ->
    object_region i (m_regions (heap t)) = Some r \/
    (r_kind r = Heap /\ object_region i (m_regions (heap t)) = Some (freed_region r))) /\
  (forall i r, object_region i (m_regions (heap m)) = None -> object_region i (m_regions (heap t)) = Some r ->
     r_kind r = Heap \/ r = mkRegion i (addr i) Stack Freed).

(** An answer is [accepted] when the effect allows it, it obeys [rows] and it
    keeps objects and bytes in range. An ordinary answer must fit the
    call's result. A jump must name a buffer that already exists. Through
    [rows], a jump, a returned pointer and a pointer left in memory may
    each name an old buffer only if its name was known before the call. *)
Definition bounds m := forall r, In r (m_regions m) -> 0 <= r_base r /\ r_end r <= 2^48 /\
                        (r_life r = Freed -> r_end r = r_base r).
Definition accepted (E : effect) : effect := fun loan ge k xs m o t =>
  E loan ge k xs m o t /\ rows loan m o t /\
  (bounds (heap m) -> bounds (heap t)) /\
  ((forall a, 0 <= m_bytes (heap m) a < 256) -> forall a, 0 <= m_bytes (heap t) a < 256) /\
  match o with Normal raw => exists e, returned_env (binding k) raw [] = Some e
             | Trapped _ => True | JumpTo i n => (generation i < epoch t)%nat /\ 0 <= n < 2^32 end.

(** ## Whole runs

    One [transition] is a core step, an allocation, a first return or an
    answer from outside. A second return is not a separate rule. It is the
    answer of the call to `c: longjmp`. *)
Inductive transition (E : effect) (loan : oid -> Prop) ge s : result -> Prop :=
| core : ordinary ge s <> Malformed -> transition E loan ge s (ordinary ge s)
| allocate q k b : step ge (erase s) = Fresh q k -> fresh (heap (memory s)) q b ->
    apart (borrowed loan s) (heap (memory s)) b (req_extent q) -> transition E loan ge s (follow s (k b))
| save b : grant loan s b -> first ge s b <> Malformed -> transition E loan ge s (first ge s b)
| outside k xs o t : opened ge s = Some (k,xs) ->
    accepted E (borrowed loan s) ge k xs (memory s) o t -> receive s k o t <> Malformed ->
    transition E loan ge s (receive s k o t).
Inductive runs E loan ge : state -> answer -> store -> Prop :=
| last s o t : transition E loan ge s (Exit o t) -> runs E loan ge s o t
| more s u o t : transition E loan ge s (Continue u) -> runs E loan ge u o t -> runs E loan ge s o t.

(** To link files, we let a call to another file mean a run of that file.
    [deliver] converts its result to the caller's types. The number bounds
    how deeply files may call each other, so that [linked] is defined by
    recursion. [libc] is the C library's `c: longjmp`. *)
Definition entry f xs m fuel := option_map (fun fr => State (Act fr []) [] m fuel) (call_frame f xs).
Definition deliver d a := match a with
  | Normal (RetData xs) => let ks := result_words d in
      if (List.length xs <? List.length ks)%nat then Some (Trapped ReturnSize) else
      option_map (fun ys => Normal (words_outcome ys))
        (map2_option (fun k x => generic_word P k x) ks (firstn (List.length ks) xs))
  | Normal (Ret _) | Normal (Rets _) | Normal RetVoid | Trapped _ | JumpTo _ _ => Some a
  | _ => None end.
Definition links := genv -> name -> option (genv * func).
Fixpoint linked (L : links) (leaf : effect) (depth : nat) : effect := fun loan ge k xs m o t =>
  match L ge (target k) with
  | None => leaf loan ge k xs m o t
  | Some (dst,f) => match depth with O => False | S n =>
      fn_name f = target k /\ find_fn dst (target k) = Some (Defined f) /\
      exists s fuel raw, fuel < 0 /\ entry f xs m fuel = Some s /\
        runs (linked L leaf n) loan dst s raw t /\ deliver (binding k) raw = Some o end end.
Definition libc (bound : genv -> name -> Prop) : effect := fun _ ge k xs m o t =>
  bound ge (target k) /\ binding k = CVoid /\ t = m /\
  exists p n, xs = [WPtr p; WInt n] /\ request (heap m) p n = Some o.

(** ## Two frames never own the same buffer

    The search in [unwind] stops at the first table that names the buffer.
    That choice is right only if no other table names it. We prove that
    every transition keeps the tables coherent, given that the core step
    pushes or pops whole frames. *)

Definition keys (xs : table) := map (fun h => token (snd h)) xs.
Definition ids (xs : list activation) := map addr (flat_map (fun a => keys (sites a)) xs).
Definition good md g xs := NoDup (ids xs) /\ forall a, In a xs ->
  NoDup (map fst (sites a)) /\ forall d h, In (d,h) (sites a) ->
    site_valid md (fr_fn (running a)) d (resume h) /\ (generation (token h) < g)%nat.
Definition shape a := (fr_fn (running a), sites a).
Definition stack_change xs ys := exists dropped kept fresh,
  xs = dropped ++ kept /\ map shape ys = map shape fresh ++ map shape kept /\
  Forall (fun a => sites a = []) fresh.
Lemma shrink md g g' xs ys : (g <= g')%nat -> good md g xs -> stack_change xs ys -> good md g' ys.
Proof.
  intros G [N H] (drop & keep & new & -> & E & Empty).
  assert (F : ids ys = ids keep).
  { assert (T : forall l, ids l = map addr (flat_map (fun p => keys (snd p)) (map shape l))).
    { intro l. unfold ids. f_equal. induction l; simpl; congruence. }
    rewrite T,E,flat_map_app. assert (D : flat_map (fun p => keys (snd p)) (map shape new) = []).
    { clear E. induction Empty as [|a l A B IH]; [reflexivity|]. cbn [map flat_map shape snd]. rewrite A.
      rewrite IH by assumption. reflexivity. }
    rewrite D. symmetry. apply T. }
  split.
  - rewrite F. unfold ids in *. rewrite flat_map_app,map_app in N.
    induction (map addr (flat_map (fun a => keys (sites a)) drop)) as [|x l IH]; auto.
    inversion N; auto.
  - intros a A. pose proof (in_map shape _ _ A) as B. rewrite E in B. apply in_app_or in B.
    destruct B as [B|B]; apply in_map_iff in B; destruct B as (b & E' & I);
      unfold shape in E'; injection E' as Fn S; rewrite <- S, <- Fn.
    + rewrite (proj1 (Forall_forall _ _) Empty _ I). split; [constructor|contradiction].
    + destruct (H b (in_or_app _ _ _ (or_intror I))) as [D P]. split; auto.
      intros d h L. destruct (P d h L). split; [assumption|lia].
Qed.
Lemma cut md g i v a cs m fuel t : good md g (a::map fst cs) -> (g <= epoch m)%nat ->
  unwind i v a cs m fuel = Continue t -> coherent md t.
Proof.
  revert a m. induction cs as [|[p pd] rest IH]; intros a m H G; cbn [unwind];
    destruct (find _ _) as [[d h]|].
  all: try (intro X; injection X as <-; match goal with |- coherent _ ?s =>
    apply (shrink md g (epoch m) _ (active s) G H) end;
    exists []; eexists; exists []; split; [reflexivity|split; [reflexivity|constructor]]).
  all: destruct (invalidate_locals (fr_locals (running a)) (heap m)) as [u|]; try discriminate.
  refine (IH p (Store u (epoch m)) _ G). eapply shrink; [apply Nat.le_refl|exact H|].
  exists [a],(p::map fst rest),[]. repeat split; constructor.
Qed.
Lemma prune {A B} (f : A -> B) (p : A -> bool) l tail :
  NoDup (map f l ++ tail) -> NoDup (map f (filter p l) ++ tail).
Proof.
  induction l as [|a l IH]; simpl; auto. intro H. inversion H as [|? ? N D]; subst.
  destruct (p a); simpl; auto. constructor; [|auto]. intro E. apply N. apply in_app_or in E.
  apply in_or_app. destruct E as [E|E]; auto. left. apply in_map_iff in E as (x & <- & I).
  apply in_map. now apply filter_In in I as [I _].
Qed.
Lemma replace_key d l tail : NoDup (map addr (keys l) ++ tail) ->
  match lookup d l with
  | Some h => ~ In (addr (token h)) (map addr (keys (filter (fun p => negb (name_eqb d (fst p))) l)) ++ tail)
  | None => True end.
Proof.
  unfold keys. rewrite !map_map. induction l as [|[n h] l IH]; simpl; auto.
  intro H. inversion H as [|? ? N D]; subst. destruct (name_eqb d n) eqn:E.
  - intro M. apply N. apply in_app_or in M. apply in_or_app. destruct M as [M|M]; auto.
    left. apply in_map_iff in M as (x & Eq & I). apply filter_In in I as [I _].
    apply in_map_iff. now exists x.
  - specialize (IH D). destruct (lookup d l) as [x|] eqn:L; simpl; auto.
    intros [A|B]; [|contradiction]. apply N. rewrite A. apply in_or_app. left.
    apply in_map_iff. exists (d,x). split; [reflexivity|]. clear -L.
    induction l as [|[n h] l IH]; simpl in L; try discriminate.
    destruct (name_eqb d n) eqn:F; [apply term_eqb_eq in F; subst; injection L as <-; now left|right; auto].
Qed.

Definition points md s := forall b d k v rest j,
  fr_at (running (current s)) = Exec b (Let d W (Setjmp k) [v;Const 0]::rest) j ->
  site_valid md (fr_fn (running (current s))) d (Exec b rest j).
Lemma saved_good md loan ge s base t : coherent md s -> points md s -> grant loan s base ->
  first ge s base = Continue t -> coherent md t.
Proof.
  intros [D P] At V. unfold grant in V. unfold first. cbv zeta.
  destruct (fr_doomed _) ; try discriminate.
  destruct (fr_at _) as [| |b [|ins rest] j] eqn:F; try discriminate.
  destruct ins; try discriminate. destruct k; try discriminate. destruct o; try discriminate.
  destruct args0 as [|v [|[|[| |]|] [|? ?]]]; try discriminate.
  destruct (value_x _ _ _ _) as [[|p|]|]; try discriminate.
  specialize (At _ _ _ _ _ _ F).
  change (NoDup (ids (active s))) in D. unfold ids,active in D. cbn [flat_map] in D. rewrite map_app in D.
  pose proof (replace_key d _ _ D) as New.
  pose proof (P _ (or_introl eq_refl)) as [Names Valid].
  destruct (lookup d (sites (current s))) as [old|] eqn:Look;
    destruct (store_res _ _ _ _ _) as [[[| |] m]|]; try discriminate;
    intro R; injection R as <-.
  all: match goal with |- coherent _ ?u => change (good md (epoch (memory u)) (active u)) end;
    unfold good,ids,active,put; cbn [current sites memory epoch older flat_map app keys map snd token addr];
    split; [constructor; rewrite map_app; [|unfold keys in D; rewrite map_map in D; rewrite map_map; now apply prune]|].
  - exact New.
  - intros a [<-|I]; [|apply P; now right]. cbn [sites running assign fr_fn]. split.
    + constructor.
      * intros H. apply in_map_iff in H as ([xx y] & Eq & In). cbn in Eq. subst xx.
        apply filter_In in In as [_ B]. cbn in B. unfold name_eqb in B. now rewrite term_eqb_refl in B.
      * specialize (prune fst (fun p : name * image => negb (name_eqb d (fst p))) (sites (current s)) []) as L.
        rewrite !app_nil_r in L. auto.
    + intros n h [[= <- <-]|I]; [|apply filter_In in I as [I _]; auto].
      split; [exact At|]. apply (proj2 (Valid d old ltac:(clear -Look; revert Look;
        induction (sites (current s)) as [|[n h] l IH]; cbn; try discriminate;
        destruct (name_eqb d n) eqn:K; [apply term_eqb_eq in K; subst; intros E; injection E as <-; now left|auto]))).
  - destruct V as (_&_&_&V). intros I. apply in_app_or in I. destruct I as [I|I].
    + apply in_map_iff in I as (i & E & I). apply in_map_iff in I as (h & <- & I).
      apply filter_In in I as [I _]. eapply V; [left; right; exists (current s); split; [left; reflexivity|right; exists h; auto]|exact E].
    + apply in_map_iff in I as (i & E & I). apply in_flat_map in I as (a & A & I).
      apply in_map_iff in I as (h & <- & I). eapply V; [left; right; exists a; split; [now right|right; exists h; auto]|exact E].
  - intros a [<-|I].
    + cbn [sites running assign fr_fn]. split.
      * constructor.
        -- intros H. apply in_map_iff in H as ([xx y] & Eq & In). cbn in Eq. subst xx.
           apply filter_In in In as [_ B]. cbn in B. unfold name_eqb in B. now rewrite term_eqb_refl in B.
        -- specialize (prune fst (fun p : name * image => negb (name_eqb d (fst p))) (sites (current s)) []) as L.
           rewrite !app_nil_r in L. auto.
      * intros n h [Eq|I]; [injection Eq as <- <-; split; [exact At|apply Nat.lt_succ_diag_r]|].
        apply filter_In in I as [I _]. destruct (Valid n h I). split; [assumption|lia].
    + destruct (P a (or_intror I)) as [U L]. split; auto. intros n h X. destruct (L n h X). split; [assumption|lia].
Qed.

(** We assume that a core step pushes or pops whole frames. [follow] needs
    the same fact to put each table back on its own frame. Nothing here
    proves it of [Semantics.step]. *)
Definition core_discipline ge s := forall c t,
  (step ge (erase s) = Next c \/ exists q k b, step ge (erase s) = Fresh q k /\ c = k b) ->
  follow s c = Continue t -> stack_change (active s) (active t).
Theorem coherent_transition md E loan ge s t : coherent md s -> points md s -> core_discipline ge s ->
  transition E loan ge s (Continue t) -> coherent md t.
Proof.
  intros H P C T. change (good md (epoch (memory t)) (active t)).
  assert (Step : forall c, (step ge (erase s) = Next c \/ exists q k b, step ge (erase s) = Fresh q k /\ c = k b) ->
    follow s c = Continue t -> coherent md t).
  { intros c R J. refine (shrink md (epoch (memory s)) _ _ (active t) _ H (C c t R J)).
    unfold follow in J. cbv zeta in J. repeat match type of J with context [match ?x with _ => _ end] =>
      destruct x; try discriminate end; injection J as <-; apply Nat.le_refl. }
  inversion T; subst.
  - unfold ordinary in *. destruct (at_setjmp _); [discriminate|]. destruct (step ge (erase s)) eqn:A; try discriminate.
    + eapply Step; [left; reflexivity|eassumption].
    + match goal with X : finish _ ?o = _ |- _ => destruct o; cbn [finish fault] in X;
        try discriminate; destruct (invalidate_locals (fr_locals (running (current s))) (heap (memory s))); discriminate end.
  - eapply Step; [right; do 3 eexists; split; [eassumption|reflexivity]|eassumption].
  - eapply saved_good; eassumption.
  - match goal with Acc : accepted _ _ _ _ _ _ ?o ?m, R : receive _ _ _ _ = _ |- _ =>
      destruct Acc as [_ [[G _] _]]; destruct o; cbn [receive] in R; try discriminate end.
    + match goal with R : context [returned_env ?d ?o ?e] |- _ => destruct (returned_env d o e); try discriminate;
        injection R as <- end.
      eapply shrink; [exact G|exact H|]. exists [],(active s),[]. repeat split; constructor.
    + eapply cut; [exact H|exact G|eassumption].
Qed.

(** ## Small runs

    These programs show that the rules can be used. The first jumps within
    one function and returns five. The second calls into another file,
    which jumps back past the call and returns 513. *)
Definition arena_base := 131072.
Module Examples.
Import IRNotation.
Definition direct := ir_fn{ "export" "test"(P %"b") -> (RClass W) {
  @"start": %"r" : W = (Setjmp SjUnderscore) %"b", #0 => br %"r" ? "done" : "invoke";
  @"invoke": call void $"_longjmp"(P %"b", W #5) => unreachable;
  @"done": => ret %"r" } }.
Definition protect := ir_fn{ "export" "protect"(P %"b", P %"fn") -> (RClass W) {
  @"start": %"r" : W = (Setjmp SjUnderscore) %"b", #0 => br %"r" ? "done" : "invoke";
  @"invoke": %"q" : F = CheckFunction %"fn"; rawcall void %"q"(P %"b") => ret #99;
  @"done": => ret %"r" } }.
Definition callback := ir_fn{ "export" "cb"(P %"cell") -> RVoid {
  @"start": call void $"_longjmp"(P %"cell", W #513) => unreachable } }.
Definition fp := mkPtr 8192 (Fn (fn_name callback)).
Definition here := mkGenv [IFunc direct] [] free_res.
Definition caller := mkGenv [IFunc protect] [(fn_name callback,fp)] free_res.
Definition callee := mkGenv [IFunc callback] [] free_res.
Definition imports : links := fun _ n => if name_eqb n (fn_name callback) then Some (callee,callback) else None.
Definition E := linked imports (libc (fun _ n => n = TAtom "_longjmp")) 1%nat.
Definition cell := mkPtr 256 (Obj (Oid 256 0)).
Definition seed := Store (mkMem (fun a => if a =? 264 then 93 else 0) [mkRegion (Oid 256 0) 272 Heap Live]
                         (fun _ => CNone) (fun _ => None)) O.
Definition tok := Oid arena_base O.
Definition published := Store (store_aux (store_bytes (heap seed) 256 8 arena_base) 256 (Special JumpBuffer tok)) 1%nat.
Definition none (_ : oid) := False.
Definition k_jump arg n := Site (TAtom "_longjmp") CVoid [Arg P (Tmp (TAtom arg));Arg W (Const n)]
  (Exec (if String.eqb arg "b" then TAtom "invoke" else TAtom "start") [] JUnreachable).
Definition k_cb := Site (fn_name callback) CVoid [Arg P (Tmp (TAtom "b"))] (Exec (TAtom "invoke") [] (JRet (Const 99))).
Definition start f xs := State (Act (mkFrame f xs [] None (Enter (TAtom "start") None)) []) [] seed (-1).
Definition one := start direct [(TAtom "b",WPtr cell)].
Definition two := start protect [(TAtom "fn",WPtr fp);(TAtom "b",WPtr cell)].
Definition child := State (Act (mkFrame callback [(TAtom "cell",WPtr cell)] [] None
  (Enter (TAtom "start") None)) []) [] published (-1).
Example entries : entry direct [WPtr cell] seed (-1) = Some one /\
  entry protect [WPtr cell;WPtr fp] seed (-1) = Some two /\ entry callback [WPtr cell] published (-1) = Some child.
Proof. split; [reflexivity|split; reflexivity]. Qed.
Definition after := Exec (TAtom "start") [] (ir{ br %"r" ? "done" : "invoke" }).
Example validated_sites : site_valid [IFunc direct] direct (TAtom "r") after /\
  site_valid [IFunc protect] protect (TAtom "r") after /\ Validate.valid [IFunc callback] = Some true.
Proof.
  split; [|split; [|vm_compute; reflexivity]].
  all: unfold site_valid; split; [vm_compute; reflexivity|].
  all: split; [left; reflexivity|]; split; [reflexivity|];
    match goal with |- context [fn_blocks ?f] => exists (hd (mkBlock (TAtom "") [] [] JUnreachable) (fn_blocks f)),
      [],[],SjUnderscore,(Tmp (TAtom "b")) end;
    repeat split; try (left; reflexivity); try reflexivity.
Qed.

Lemma accept_jump (F : effect) loan ge k xs n : 0 <= n < 2^32 ->
  F loan ge k xs published (JumpTo tok n) published ->
  accepted F loan ge k xs published (JumpTo tok n) published.
Proof.
  intros N H. split; [exact H|]. split.
  - unfold rows. split; [apply Nat.le_refl|]. split.
    + intros i [ (a & r & _ & _ & _ & _ & _ & A) | A ] G.
      * change ((if a =? 256 then Special JumpBuffer tok else CNone) = Special JumpBuffer i) in A.
        destruct (a =? 256); [injection A as A; subst i; inversion G|discriminate].
      * subst i. inversion G.
    + split; [|split; [intros; now left|intros; congruence]].
      intros i [S|E] _; [now right|]. subst i. right.
      exists 256,(mkRegion (Oid 256 O) 272 Heap Live). split; [left; reflexivity|]. vm_compute. easy.
  - split; [auto|]. split; [auto|]. split; [apply Nat.lt_0_succ|exact N].
Qed.

Ltac take_core := match goal with |- transition ?e ?l ?g ?s _ => apply (core e l g s); discriminate end.
Ltac take_save := match goal with |- transition ?e ?l ?g ?s _ => apply (save e l g s arena_base) end.
Ltac take_call k xs n := match goal with |- transition ?e ?l ?g ?s _ =>
  apply (outside e l g s k xs (JumpTo tok n) published) end.
Ltac next_state r := let v := eval cbv -[store_aux store_bytes] in r in
  match v with Continue ?mid => apply more with (u:=mid) end.
Ltac advance := match goal with |- runs _ _ ?g ?s _ _ => next_state (ordinary g s); [take_core|] end.
Ltac next_call k n := match goal with |- runs _ _ _ ?s _ _ => next_state (receive s k (JumpTo tok n) published) end.
Ltac start_save := advance; match goal with |- runs _ _ ?g ?s _ _ =>
  next_state (first g s arena_base) end; [take_save;
  [unfold grant; cbn [current sites lookup]; unfold vacant;
   split; [vm_compute; easy|]; split; [reflexivity|]; split;
   [intros r [<-|[]] _; vm_compute; intuition discriminate|
    intros i [ [ [] | (a & [<-|[]] & [(n & b & I)|(h & [] & _)])] | (b & r & _ & _ & _ & _ & _ & A) ];
    [simpl in I; intuition discriminate|discriminate]]|discriminate]|]; advance; advance.
Ltac leaf_call k n := take_call k constr:([WPtr cell; WInt n]) n;
  [reflexivity|apply accept_jump; [vm_compute; easy|]; split; [reflexivity|]; split; [reflexivity|];
   split; [reflexivity|]; exists cell,n; split; reflexivity|discriminate].
Ltac finish_run := advance; advance; apply last; take_core.
Example direct_run : runs E none here one (Normal (Ret (WInt 5))) published.
Proof. start_save. next_call (k_jump "b" 5) 5. leaf_call (k_jump "b" 5) 5. finish_run. Qed.
Example child_escape loan : runs (linked imports (libc (fun _ n => n = TAtom "_longjmp")) O)
  loan callee child (JumpTo tok 513) published.
Proof. advance. apply last. leaf_call (k_jump "cell" 513) 513. Qed.
Example linked_callback loan : accepted E loan caller k_cb [WPtr cell] published (JumpTo tok 513) published.
Proof.
  apply accept_jump; [vm_compute; easy|]. split; [reflexivity|]. split; [reflexivity|].
  exists child,(-1),(JumpTo tok 513). split; [lia|]. split; [reflexivity|].
  split; [apply child_escape|reflexivity].
Qed.
Example callback_run : runs E none caller two (Normal (Ret (WInt 513))) published.
Proof.
  start_save. advance. next_call k_cb 513.
  - take_call k_cb constr:([WPtr cell]) constr:(513);
      [reflexivity|apply linked_callback|discriminate].
  - finish_run.
Qed.

Definition local i := Act (mkFrame callback [] [(TAtom "slot",Some i)] None (Exec (TAtom "start") [] JRetVoid)) [].
Definition pd := mkPending CVoid None.
Definition young := Oid 144 3.
Definition middle := Oid 128 2.
Definition owner := Act (running (current one)) [(TAtom "r",Image tok (fr_env (running (current one))) after)].
Definition nested := let m := heap published in
  let m' := mkMem (m_bytes m) (mkRegion young 152 Stack Live :: mkRegion middle 136 Stack Live ::
    mkRegion (Oid 128 1) 128 Stack Freed :: m_regions m) (m_aux m) (atomic_address m) in
  unwind tok 0 (local young) [(local middle,pd);(owner,pd);(current child,pd)] (Store m' 1) 5.
Example drops_two : match nested with
  | Continue s => older s = [(current child,pd)] /\
    lookup (TAtom "r") (fr_env (running (current s))) = Some (WInt 1) /\
    map (fun i => object_region i (m_regions (heap (memory s)))) [young;middle;Oid 128 1] =
     map (@Some region) [mkRegion young 144 Stack Freed;mkRegion middle 128 Stack Freed;mkRegion (Oid 128 1) 128 Stack Freed]
  | _ => False end.
Proof. repeat split; reflexivity. Qed.
Definition other := mkPtr 264 (Obj (Oid 256 O)).
Definition again := State (Act (mkFrame direct [(TAtom "b",WPtr other)] [] None
  (Exec (TAtom "start") (ir[ %"r" : W = (Setjmp SjUnderscore) %"b", #0 ])
    (ir{ br %"r" ? "done" : "invoke" }))) (sites owner)) [] published 4.
Example latest_alias : grant none again 999 /\ match first here again 999 with
  | Continue s => request (heap (memory s)) cell 7 = Some (JumpTo tok 7) /\
      request (heap (memory s)) other 7 = Some (JumpTo tok 7) /\ epoch (memory s) = 1%nat /\
      match receive s k_cb (JumpTo tok 7) (memory s) with
      | Continue t => lookup (TAtom "b") (fr_env (running (current t))) = Some (WPtr other)
      | _ => False end
  | _ => False end.
Proof. split; [exact I|repeat split; reflexivity]. Qed.
Example retirement : ~ retired none child tok /\
  retired none (State (current child) [] (Store (heap seed) 1) 0) tok /\
  oid_eqb tok (Oid arena_base 1) = false.
Proof.
  split.
  - intros [_ No]. apply No. exists 256,(mkRegion (Oid 256 O) 272 Heap Live).
    split; [left; reflexivity|]. vm_compute. easy.
  - split; [|reflexivity]. split.
    + intros [[]|(a & [<-|[]] & [(n&b&[H|[]])|(h&[]&_)])]. discriminate.
    + intros (a&r&_&_&_&_&_&A). discriminate.
Qed.
End Examples.

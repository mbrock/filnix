(** The IR keeps the value of every [[temporary]] in an environment
    indexed by name. The compiled function keeps those values in seven
    registers and in the slots of its [[frame]], and two temporaries
    share a register or a slot when they are never live together. This
    file defines an execution of the IR in which every temporary is
    read from its home and written to its home.

    A located program is the IR function itself together with a
    placement of its names. The instructions keep their IR meaning.
    One step reads an environment from the homes, runs the IR's own
    [step] on it and writes the results back. The proof
    that register allocation is correct then needs no case analysis on
    instructions, and the proof that instruction selection is correct
    never mentions a name.

    The homes hold IR values. A pointer occupies two homes, one for
    its address and one for its [[capability]]. The machine words that
    represent these values, the object headers and the shadow memory
    belong to the instruction selection proofs. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.
From Backend Require Import Regs.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate Single.
Import ListNotations.
Local Open Scope list_scope.

(** ## Homes and cells

    The allocator gives a temporary one of seven registers or a slot
    in the frame. The emitter leaves some temporaries without any
    machine location. A [[proof]] exists only as the outcome of a
    branch. A fused address calculation leaves its result in a scratch
    register. We give each of these a ghost home, so the located run
    still has a value for every name the IR reads. *)

(** A [home] is a callee's register, a frame slot named by its
    offset below the frame pointer, or a ghost that belongs to one
    temporary. A pointer whose address is a ghost keeps its
    capability in the second ghost of the same name. *)
Inductive home : Type :=
| HReg (r : hreg)
| HSlot (off : Z)
| HGhost (n : name) (lower : bool).

(** A [cell] is the content of one home. The address of a pointer is
    an integer word, and its capability sits in a separate cell. *)
Inductive cell : Type :=
| CWord (x : word)
(** A write of class W defines only the low 32 bits of the home.
    Single precision floats do not use this representation. *)
| CNarrow (i : Z)
| CCap (c : cap).

(** A [store] gives the content of every home of one function
    invocation. *)
Definition store : Type := home -> cell.

(** A [placement] lists the temporaries of a function with their
    classes and assigns each one a home. A temporary of class `P`
    also has a home for its capability. Two temporaries may have the
    same home. *)
Record placement : Type := mkPlacement {
  pm_temps : list (name * class);
  pm_home : name -> home;
  pm_lower : name -> home
}.

(** Reading a temporary of class `P` joins the integer in its address
    home with the capability in its lower home. Only a temporary of
    class W can read a narrow cell, even when a dead temporary of
    another class shares its home. *)
Definition read_temp (pm : placement) (st : store) (n : name) (k : class)
  : option word :=
  match k with
  | W =>
      match st (pm_home pm n) with
      | CNarrow i => Some (WInt i)
      | _ => None
      end
  | P =>
      match st (pm_home pm n), st (pm_lower pm n) with
      | CWord (WInt a), CCap c => Some (WPtr (mkPtr a c))
      | _, _ => None
      end
  | _ =>
      match st (pm_home pm n) with
      | CWord x => Some x
      | _ => None
      end
  end.

(** The [view] of a store is the environment that binds every
    temporary to the value read from its home. A temporary that is
    dead has whatever value its home holds now. *)
Definition view (pm : placement) (st : store) : env :=
  flat_map (fun nk => match read_temp pm st (fst nk) (snd nk) with
                      | Some x => [(fst nk, x)]
                      | None => []
                      end) (pm_temps pm).

(** A temporary [occupies] its home, and a pointer also occupies the
    home of its capability. *)
Definition occupies (pm : placement) (n : name) (k : class) (h : home) : Prop :=
  h = pm_home pm n \/ (k = P /\ h = pm_lower pm n).

(** ## Layouts

    A step of compiled code can destroy homes that the IR step does
    not mention. A runtime call overwrites the caller-saved registers.
    The code that fetches a global's address or passes arguments uses
    slots of its own. A [layout] records which homes each step may
    lose, and at which moment. *)

(** A [layout] places the temporaries of every function and names the
    homes a step can lose. An instruction can lose [lo_before] homes
    before it reads its operands and [lo_during] homes between its
    reads and the writes of its results. An edge that polls loses the
    [lo_poll] homes after the phi nodes of its target are bound. A
    caller loses the [lo_return] homes while its callee runs. *)
Record layout : Type := mkLayout {
  lo_place : func -> placement;
  lo_before : func -> inst -> home -> Prop;
  lo_during : func -> inst -> home -> Prop;
  lo_poll : func -> home -> Prop;
  lo_return : func -> home -> Prop
}.

(** A store [loses] a set of homes when every home outside the set
    has its old content. A lost home can hold any cell. *)
Definition loses (lost : home -> Prop) (st st' : store) : Prop :=
  forall h, ~ lost h -> st' h = st h.

(** An instruction must write its result even when its home happened
    to hold the right value before the instruction ran. A runtime
    call in the meantime may have overwritten that register. We also
    write any other name whose binding the IR step changed. *)
Definition writes (pm : placement) (defs : list name) (e e' : env) (st st' : store) : Prop :=
  let written n := In n defs \/ lookup n e' <> lookup n e in
  (forall n k, In (n, k) (pm_temps pm) -> written n ->
     read_temp pm st' n k = lookup n e') /\
  (forall h, (forall n k, In (n, k) (pm_temps pm) -> written n ->
                ~ occupies pm n k h) ->
     st' h = st h).

(** A store has [loaded] an environment when every temporary the
    environment binds reads its value. The entry sequence establishes
    this for the parameters. *)
Definition loaded (pm : placement) (e : env) (st : store) : Prop :=
  forall n k x, In (n, k) (pm_temps pm) -> lookup n e = Some x ->
    read_temp pm st n k = Some x.

(** ## Located configurations

    A located configuration has the shape of an IR configuration. Each
    frame carries a store where the IR frame carries an environment.
    The memory, the fuel, the stack locals and the program points are
    the IR's own. *)

Record lframe : Type := mkLFrame {
  lf_fn : func;
  lf_store : store;
  lf_locals : list (name * option oid);
  lf_doomed : option reason;
  lf_at : point
}.

Record lconfig : Type := mkLConfig {
  lc_frame : lframe;
  lc_callers : list (lframe * pending);
  lc_mem : mem;
  lc_fuel : Z
}.

(** The IR frame that a located frame denotes binds every temporary
    to the value in its home. *)
Definition frame_of (lo : layout) (lf : lframe) : frame :=
  mkFrame (lf_fn lf) (view (lo_place lo (lf_fn lf)) (lf_store lf))
          (lf_locals lf) (lf_doomed lf) (lf_at lf).

Definition callers_of (lo : layout) (cs : list (lframe * pending))
  : list (frame * pending) :=
  map (fun fp => (frame_of lo (fst fp), snd fp)) cs.

Definition config_of (lo : layout) (l : lconfig) : config :=
  mkConfig (frame_of lo (lc_frame l)) (callers_of lo (lc_callers l))
           (lc_mem l) (lc_fuel l).

(** A located frame takes its function, locals and program point
    from an IR frame and its values from a store. *)
Definition placed (fr : frame) (st : store) : lframe :=
  mkLFrame (fr_fn fr) st (fr_locals fr) (fr_doomed fr) (fr_at fr).

Definition with_store (lf : lframe) (st : store) : lframe :=
  mkLFrame (lf_fn lf) st (lf_locals lf) (lf_doomed lf) (lf_at lf).

(** ## Which homes a step loses

    The program point decides what a step can lose. An instruction
    consults the layout. Entering a block along an edge that polls
    loses the poll set after the phi nodes are bound, because the
    emitted edge moves the phi values first and tests the poll flag
    second. *)

Definition jump_targets (j : jump) : list target :=
  match j with
  | JGoto t => [t]
  | JBranch _ t1 t2 => [t1; t2]
  | _ => []
  end.

(** Some edge from the block [from] to the block l polls. *)
Definition polls_into (f : func) (from l : name) : bool :=
  match find_block from (fn_blocks f) with
  | Some b =>
      existsb (fun t => match t with
                        | Poll l' => name_eqb l' l
                        | To _ => false
                        end) (jump_targets (b_jump b))
  | None => false
  end.

Definition nothing : home -> Prop := fun _ => False.

Definition lost_before (lo : layout) (f : func) (pt : point) : home -> Prop :=
  match pt with
  | Exec _ (i :: _) _ => lo_before lo f i
  | _ => nothing
  end.

Definition lost_during (lo : layout) (f : func) (pt : point) : home -> Prop :=
  match pt with
  | Exec _ (i :: _) _ => lo_during lo f i
  | _ => nothing
  end.

Definition lost_after (lo : layout) (f : func) (pt : point) : home -> Prop :=
  match pt with
  | Enter l (Some from) => if polls_into f from l then lo_poll lo f else nothing
  | _ => nothing
  end.

(** ## The step relation

    A located step runs the IR's [step_rel] on the configuration that
    the homes denote. Three rules say where the result goes. A step
    inside one function writes the current store. A call suspends the
    current frame and loads the parameters of the callee. A return
    writes the results into the store of the caller. *)

(** A local step binds the argument snapshot, the incoming block's
    [[phi]] results or the current instruction's destinations. A call
    instead leaves its destinations in the pending record until return. *)
Definition point_defs (f : func) (pt : point) : list name :=
  match pt with
  | Snapshot _ _ => [va_snapshot]
  | Enter l _ =>
      match find_block l (fn_blocks f) with
      | Some b => map Single.phi_name (b_phis b)
      | None => []
      end
  | Exec _ (i :: _) _ => map fst (Validate.inst_temp_defs i)
  | Exec _ [] _ => []
  end.

Inductive lstep (ge : genv) (lo : layout) : lconfig -> lconfig -> Prop :=
| lstep_local lf callers m fuel s0 c' s1 s2 s3 :
    let f := lf_fn lf in
    let pm := lo_place lo f in
    loses (lost_before lo f (lf_at lf)) (lf_store lf) s0 ->
    step_rel ge (config_of lo (mkLConfig (with_store lf s0) callers m fuel)) c' ->
    c_callers c' = callers_of lo callers ->
    loses (lost_during lo f (lf_at lf)) s0 s1 ->
    writes pm (point_defs f (lf_at lf)) (view pm s0) (fr_env (c_frame c')) s1 s2 ->
    loses (lost_after lo f (lf_at lf)) s2 s3 ->
    lstep ge lo (mkLConfig lf callers m fuel)
          (mkLConfig (placed (c_frame c') s3) callers (c_mem c') (c_fuel c'))
| lstep_call lf callers m fuel s0 c' suspended pd st :
    let f := lf_fn lf in
    loses (lost_before lo f (lf_at lf)) (lf_store lf) s0 ->
    step_rel ge (config_of lo (mkLConfig (with_store lf s0) callers m fuel)) c' ->
    c_callers c' = (suspended, pd) :: callers_of lo callers ->
    loaded (lo_place lo (fr_fn (c_frame c'))) (fr_env (c_frame c')) st ->
    lstep ge lo (mkLConfig lf callers m fuel)
          (mkLConfig (placed (c_frame c') st)
                     ((placed suspended s0, pd) :: callers)
                     (c_mem c') (c_fuel c'))
| lstep_return lf caller pd callers m fuel c' s1 s2 :
    let pm := lo_place lo (lf_fn caller) in
    step_rel ge (config_of lo (mkLConfig lf ((caller, pd) :: callers) m fuel)) c' ->
    c_callers c' = callers_of lo callers ->
    loses (lo_return lo (lf_fn caller)) (lf_store caller) s1 ->
    writes pm (Single.result_names (pd_res pd)) (view pm (lf_store caller)) (fr_env (c_frame c')) s1 s2 ->
    lstep ge lo (mkLConfig lf ((caller, pd) :: callers) m fuel)
          (mkLConfig (placed (c_frame c') s2) callers (c_mem c') (c_fuel c')).

Definition lreachable (ge : genv) (lo : layout) : lconfig -> lconfig -> Prop :=
  clos_refl_trans lconfig (lstep ge lo).

(** A located configuration is final when the IR configuration it
    denotes stops. An instruction that loses homes before its reads
    stops with the outcome computed after the loss. *)
Definition lfinal (ge : genv) (lo : layout) (l : lconfig) (o : outcome) : Prop :=
  let lf := lc_frame l in
  exists s0, loses (lost_before lo (lf_fn lf) (lf_at lf)) (lf_store lf) s0 /\
    final ge (config_of lo (mkLConfig (with_store lf s0) (lc_callers l)
                                      (lc_mem l) (lc_fuel l))) o.

(** ## First facts

    These lemmas restate the definitions in the form the refinement
    proofs use. A located step always has an IR step underneath it,
    and the memory and fuel of the result are the IR's. *)

Lemma loses_same lost st : loses lost st st.
Proof. intros h _. reflexivity. Qed.

Lemma loses_nothing st st' : loses nothing st st' -> forall h, st' h = st h.
Proof. intros Same h. apply Same. intros []. Qed.

Lemma writes_same pm e st : writes pm [] e e st st.
Proof.
  split.
  - intros n k _ [[]|Changed]. now contradiction Changed.
  - reflexivity.
Qed.

(** Every destination reads its IR value immediately after the write,
    regardless of what the step lost during execution. A subsequent
    poll preserves that value if it spares the destination's homes. *)
Lemma lstep_local_defined ge lo l l' :
  lstep ge lo l l' -> lc_callers l' = lc_callers l ->
  let lf := lc_frame l in
  let f := lf_fn lf in
  let pt := lf_at lf in
  let pm := lo_place lo f in
  exists s0 c' s2,
    loses (lost_before lo f pt) (lf_store lf) s0 /\
    step_rel ge (config_of lo (mkLConfig (with_store lf s0) (lc_callers l) (lc_mem l) (lc_fuel l))) c' /\
    l' = mkLConfig (placed (c_frame c') (lf_store (lc_frame l'))) (lc_callers l) (c_mem c') (c_fuel c') /\
    loses (lost_after lo f pt) s2 (lf_store (lc_frame l')) /\
    forall n k, In (n,k) (pm_temps pm) -> In n (point_defs f pt) ->
      read_temp pm s2 n k = lookup n (fr_env (c_frame c')) /\
      ((forall h, occupies pm n k h -> ~ lost_after lo f pt h) ->
        read_temp pm (lf_store (lc_frame l')) n k = lookup n (fr_env (c_frame c'))).
Proof.
  intros [lf callers m fuel s0 c' s1 s2 s3 f pm Before Step _ _ [Write _] After
         |lf callers m fuel s0 c' suspended pd st f Before Step _ _
         |lf caller pd callers m fuel c' s1 s2 pm Step _ _ _] Same.
  2,3: apply (f_equal (@List.length _)) in Same; simpl in Same; lia.
  exists s0, c', s2. split; [exact Before|]. split; [exact Step|]. split; [reflexivity|].
  split; [exact After|]. intros n k I Def. specialize (Write n k I (or_introl Def)).
  split; [exact Write|]. intros Safe. rewrite <- Write.
  change (read_temp pm s3 n k = read_temp pm s2 n k).
  change (forall h, occupies pm n k h -> ~ lost_after lo f (lf_at lf) h) in Safe.
  pose proof (After _ (Safe _ (or_introl eq_refl))) as Addr.
  destruct k; unfold read_temp; rewrite Addr; try reflexivity.
  now rewrite (After _ (Safe _ (or_intror (conj eq_refl eq_refl)))).
Qed.

Lemma lstep_underneath ge lo l l' :
  lstep ge lo l l' ->
  exists s0 c',
    loses (lost_before lo (lf_fn (lc_frame l)) (lf_at (lc_frame l)))
          (lf_store (lc_frame l)) s0 /\
    step_rel ge (config_of lo (mkLConfig (with_store (lc_frame l) s0) (lc_callers l)
                                         (lc_mem l) (lc_fuel l))) c' /\
    lc_mem l' = c_mem c' /\ lc_fuel l' = c_fuel c' /\
    lf_fn (lc_frame l') = fr_fn (c_frame c') /\
    lf_at (lc_frame l') = fr_at (c_frame c').
Proof.
  intros [lf callers m fuel s0 c' s1 s2 s3 f pm Before Step _ _ _ _
         |lf callers m fuel s0 c' suspended pd st f Before Step _ _
         |lf caller pd callers m fuel c' s1 s2 pm Step _ _ _].
  - exists s0, c'. cbn. repeat split; try reflexivity; assumption.
  - exists s0, c'. cbn. repeat split; try reflexivity; assumption.
  - exists (lf_store lf), c'. destruct lf. cbn in *.
    repeat split; try reflexivity; try assumption; apply loses_same.
Qed.

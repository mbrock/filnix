(** When a function returns an integer, it leaves the result in RDX.
    The caller still has to copy it to the register that
    will hold it. We use the program counter to tell when that copy
    is pending and when the caller can use the result. *)

From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Amd64Step Plan Layout Regs Amd64Memory Amd64Word Amd64Machine Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64File Located LocatedAllocation Gimso
  SelectLayout SelectFile SelectRep SelectFragment SelectEntry SelectCall SelectDriver
  SelectStack SelectReturn SelectMoves.
From Backend Require SelectSuspended SelectRuntime SelectHomes SelectInstall SelectRetained.
Import ListNotations.
Local Open Scope Z_scope.

(** Only cuts require an active frame. A getter may temporarily put
    its stack pointer sixteen bytes below the limit inside a segment.
    The caller's return word and every older frame lie above the
    private slots that a local instruction can change. *)
Definition callers_linked w outer s u :=
  let head := top_link s s in
  forall p o, SelectRuntime.frame_chain u head (SelectRuntime.word_at u (head+8)) p o ->
    stack s + 8 <= p /\ (p+16 <= tls s \/ tls s+24 <= p) /\ SelectRuntime.listed w o (SelectRuntime.word_at u o) /\
    (p+16 <= stack outer \/ SelectRuntime.linked_frame outer (SelectRuntime.saved_origin outer) p o).

Lemma higher_chain md outer cs s u ls v : chain md outer cs s u ls ->
  (forall p, stack s <= p -> bytes v p = bytes u p) -> chain md outer cs s v ls.
Proof.
  intro Chain. induction Chain as [u|lf pd cs parent before t addr u ls pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Base Regs Keep Args Bounds Link]; [constructor|].
  rewrite pushed_stack by lia. intro Same. eapply chain_cons; try eassumption.
  - apply IH. intros. apply Same. lia.
  - intros p Word i I. specialize (Keep p Word i I). specialize (Bounds p Word). rewrite Same by lia. exact Keep.
  - intros x X. rewrite Same by lia. now apply Args.
Qed.

Lemma keep_links w md c s u v : SelectRuntime.ready w md c ->
  callers_linked w (call_machine c) s u -> private_change (call_machine c) u v ->
  (forall p, stack s + 8 <= p -> p < tls s+16 \/ tls s+24 <= p -> bytes v p = bytes u p) -> callers_linked w (call_machine c) s v.
Proof.
  intros Ready Old Private Same. unfold callers_linked in *. set (head := top_link s s) in *.
  assert (Word : forall p, stack s + 8 <= p -> (p+8 <= tls s \/ tls s+24 <= p) -> SelectRuntime.word_at v p = SelectRuntime.word_at u p).
  { intros p H Away. apply read_at_agree. intros i I. cbn in I. apply Same; lia. }
  assert (Lift : forall p o, SelectRuntime.frame_chain v head (SelectRuntime.word_at v (head+8)) p o ->
    SelectRuntime.frame_chain u head (SelectRuntime.word_at u (head+8)) p o).
  { intros p o C. induction C as [Nonzero|p o C IH Nonzero].
    - pose proof (SelectRuntime.current u head (SelectRuntime.word_at u (head+8)) Nonzero) as First.
      rewrite Word by (destruct (Old _ _ First) as (Hi & Sep & _); lia). exact First.
    - destruct (Old _ _ IH) as (Hi & Sep & _). rewrite Word in Nonzero by lia.
      pose proof (SelectRuntime.parent _ _ _ _ _ IH Nonzero) as Next.
      destruct (Old _ _ Next) as (Hi2 & Sep2 & _). rewrite (Word p Hi ltac:(lia)),Word by lia. exact Next. }
  intros p o C. destruct (Old _ _ (Lift _ _ C)) as (Above & Sep & Listed & Node). split; [exact Above|]. split; [exact Sep|]. split; [|exact Node].
  replace (SelectRuntime.word_at v o) with (SelectRuntime.word_at u o); [exact Listed|].
  symmetry. apply read_at_agree. intros i I. cbn in I. apply Private.
  assert (Meta : SelectRuntime.metadata w (o+i)) by (right; exists o,(SelectRuntime.word_at u o); split; [exact Listed|left; lia]).
  pose proof (proj2 (proj2 (SelectRuntime.initial_origins _ _ _ Ready)) (o+i) Meta) as [_ Away].
  unfold reserved in Away. lia.
Qed.

Lemma outer_links w md c : SelectRuntime.ready w md c -> callers_linked w (call_machine c) (call_machine c) (call_machine c).
Proof.
  intro Ready. destruct (SelectRuntime.initial_call _ _ _ Ready) as
    [[_ (spec & world & _ & _ & _ & _ & (_ & (K & _ & _ & (_ & Links & _) & _) & _) & _)] _].
  set (s := call_machine c) in *. intros p o C.
  change (SelectRuntime.frame_chain s (SelectRuntime.top s) (SelectRuntime.word_at s (SelectRuntime.top s+8)) p o) in C.
  unfold SelectRuntime.saved_origin in Links. destruct (SelectRuntime.top s =? 0) eqn:E.
  - apply Z.eqb_eq in E. exfalso. clear Links. induction C; auto.
  - destruct (Links p o C) as (_ & _ & _ & _ & Listed & Above & [Sep _] & _). split; [exact Above|]. split; [exact Sep|]. split; [exact Listed|]. right. unfold SelectRuntime.saved_origin. now rewrite E.
Qed.

Lemma limit_apart w md c s u cs ls : SelectRuntime.ready w md c ->
  chain md (call_machine c) cs s u ls ->
  tls s + 24 <= limit s - 16 \/ stack s + 8 <= tls s.
Proof.
  intros Ready Chain. destruct (chain_bounds _ _ _ _ _ _ Chain) as (Hi & Lo & TLS).
  destruct (SelectRuntime.ready_file _ _ _ Ready) as
    [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & Apart & _) & _)] _].
  change (tls (Amd64AuditWorld.initial world) + 24 <= limit (Amd64AuditWorld.initial world) - 16 \/
    stack (Amd64AuditWorld.initial world) + 8 <= tls (Amd64AuditWorld.initial world)) in Apart.
  rewrite <- Init in Apart. lia.
Qed.

Local Open Scope nat_scope.
Section File.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).
Let lo := layout_of md.

(** A pending result needs at least one more line in the call item.
    A return directly to the next item must already supply its homes. *)
Definition resume_suffix pc := exists x, In x (items md) /\ In pc (resumes outputs md x) /\
  pc < start outputs x + List.length (emitted x).

(** A located run remembers its start so that an instruction can use
    typing facts about reachable operands. A suspended caller must
    have a continuation in the file. *)
Definition reached c l := exists fuel initial first,
  (fuel < 0)%Z /\ starts lo (call_function c) (call_arguments c) (call_memory c) fuel initial first /\
  lreachable ge lo first l.

(** A prologue or jump takes the located block entry step before
    handing control to the next item. Negative fuel stays negative
    when the step subtracts one. *)
Definition frame_ready l :=
  let fr := lc_frame l in let f := lf_fn fr in
  lf_doomed fr = None /\ (local_objects f = [] -> lf_locals fr = []) /\
  (lc_fuel l < 0)%Z /\ (forall name pred, lf_at fr <> Enter name pred).

(** The call instruction determines the return address and the home
    of the result. The caller's store supplies the [[lower]] words
    that must still name retained objects when execution resumes. *)
Definition saved_continuation inner lf cs m fuel caller d resume :=
  let sy := Abi.module_symbols md in let s := call_machine inner in
  let pm := lo_place lo (lf_fn lf) in let k := if temp_is_w caller d then W else L in
  resume_suffix resume /\ (exists x, site outputs md x (mkLConfig lf cs m fuel) resume) /\
  (forall name pred, lf_at lf <> Enter name pred) /\
  resume < List.length (output_lines outputs) /\ caller_pc s = address_of a resume /\
  wrap S64 (stack s + 8) = (get_reg S64 RBP s - depth caller)%Z /\
  exists pl r, Abi.lower_function sy (lf_fn lf) = Some pl /\ allocated_context sy (lf_fn lf) pl = Some caller /\
    nm_find d (rc_reg caller) = Some r /\ pm_home pm d = HReg r /\
    In (d,k) (pm_temps pm) /\ (forall t, In (d,t) (pm_temps pm) -> t = k) /\
    (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves caller)).

Definition returns_to c s f cs := match cs with
  | [] => s = call_machine c
  | (lf,pd)::rest => exists inner caller d resume,
      let k := if temp_is_w caller d then W else L in
      s = call_machine inner /\ borrowed c inner /\
      (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s)%Z /\
      pd = mkPending (CResult d k) None /\ fn_ret f = RClass k /\
      forall m fuel, saved_continuation inner lf rest m fuel caller d resume
  end.

Record active_frame c s l u : Prop := {
  here : active md s l u;
  area : forall pl rc, Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame l)) = Some pl ->
    allocated_context (Abi.module_symbols md) (lf_fn (lc_frame l)) pl = Some rc -> exit_area rc s u;
  slots : forall pl rc n k d, let f := lf_fn (lc_frame l) in let pm := allocated_placement f pl rc in
    Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc ->
    In (n,k) (pm_temps pm) -> occupies pm n k (HSlot d) -> slot_ok rc s u d;
  suspended_at : exists ls, chain md (call_machine c) (lc_callers l) s u ls /\
    Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls;
  links : callers_linked w (call_machine c) s u;
  continuation : returns_to c s (lf_fn (lc_frame l)) (lc_callers l);
  entry_aligned : (stack s mod 16 = 8)%Z;
  current_limit : SelectRuntime.word_at u (tls s) = limit s;
  current_origin : forall pl rc, let f := lf_fn (lc_frame l) in
    Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
    exists which, In which ["n"%string;"c"%string] /\
      symbol_address rt (origin_label (name_text (fn_name f)) which) = Some (SelectRuntime.word_at u (frame_link rc s + 8))
}.

Lemma bounds_at c s l u : active_frame c s l u -> within c s.
Proof.
  intros [_ _ _ [ls [Chain _]] _ _]. destruct (chain_bounds _ _ _ _ _ _ Chain) as (A & B & _). now split.
Qed.

Lemma outer_change c s u v : within c s -> mapped v = mapped u -> local_bytes s u v ->
  private_change (call_machine c) u v.
Proof. intros [Hi Lo] Map Bytes p Away. split; [apply Bytes; lia|now rewrite Map]. Qed.

(** A pointer load may introduce a new [[capability]]. Preserving the
    frame requires only that the processor leave the caller's bytes
    and the memory map alone. *)
Lemma keep_frame_local c s l u next v : SelectRuntime.ready w md c -> active_frame c s l u ->
  active md s next v -> lc_callers next = lc_callers l -> mapped v = mapped u ->
  lf_fn (lc_frame next) = lf_fn (lc_frame l) -> local_bytes s u v -> active_frame c s next v.
Proof.
  intros Ready State Active CS Map Fn Bytes.
  pose proof (bounds_at _ _ _ _ State) as Bounds.
  destruct State as [(pl0 & rc0 & Plan & Ctx & Body) Area Slots [ls [Chain Callers]] Links Cont Align Limit Origin].
  constructor; try assumption.
  - rewrite Fn. intros pl rc P C. destruct (Area pl rc P C) as [A B D E F G Access H I].
    constructor; try assumption. intros p Hx. unfold accessible. rewrite Map. now apply Access.
  - rewrite Fn. intros pl rc n k d f pm P C InT Occ. destruct (Slots pl rc n k d P C InT Occ).
    constructor; try assumption. unfold accessible. now rewrite Map.
  - rewrite CS. exists ls. split.
    + eapply higher_chain; [exact Chain|]. intros. apply Bytes. lia.
    + eapply SelectSuspended.keep_callers; [exact Chain|exact Callers|]. intros. apply Bytes. lia.
  - eapply keep_links; [exact Ready|exact Links|now apply (outer_change c s)|].
    intros. apply Bytes. lia.
  - now rewrite Fn,CS.
  - rewrite <- Limit. apply read_at_agree. intros i I. cbn in I. apply Bytes.
    pose proof (limit_apart _ _ _ _ _ _ _ Ready Chain). lia.
  - rewrite Fn. intros pl rc f P C Frame. unfold f in *. rewrite Plan in P. injection P as <-.
    rewrite Ctx in C. injection C as <-. destruct (Origin _ _ Plan Ctx Frame) as (which & Kind & At).
    exists which. split; [exact Kind|]. rewrite At. f_equal. symmetry. apply read_at_agree. intros i I. cbn in I.
    apply Bytes. right. right. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Frame.
    pose proof (Area _ _ Plan Ctx) as Room. pose proof (proj1 (exit_link _ _ _ Room Frame)) as Range.
    pose proof (exit_low _ _ _ Room) as Low. split; [|lia]. intro Eq.
    assert (NZ : top_link s s <> 0%Z) by (unfold frame_link,at_slot in Eq; lia).
    pose proof (proj1 (Links _ _ (SelectRuntime.current u _ _ NZ))). unfold frame_link,at_slot in Eq. lia.
Qed.

Lemma keep_frame c s l u next v : SelectRuntime.ready w md c -> active_frame c s l u ->
  active md s next v -> private_effect s l u next v -> active_frame c s next v.
Proof.
  intros Ready State Active (_ & CS & _ & Map & Fn & Bytes).
  eapply keep_frame_local; eassumption.
Qed.

Inductive phase c : lconfig -> nat -> machine -> Prop :=
| arriving fr st pc u : call_frame (call_function c) (call_arguments c) = Some fr ->
    loaded (lo_place lo (call_function c)) (fr_env fr) st ->
    st = SelectHomes.initial_store rt (Abi.module_symbols md) c (fr_env fr) ->
    (exists x, In x (items md) /\ pc = start outputs x /\
      match action x with
      | Entry => u = call_machine c
      | PrivateEntry => exists rs, SelectInstall.shim_regs (fn x) SelectInstall.Original
          (shim (fn x) (lowered x) (context x)) = Some rs /\ SelectInstall.before_setup rt c rs u
      | _ => False end) ->
    phase c (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc u
| running l pc u : frame_ready l -> (exists s, active_frame c s l u) -> phase c l pc u
| resuming l pc u rc d : resume_suffix pc -> pending_register md c rc d l u ->
    (forall name pred, lf_at (lc_frame l) <> Enter name pred) -> phase c l pc u.

Record inv c l pc u : Prop := {
  prepared : SelectRuntime.ready w md c;
  external : returns_outside a c;
  origin : exists entry, label_pc (output_lines outputs) (call_label c) = Some entry;
  path : reached c l;
  mapping : backed c u;
  state : phase c l pc u;
  roots : SelectRetained.resident w md c l u
}.

(** A private write leaves the heap and the suspended frames alone.
    For the active frame we trace each remaining lower to a home
    that already supplied it before the fragment ran. *)
Lemma change_roots c l u next v : SelectRuntime.ready w md c ->
  SelectRetained.resident w md c l u -> (lc_mem next = lc_mem l /\ lc_callers next = lc_callers l /\ inherits (lf_store (lc_frame l)) (lf_store (lc_frame next)) /\ mapped v = mapped u /\ private_change (call_machine c) u v) ->
  SelectRetained.resident w md c next v.
Proof.
  intros Ready (K & ro & arrays & Old & Cells & Parents & Free) (Mem & Callers & Origin & Map & Private).
  destruct (SelectRetained.retained_change _ _ _ _ _ _ _ _ _ Ready Old Map Private)
    as [Hist Locks Caches Heap Data Meta Shadows Saved].
  assert (All : SelectRetained.lowers K (lc_mem next) ro (lf_store (lc_frame next))).
  { intros h cap At. rewrite Mem. destruct (Origin _ _ At) as [q Q]. exact (Cells _ _ Q). }
  exists K,ro,arrays. split; [constructor; try rewrite Mem; try assumption|].
  split; [exact All|]. split; [now rewrite Mem,Callers|].
  exact (eq_trans (proj2 (SelectRuntime.private_stable _ _ _ Ready _ _ _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Old) Private)) Free).
Qed.

Lemma private_roots c s l u next v : SelectRuntime.ready w md c -> within c s ->
  SelectRetained.resident w md c l u -> private_effect s l u next v -> SelectRetained.resident w md c next v.
Proof.
  intros Ready Bounds Roots (Mem & CS & Inh & Map & Fn & Bytes). eapply change_roots; [exact Ready|exact Roots|].
  exact (conj Mem (conj CS (conj Inh (conj Map (outer_change _ _ _ _ Bounds Map Bytes))))).
Qed.

Lemma generation_released c l pc u : inv c l pc u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released.
Proof. intros [_ _ _ _ _ _ (K & ro & arrays & _ & _ & _ & Free)]. exact Free. Qed.

(** The first cut precedes the prologue. The entry item executes
    [SelectEntry.prologue] and establishes the first running frame. *)
Lemma seed_at c pc fr st x : SelectRuntime.ready w md c -> returns_outside a c ->
  label_pc (output_lines outputs) (call_label c) = Some pc ->
  call_frame (call_function c) (call_arguments c) = Some fr ->
  loaded (lo_place lo (call_function c)) (fr_env fr) st ->
  st = SelectHomes.initial_store rt (Abi.module_symbols md) c (fr_env fr) ->
  action x = Entry -> pc = start outputs x -> site outputs md x (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc ->
  cuts outputs md pc = true /\ rep outputs md inv c (mkLConfig (placed fr st) [] (call_memory c) (-1)) pc (call_machine c).
Proof.
  intros Ready Outside At Frame Load Seed Kind Start Site. split.
  - apply existsb_exists. exists x. split; [exact (proj1 Site)|]. apply existsb_exists. exists pc.
    split; [now left|apply Nat.eqb_refl].
  - split; [now exists x|]. constructor; try assumption.
    + now exists pc.
    + exists (-1)%Z, (mkConfig fr [] (call_memory c) (-1)), (mkLConfig (placed fr st) [] (call_memory c) (-1)).
      split; [lia|]. split; [exists fr,st; auto|apply rt_refl].
    + intros p _. reflexivity.
    + apply arriving; try assumption. exists x. split; [exact (proj1 Site)|]. split; [assumption|now rewrite Kind].
    + apply SelectRetained.retained_entry; try assumption.
      rewrite Seed. unfold SelectHomes.initial_store,lo,layout_of. cbn [allocated_layout lo_place].
      unfold function_placement. destruct (Abi.lower_function _ _) as [pl|]; [|discriminate].
      destruct (allocated_context _ _ _) as [rc|]; [|discriminate].
      destruct (SelectHomes.final_image _ _ _); [apply SelectHomes.unbound|discriminate].
Qed.

Section Families.
Context (hs : nat -> nat -> havoc).

(** At a numeric return the IR has already assigned the result, but
    the machine still holds it in RDX. The caller's saved store supplies
    every lower that survives the assignment. The remaining callers
    keep their demands on the same retained objects. *)
Lemma resume_segment c pc u line tail resume fr lf pd cs m fuel caller d K ro arrays :
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  SelectRuntime.ready w md c -> returns_outside a c ->
  (exists entry, label_pc (output_lines outputs) (call_label c) = Some entry) ->
  reached c l -> backed c u -> SelectRetained.retained_on w md c l u K ro arrays ->
  (forall f p, In (f,p) ((lf,pd)::cs) -> SelectRetained.lowers K m ro (lf_store f)) ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  resume_suffix resume ->
  (forall name pred, lf_at lf <> Enter name pred) ->
  (exists x, site outputs md x (mkLConfig lf cs m fuel) resume) ->
  Amd64LoopGuard.placed_at (output_lines outputs) pc (line :: tail) ->
  (forall j, pc < j < pc + List.length (line :: tail) -> cuts outputs md j = false) ->
  fragment a c ge lo (fun dst next v => dst = Some (Resume resume) /\
    (exists st', next = mkLConfig (with_store lf st') cs m fuel /\ inherits (lf_store lf) st') /\
    mapped v = mapped u /\ private_change (call_machine c) u v /\ pending_register md c caller d next v)
    (line :: tail) pc l u ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.
Proof.
  intros l Ready External Origin (n & init & first & Neg & Start & Path) Map Roots Parents Free Suffix Point
    (x & Site) Here Interior Run.
  refine (placed_segment FileCall.owned FileCall.result a hs c ge lo (cuts outputs md) (rep outputs md inv)
    _ _ l _ _ _ _ _ (rt_refl _ _ _) Here eq_refl Interior Run).
  intros dst next v j Reach (-> & (st' & -> & Inherit) & Same & Private & Pending) Dst.
  change (j = resume) in Dst. subst j. split.
  - destruct Suffix as (y & Y & InR & _). apply existsb_exists. exists y. split; [exact Y|].
    apply existsb_exists. exists resume. split; [now right|apply Nat.eqb_refl].
  - split; [now exists x|]. constructor; try assumption.
    + exists n,init,first. split; [exact Neg|]. split; [exact Start|eapply rt_trans; eassumption].
    + unfold backed. now rewrite Same.
    + exact (resuming c _ _ _ caller d Suffix Pending Point).
    + destruct (SelectRetained.retained_change _ _ _ _ _ _ _ _ _ Ready Roots Same Private)
        as [Hist Locks Caches Heap Data Meta Shadows Saved].
      assert (All : SelectRetained.lowers K m ro st').
      { intros h cap At. destruct (Inherit _ _ At) as [q Q]. exact (Parents lf pd (or_introl eq_refl) _ _ Q). }
      exists K,ro,arrays. split; [constructor; try assumption|].
      split; [exact All|]. split; [intros f p I; exact (Parents f p (or_intror I))|].
      exact (eq_trans (proj2 (SelectRuntime.private_stable _ _ _ Ready _ _ _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Roots) Private)) Free).
Qed.

(** The callee pops the numeric address and takes the IR return step
    at the same time. The next cut belongs to the caller, although
    the machine has yet to move RDX into the result's home. *)
Theorem nested_return c inner pc u resume f st b src prefix lf cs m fuel caller d rc links x K ro arrays :
  let s := call_machine inner in let half := temp_is_w caller d in let k := if half then W else L in
  let pd := mkPending (CResult d k) None in let fr := mkLFrame f st [] None (Exec b prefix (JRet src)) in
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  let lines := rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Plan.Registers)) in
  lreachable ge lo l (mkLConfig (mkLFrame f st [] None (Exec b [] (JRet src))) ((lf,pd)::cs) m fuel) ->
  SelectRuntime.ready w md c -> returns_outside a c ->
  (exists entry, label_pc (output_lines outputs) (call_label c) = Some entry) ->
  reached c l -> backed c u -> SelectRetained.retained_on w md c l u K ro arrays ->
  (forall f p, In (f,p) ((lf,pd)::cs) -> SelectRetained.lowers K m ro (lf_store f)) ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  saved_continuation inner lf cs m fuel caller d resume ->
  chain md (call_machine c) ((lf,pd)::cs) s u links -> borrowed c inner ->
  frame rc s u -> exit_area rc s u -> (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  fn_ret f = RClass k -> input_word half rc s u (view (lo_place lo f) st) src x ->
  Amd64LoopGuard.placed_at (output_lines outputs) pc lines ->
  (forall j, pc < j < pc + List.length lines -> cuts outputs md j = false) ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.
Proof.
  intros s half k pd fr l lines Skip Ready External Origin Path Map Roots Parents Free
    (Suffix & Site & Point & Bound & Address & Stack & pl & r & Plan & Ctx & Dest & Home & Member & Unique & Saved)
    Chain Borrow Frame Area Apart Ret Input Here Interior.
  pose proof (return_register md c a inner ge pc resume f st [] b src l lf cs m m fuel rc u links x pl caller d r
    Skip Chain Frame Area Apart Ret Input Bound Address Stack Plan Ctx eq_refl Dest Home Member Unique Saved) as Run.
  pose proof (nested_fragment md c inner _ _ _ a ge lo _ lines pc l u resume Chain Borrow
    ltac:(apply (resolve _ _ a); auto) Run) as Whole.
  assert (Nonempty : lines <> []).
  { unfold lines,k,half. destruct (temp_is_w _ _); cbn [rejump_lines rpjump_lines rret_value];
      intro Empty; apply app_eq_nil in Empty as [_ Empty]; apply app_eq_nil in Empty as [_ Empty]; discriminate. }
  destruct lines; [contradiction|].
  exact (resume_segment c pc u _ _ resume fr lf pd cs m fuel caller d K ro arrays Ready External Origin Path
    Map Roots Parents Free Suffix Point Site Here Interior Whole).
Qed.

(** The caller tests the exception flag and copies RDX into the
    result register. The IR took its return step at the preceding
    cut, so the three instructions leave the located frame alone. *)
Lemma finish_register c l pc u rc d :
  let lines := rfast_result rc Plan.Registers (ChSlots [KTmp d]) in
  let last := pc + List.length lines in
  inv c l pc u -> pending_register md c rc d l u -> frame_ready l ->
  (forall v, represents md (call_machine c) l v -> private_effect (call_machine c) l u l v -> exists s, active_frame c s l v) ->
  Amd64LoopGuard.placed_at (output_lines outputs) pc lines ->
  (forall j, pc < j < last -> cuts outputs md j = false) ->
  cuts outputs md last = true -> (exists x, site outputs md x l last) ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.
Proof.
  intros lines last [Ready External Origin Path Map _ Roots] Pending Frame Restore Here Interior Cut Site.
  pose proof (resume_register md a c ge lo pc u rc d l Pending) as Run.
  refine (placed_segment FileCall.owned FileCall.result a hs c ge lo (cuts outputs md) (rep outputs md inv)
    _ last l _ lines pc l u (rt_refl _ _ _) Here eq_refl Interior Run).
  intros dst next v j _ (-> & -> & Body & Effect) Dst. change (j = last) in Dst. subst j.
  split; [exact Cut|]. split; [exact Site|]. constructor; try assumption.
  - unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Map.
  - apply running; auto.
  - eapply private_roots; [exact Ready|split; [apply Z.le_refl|reflexivity]|exact Roots|exact Effect].
Qed.

Definition run_family (fam : plan_item -> bool) := forall x c l pc u,
  fam x = true -> site outputs md x l pc -> cuts outputs md pc = true -> amd64_reaches a c pc u -> inv c l pc u ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.

(** A local proof supplies the successor point and its position.
    The bridge carries reachability and the caller's mappings across
    all the lines, including the last jump. *)
Lemma run_position x c s l pc u lines successor :
  site outputs md x l pc -> inv c l pc u ->
  position outputs (index x) (fn x) (lowered x) (context x) (lf_at (lc_frame l)) pc lines ->
  lines <> [] -> active_frame c s l u ->
  private_impl md c s a ge lo lines l u successor ->
  (forall j, pc < j < pc + List.length lines -> cuts outputs md j = false) ->
  (forall dst next j, lreachable ge lo l next -> successor dst next ->
    destination (output_lines outputs) (pc + List.length lines) dst j ->
    cuts outputs md j = true /\ (exists y, site outputs md y next j) /\ frame_ready next) ->
  segment FileCall.owned FileCall.result a hs ge lo (cuts outputs md) (rep outputs md inv) c false l pc u.
Proof.
  intros (_ & _ & Listing & _) [Ready Outside Origin (fuel & initial & first & Neg & Start & Path) Map _ Roots]
    Pos Nonempty State Impl Interior Exit.
  pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  specialize (Impl (bounds_at _ _ _ _ State) (here _ _ _ _ State)). destruct lines as [|line lines]; [contradiction|].
  refine (placed_segment FileCall.owned FileCall.result a hs c ge lo (cuts outputs md) (rep outputs md inv)
    _ _ l _ _ _ _ _ (rt_refl _ _ _) Here eq_refl Interior (Impl pc Here)).
  intros dst next v j Reach [[Next Rep] Effect] Dst.
  destruct (Exit dst next j Reach Next Dst) as (Cut & Site & Frame).
  split; [exact Cut|]. split; [exact Site|]. constructor; try assumption.
  - exists fuel,initial,first. split; [exact Neg|]. split; [exact Start|eapply rt_trans; eassumption].
  - unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Map.
  - apply running; [exact Frame|exists s; eapply keep_frame; eassumption].
  - eapply private_roots; [exact Ready|exact (bounds_at _ _ _ _ State)|exact Roots|exact Effect].
Qed.
End Families.
End File.

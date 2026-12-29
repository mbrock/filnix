(** The allocator can turn one instruction into several lines or
    erase a copy altogether. We check the lines at any program counter
    where they occur. Placement then supplies the address at which
    the compiler actually emitted them. *)

From Stdlib Require Import List String Arith Relations Lia ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Dominance.
From Backend Require SelectRuntime SelectLocalPrefix.
From Backend Require Export SelectLiveness.
From Backend Require Import Asm Amd64Machine Amd64Memory Amd64Word Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopGuard Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectLayout Amd64File SelectFile.
Import ListNotations.
Local Open Scope nat_scope.

(** ## A local run

    We check the operand before executing the line, even when the
    processor would fault. The current located instruction supplies
    the [[capability]] until the proof advances to its successor.
    The file rules also check indexed transfers and stack accesses.

    Pointer transfers must pair the payload with its [[aux]] word.
    Allocation must extend the heap with a fresh region. A poll must
    preserve live roots across the helper, and a call must also save
    the caller's frame and resume it with the returned value. *)
Inductive target := Named (name : string) | Resume (pc : nat).
Definition destination code last (dst : option target) j :=
  match dst with
  | None => j = last
  | Some (Named name) => label_pc code name = Some j
  | Some (Resume pc) => j = pc
  end.

Section Contracts.
Context {OutsideStep : OpenIR.effect}.
Context (owned : function_call -> mem -> machine -> Z -> Z -> rights -> Prop)
  (result : function_call -> procedure_exit -> machine -> outcome -> mem -> Prop).
Section Run.
Context {rt : linkage} {code : list line} (addrs : addresses rt code)
  (c : function_call) (ge : genv) (lo : layout)
  (post : option target -> lconfig -> machine -> Prop).

(** The postcondition names the permitted exits. A fallthrough has
    no name. Every choice of undefined flags must produce a step. *)
Fixpoint fragment_with (lines : list line) pc l u : Prop :=
  match lines with
  | [] => post None l u
  | Label (LSym _) :: tail => fragment_with tail (S pc) l u
  | (Ins _ _ _ as line) :: tail => permitted owned addrs lo c l u line /\
      forall h, match file_step addrs h pc line u with
      | Some (Go j,v) => exists l', lreachable ge lo l l' /\
          ((j = S pc /\ fragment_with tail j l' v) \/
           exists dst, destination code pc (Some dst) j /\ post (Some dst) l' v)
      | Some (Halt why,v) => finished result ge lo c l why v
      | None => False
      end
  | _ => False
  end.
End Run.

(** An erased group must reach the next IR point without modifying
    the machine. The previous machine instruction can take these
    extra IR steps before the next cut. *)
Definition implements_with md c {rt code} (addrs : addresses rt code) ge lo lines l u successor :=
  backed c u -> represents md (call_machine c) l u ->
  let end_at := fun dst l' v => successor dst l' /\ represents md (call_machine c) l' v in
  match lines with
  | [] => exists l', lreachable ge lo l l' /\ end_at None l' u
  | _ => forall pc, placed_at code pc lines -> fragment_with addrs c ge lo end_at lines pc l u
  end.

(** ## From a position to a segment

    The root of a segment must execute a line. Each internal line
    continues the local proof, while a jump or the last fallthrough
    restores the invariant at the destination cut. *)
Section Bridge.
Context {rt : linkage} {code : list line} (addrs : addresses rt code)
  (hs : nat -> nat -> havoc) (c : function_call) (ge : genv) (lo : layout)
  (cut : nat -> bool) (rep : function_call -> lconfig -> nat -> machine -> Prop)
  (post : option target -> lconfig -> machine -> Prop) (last : nat) (start : lconfig).

(** A branch can fall through to a label just before the cut.
    Its continuation crosses that label before restoring the invariant. *)
Lemma placed_continuation
  (exit_at : forall dst l v j, lreachable ge lo start l -> post dst l v ->
    destination code last dst j -> segment owned result addrs hs ge lo cut rep c (cut j) l j v)
  lines pc l u : lreachable ge lo start l ->
  placed_at code pc lines -> pc + List.length lines = last ->
  (forall j, pc < j < last -> cut j = false) -> fragment_with addrs c ge lo post lines pc l u ->
  segment owned result addrs hs ge lo cut rep c
    (match lines with [] => cut pc | _ => false end) l pc u.
Proof.
  revert pc l u. induction lines as [|line tail IH]; intros pc l u Path Here Size Interior Run.
  - exact (exit_at None l u pc Path Run ltac:(cbn in Size |- *; lia)).
  - pose proof (Here O line eq_refl) as At. rewrite Nat.add_0_r in At.
    assert (More : forall l' v, lreachable ge lo start l' -> fragment_with addrs c ge lo post tail (S pc) l' v ->
      segment owned result addrs hs ge lo cut rep c (cut (S pc)) l' (S pc) v).
    { intros l' v Path' Next. cbn [List.length] in Size.
      replace (cut (S pc)) with (match tail with [] => cut (S pc) | _ => false end).
      - apply IH; [exact Path'| |lia|intros; apply Interior; lia|exact Next].
        intros k a Pos. rewrite Nat.add_succ_l, <- Nat.add_succ_r. exact (Here (S k) _ Pos).
      - destruct tail; [reflexivity|]. symmetry. apply Interior. cbn in Size. lia. }
    destruct line as [[|name]| |op suf args|]; try contradiction.
    + eapply skip_label; [exact At|now apply More].
    + destruct Run as [Safe Step]. eapply line_rule; [exact At|exact Safe|]. intro h.
      specialize (Step h). destruct (file_step addrs h pc (Ins op suf args) u) as [[[j|why] v]|];
        [|exact Step|contradiction].
      destruct Step as (l' & Reach & [[-> Next]|(name & Target & End)]); exists l'; split; try assumption.
      * apply More; [eapply rt_trans; eassumption|exact Next].
      * exact (exit_at (Some name) l' v j (rt_trans _ _ _ _ _ Path Reach) End Target).
Qed.

Lemma placed_segment
  (exit_at : forall dst l v j, lreachable ge lo start l -> post dst l v ->
    destination code last dst j -> cut j = true /\ rep c l j v)
  lines pc l u : lreachable ge lo start l ->
  placed_at code pc lines -> pc + List.length lines = last ->
  (forall j, pc < j < last -> cut j = false) -> fragment_with addrs c ge lo post lines pc l u ->
  segment owned result addrs hs ge lo cut rep c
    (match lines with [] => cut pc | _ => false end) l pc u.
Proof.
  apply placed_continuation. intros dst next v j Path End Target.
  destruct (exit_at dst next v j Path End Target) as [Cut State]. rewrite Cut. now apply leaf.
Qed.
End Bridge.

(** We carry the outer caller's backing across the entire group once.
    Ordinary instructions keep the mapping. The runtime convention
    need only preserve the pages that the caller lent. *)
Definition keeps {rt code} (a : addresses rt code) (inv : machine -> Prop) lines :=
  forall line, In line lines -> forall h pc op u j v, inv u ->
    file_decode code line = Some op -> file_step a h pc line u = Some (Go j,v) -> inv v.

Lemma fragment_frame {rt code} (a : addresses rt code) c ge lo post lines pc l u inv :
  keeps a inv lines -> inv u -> fragment_with a c ge lo post lines pc l u ->
  fragment_with a c ge lo (fun dst next v => post dst next v /\ inv v) lines pc l u.
Proof.
  revert pc l u. induction lines as [|line tail IH]; intros pc l u Step Now Run; [now split|].
  assert (More : keeps a inv tail) by (intros x InX; apply Step; now right).
  destruct line as [[|name]| |op suf args|]; try contradiction; [now apply IH|].
  destruct Run as [Safe Run]. split; [exact Safe|]. intro h. specialize (Run h).
  destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|] eqn:E; [|exact Run|contradiction].
  destruct Safe as (o & Decode & _). pose proof (Step _ (or_introl eq_refl) _ _ _ _ _ _ Now Decode E) as Next.
  destruct Run as (l' & Reach & [[-> Rest]|(dst & At & End)]); exists l'; split; try assumption.
  - left. split; [reflexivity|now apply IH].
  - right. exists dst. auto.
Qed.

(** Placement supplies the actual instructions. The caller connects
    each permitted successor to the corresponding cut in the file. *)
Theorem position_segment_with md c rt hs ge lo outputs index f pl rc start first pc lines u successor
    cut rep (addrs : addresses rt (output_lines outputs)) inv :
  listing outputs index f pl rc ->
  position outputs index f pl rc (lf_at (lc_frame first)) pc lines -> lines <> [] ->
  lreachable ge lo start first -> backed c u -> represents md (call_machine c) first u ->
  implements_with md c addrs ge lo lines first u successor ->
  keeps addrs inv lines -> inv u ->
  (forall j, pc < j < pc + List.length lines -> cut j = false) ->
  (forall dst l v j, lreachable ge lo start l -> successor dst l -> represents md (call_machine c) l v ->
    inv v -> destination (output_lines outputs) (pc + List.length lines) dst j ->
    cut j = true /\ rep c l j v) ->
  segment owned result addrs hs ge lo cut rep c false first pc u.
Proof.
  intros Listing Pos Nonempty Path Back Rep Impl Keep Now Interior Exit.
  pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  specialize (Impl Back Rep). destruct lines as [|x xs]; [contradiction|].
  pose proof (fragment_frame addrs c ge lo _ _ _ _ _ _ Keep Now (Impl pc Here)) as Run.
  refine (placed_segment addrs hs c ge lo cut rep _ _ start _ _ _ _ _ Path Here eq_refl Interior Run).
  intros dst l v j Reach [[Next State] Kept]. now apply Exit.
Qed.
End Contracts.

Notation fragment := (fragment_with FileCall.owned).
Notation implements := (implements_with FileCall.owned).
Definition position_segment {OutsideStep : OpenIR.effect} := position_segment_with FileCall.owned.

(** Pointer arithmetic can copy a [[capability]] to another slot.
    It cannot grant access to a new object. A null pointer grants
    no access, so the program can create one without a source. *)
Definition inherits (st last : store) := forall h cap, last h = CCap cap ->
  cap <> CNone -> exists src, st src = CCap cap.

Lemma home_dec (a b : home) : {a = b} + {a <> b}.
Proof.
  assert (Names : forall n m : name, {n = m} + {n <> m}).
  { intros n m. destruct (name_eqb n m) eqn:E; [left; now apply name_eqb_true|right; now apply name_eqb_false]. }
  decide equality; first [apply Names|apply Z.eq_dec|apply Bool.bool_dec|decide equality].
Qed.

Lemma integer_inherits st last h k x : changes st last h -> last h = integer_cell k x -> inherits st last.
Proof.
  intros Other Cell q cap At _. destruct (home_dec q h) as [->|Ne].
  - rewrite Cell in At. destruct k; discriminate.
  - exists q. now rewrite <- Other.
Qed.

Definition local_bytes s u v := forall p,
  (p < limit s - stack_slack \/ stack s - 8 <= p \/
   (top_link s u <> top_link s s /\ top_link s u + 8 <= p < top_link s u + 16))%Z ->
  bytes v p = bytes u p.

Definition within c s := (stack s <= stack (call_machine c))%Z /\ limit s = limit (call_machine c).

Definition private_effect s l u next v :=
  lc_mem next = lc_mem l /\ lc_callers next = lc_callers l /\
  inherits (lf_store (lc_frame l)) (lf_store (lc_frame next)) /\
  mapped v = mapped u /\ lf_fn (lc_frame next) = lf_fn (lc_frame l) /\ local_bytes s u v.

(** A private move can change a slot outside the payload homes only
    when it installs a [[lower]] there. The collector scans that word
    even if the function never reads it again. *)
Definition writes_lower lo s l u last v :=
  let pm := lo_place lo (lf_fn (lc_frame l)) in
  forall d, (d mod 8 = 0)%Z ->
    (forall n k, In (n,k) (pm_temps pm) -> pm_home pm n <> HSlot d) ->
    contents s v d = contents s u d \/
    exists n cap, pm_lower pm n = HSlot d /\ last (HSlot d) = CCap cap.

(** The machine can leave a pointer's [[lower]] in place, copy it
    from an input, or write zero for a null pointer. Several names
    can share the slot that receives the zero. *)
Definition slot_flow lo s l u last v results :=
  let fr := lc_frame l in let pm := lo_place lo (lf_fn fr) in
  writes_lower lo s l u last v /\
  forall n d cap, pm_lower pm n = HSlot d -> (d mod 8 = 0)%Z -> last (HSlot d) = CCap cap ->
    (~ In n results /\ contents s v d = contents s u d) \/
    (exists src ptr off, In (src,P) (pm_temps pm) /\ LocatedNeed.needed (lf_fn fr) (lf_at fr) src /\
      read_temp pm (lf_store fr) src P = Some (WPtr ptr) /\ ptr_cap ptr = cap /\
      pm_lower pm src = HSlot off /\ contents s v d = contents s u off) \/
    (cap = CNone /\ contents s v d = 0%Z).

Lemma fixed_slots lo s l u last v : bytes v = bytes u -> slot_flow lo s l u last v [].
Proof.
  intro Same. split.
  - intros d _ _. left. unfold contents. now rewrite Same.
  - intros n d cap _ _ _. left. split; [tauto|unfold contents; now rewrite Same].
Qed.

Lemma spilled_slots lo s l u last v off x k : bytes v = bytes u -> (off mod 8 = 0)%Z ->
  last (HSlot off) = integer_cell k x ->
  (exists n, let pm := lo_place lo (lf_fn (lc_frame l)) in
    In (n,k) (pm_temps pm) /\ pm_home pm n = HSlot off) ->
  slot_flow lo s l u last (set_bytes (write_at S64 (bytes v) (at_slot s off) x) v) [].
Proof.
  intros Same Al Cell (src & Decl & Home). split.
  { intros d D Away. left. rewrite spill_other by (try assumption; intro Eq; subst; now apply (Away src k Decl)).
    unfold contents. now rewrite Same. }
  intros n d cap _ D Root. left. split; [tauto|].
  destruct (Z.eq_dec d off) as [->|Ne]; [rewrite Cell in Root; destruct k; discriminate|].
  rewrite spill_other by assumption. unfold contents. now rewrite Same.
Qed.

(** A [[flight]] copies the lower word before it writes the address.
    An address spill cannot leave a capability in the same cell. *)
Lemma copied_slots lo s l u last v src d off dest cap val :
  let fr := lc_frame l in let pm := lo_place lo (lf_fn fr) in
  In (src,P) (pm_temps pm) -> In src (next_uses (lf_at fr)) ->
  read_temp pm (lf_store fr) src P = Some val ->
  pm_lower pm src = HSlot off -> lf_store fr (HSlot off) = CCap cap ->
  In (d,P) (pm_temps pm) ->
  pm_lower pm d = HSlot dest -> last (HSlot dest) = CCap cap ->
  (forall k, last (pm_home pm d) <> CCap k) ->
  contents s v dest = contents s u off ->
  (forall e, e <> dest -> (e mod 8 = 0)%Z -> HSlot e <> pm_home pm d -> contents s v e = contents s u e) ->
  slot_flow lo s l u last v [d].
Proof.
  intros fr pm Member Use Read From Cell Decl Low Out Word Copy Other. split.
  { intros e Al Away. destruct (Z.eq_dec e dest) as [->|Ne].
    - right. now exists d,cap.
    - left. apply Other; [exact Ne|exact Al|]. intro Eq. exact (Away d P Decl (eq_sym Eq)). }
  intros n e k Slot Al Root.
  change (pm_lower pm n = HSlot e) in Slot. destruct (Z.eq_dec e dest) as [->|Ne].
  - right. left. rewrite Out in Root. injection Root as <-. unfold read_temp in Read. rewrite From,Cell in Read.
    destruct (lf_store fr (pm_home pm src)) as [[x| |]| |] eqn:Addr; try discriminate.
    exists src,(mkPtr x cap),off. split; [exact Member|]. split; [now apply LocatedNeed.operand|].
    split; [change (read_temp pm (lf_store fr) src P = Some (WPtr (mkPtr x cap))); unfold read_temp; now rewrite Addr,From,Cell|auto].
  - left. split; [intros [->|[]]; congruence|]. apply Other; [exact Ne|exact Al|].
    intro Eq. apply (Word k). now rewrite <- Eq.
Qed.

Lemma scalar_local ge sy l next d k :
  let f := lf_fn (lc_frame l) in let lo := allocated_layout sy in
  lstep ge lo l next -> lc_callers next = lc_callers l -> m_regions (lc_mem next) = m_regions (lc_mem l) ->
  point_defs f (lf_at (lc_frame l)) = [d] ->
  (forall t, In (d,t) (pm_temps (lo_place lo f)) -> t = k) -> k <> P -> local_path ge lo [] l next.
Proof.
  intros f lo Step CS Regions Def Unique Kind. apply rt_step. split; [exact Step|]. split; [exact CS|]. split; [exact Regions|].
  intros n Class Written. unfold f in Def. rewrite Def in Written. destruct Written as [<-|[]].
  exfalso. apply Kind. symmetry. apply Unique. unfold lo. now rewrite LocatedNeed.allocated_inventory.
Qed.

(** A spill can change a temporary's word. The compiler reserves other
    words in the same [[frame]] for named locals, and a later load must
    still find their contents there. *)
Definition untouched_words pm s u v := forall d, (d mod 8 = 0)%Z ->
  (forall n k, In (n,k) (pm_temps pm) -> ~ occupies pm n k (HSlot d)) ->
  contents s v d = contents s u d.

Lemma unchanged_words pm s u v : bytes v = bytes u -> untouched_words pm s u v.
Proof. intros B d _ _. unfold contents. now rewrite B. Qed.

Lemma spill_words pm s u v off x n k : bytes v = bytes u -> (off mod 8 = 0)%Z ->
  In (n,k) (pm_temps pm) -> pm_home pm n = HSlot off ->
  untouched_words pm s u (set_bytes (write_at S64 (bytes v) (at_slot s off) x) v).
Proof.
  intros Same Al Member Home d D Away. assert (Ne : d <> off) by (intro Eq; subst d; now apply (Away n k Member),or_introl).
  rewrite spill_other by assumption. unfold contents. now rewrite Same.
Qed.

Definition pending_locals l := match lf_at (lc_frame l) with
  | Exec _ ins _ => SelectLocalPrefix.declarations ins | _ => [] end.

Definition preserves_locals lo s l u next v := lf_locals (lc_frame next) = lf_locals (lc_frame l) /\
  pending_locals next = pending_locals l /\ untouched_words (lo_place lo (lf_fn (lc_frame l))) s u v.

Lemma skip_declarations xs rest : Fuse.prepared_insts xs = [] ->
  SelectLocalPrefix.declarations (xs ++ rest) = SelectLocalPrefix.declarations rest.
Proof. induction xs as [|i xs IH]; [reflexivity|]. destruct i; try discriminate. apply IH. Qed.

Definition private_step ge lo s l u next v := private_effect s l u next v /\
  exists results, local_path ge lo results l next /\ preserves_locals lo s l u next v /\
    slot_flow lo s l u (lf_store (lc_frame next)) v results.

Definition private_impl functions md c s {rt code} (a : addresses rt code) ge lo lines l u successor :=
  within c s -> active md s l u ->
  let end_at := fun dst l' v => (successor dst l' /\ active md s l' v) /\
    private_step ge lo s l u l' v in
  match lines with
  | [] => exists l', lreachable ge lo l l' /\ end_at None l' u
  | _ => forall pc, placed_at code pc lines -> fragment (FileCall.result functions) a c ge lo end_at lines pc l u
  end.

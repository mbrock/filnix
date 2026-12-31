(** How can we check a loop without running it to completion? We
    check the code for each instruction up to the start of the next
    one. For a branch we check both paths, including any registers
    the processor must copy before it jumps. *)

From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64StaticUsesLines Amd64Survives
  Amd64AuditCompiler Amd64Compiled Amd64File Located LocatedAllocation
  SelectLayout SelectEdges SelectFile Gimso.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** A block label leads to its first instruction, or to the terminator
    if the block is empty. We keep the block and the next label because
    the emitter can omit a jump to that label. *)
Inductive part :=
| Entry
| PrivateEntry
| Instruction (ordinal : nat) (block_code : eblock) (offset : nat) (op : einst)
| Terminator (ordinal : nat) (block_code : eblock)
| BlockEntry (ordinal : nat) (block_code : eblock).

Record plan_item := Item {
  index : nat; fn : func; lowered : plan; context : rctx; action : part
}.

Fixpoint numbered {A B : Type} (emit : nat -> A -> list B) n xs :=
  match xs with
  | [] => []
  | x :: rest => emit n x ++ numbered emit (S n) rest
  end.

(** An incoming edge can reach the label itself or the next line.
    We give both addresses to the block rather than to whichever
    instruction happens to come first. *)
Definition targeted f eb := existsb (fun b => existsb (fun t => name_eqb (edge_label t) (eb_label eb))
  (jump_targets (b_jump b))) (fn_blocks f).

Definition function_items i f p r :=
  let make := Item i f p r in
  make Entry :: (if has_private_entry (entry_plan f p) then [make PrivateEntry] else []) ++
  numbered (fun n eb =>
    (if targeted f eb then [make (BlockEntry n eb)] else []) ++
    numbered (fun k op => [make (Instruction n eb k op)]) 0 (eb_insts eb) ++
    [make (Terminator n eb)]) 0 (allocated_blocks p).

(** A failed lowering or a function using the stack backend must not
    pass the check by contributing an empty list. *)
Definition items_of sy i it : option (list plan_item) :=
  match it with
  | IFunc f => if setjmp_func f then None else
      match Abi.lower_function sy f with
      | Some p => match allocated_context sy f p with
                  | Some r => Some (function_items i f p r)
                  | None => None end
      | None => None end
  | _ => Some []
  end.

Definition pieces md := numbered (fun i it => [items_of (Abi.module_symbols md) i it]) 0 md.
Definition items md := flat_map (fun part => match part with Some xs => xs | None => [] end) (pieces md).
Definition all_in_family (family : Syntax.module -> plan_item -> bool) md :=
  forallb (fun part => match part with Some xs => forallb (family md) xs | None => false end) (pieces md).

Lemma checked family md x : all_in_family family md = true -> In x (items md) -> family md x = true.
Proof.
  unfold all_in_family, items. intros All InList. apply in_flat_map in InList as (part & Member & Here).
  apply forallb_forall with (x:=part) in All; [|exact Member].
  destruct part; [now apply forallb_forall with (x:=x) in All|discriminate].
Qed.

Lemma numbered_in {A B} (emit : nat -> A -> list B) xs k y : In y (numbered emit k xs) <->
  exists i x, nth_error xs i = Some x /\ In y (emit (k+i) x).
Proof.
  revert k. induction xs as [|x xs IH]; intro k.
  - split; [contradiction|intros ([|i] & v & E & _); discriminate].
  - cbn [numbered]. rewrite in_app_iff, IH. split.
    + intros [Here|(i & v & At & Here)].
      * exists 0,x. now rewrite Nat.add_0_r.
      * exists (S i),v. now rewrite Nat.add_succ_r.
    + intros ([|i] & v & At & Here).
      * injection At as <-. left. now rewrite Nat.add_0_r in Here.
      * right. exists i,v. now rewrite Nat.add_succ_r in Here.
Qed.

Lemma item_origin md x : In x (items md) <-> exists i f pl rc,
  nth_error md i = Some (IFunc f) /\ setjmp_func f = false /\
  Abi.lower_function (Abi.module_symbols md) f = Some pl /\
  allocated_context (Abi.module_symbols md) f pl = Some rc /\ In x (function_items i f pl rc).
Proof.
  unfold items,pieces. rewrite in_flat_map. split.
  - intros (piece & H & Here). apply numbered_in in H as (i & it & At & [<-|[]]).
    destruct it as [f| | |]; try contradiction. cbn [items_of Nat.add] in Here.
    destruct (setjmp_func f) eqn:S; [contradiction|]. destruct (Abi.lower_function _ _) as [pl|] eqn:P; [|contradiction].
    destruct (allocated_context _ _ _) as [rc|] eqn:R; [|contradiction]. exists i,f,pl,rc. auto.
  - intros (i & f & pl & rc & At & S & P & R & Here). exists (Some (function_items i f pl rc)).
    split; [apply numbered_in|exact Here]. exists i,(IFunc f). split; [exact At|]. left.
    cbn [items_of Nat.add]. now rewrite S,P,R.
Qed.

(** ## Line numbers in the whole file

    The entry starts just after the function symbol. Within a block we
    count emitted lines, so a fused group contributes once and an erased
    group shares its address with the next item. *)
Section Listing.
Context (outputs : list (list (list line))).

(** A direct call to a local function skips the public argument moves.
    The private label immediately precedes the ordinary frame setup. *)
Definition shim f p r :=
  let ep := entry_plan f p in
  if has_private_entry ep then
    let '(ls, _, _) := typed_locations (pl_incoming ep) (pl_return ep) in
    private_shim_acc (pl_incoming ep) ls [] ++ [label (private_label (cx_name (rc_cx r)))]
  else [].

Definition start x :=
  let i := index x in let f := fn x in let p := lowered x in let r := context x in
  let body := fun n eb prefix => S (List.length (before_block outputs i f p r n)) +
    List.length (flat_map (reinst_lines r (eb_label eb)) prefix) in
  match action x with
  | Entry => List.length (output_lines (firstn i outputs) ++ symbol_lines (entry_plan f p) (rc_cx r))
  | PrivateEntry => List.length (output_lines (firstn i outputs) ++ symbol_lines (entry_plan f p) (rc_cx r) ++ shim f p r)
  | Instruction n eb k _ => body n eb (firstn k (eb_insts eb))
  | Terminator n eb => body n eb (eb_insts eb)
  | BlockEntry n eb => body n eb []
  end.

Lemma private_target i f p r : listing outputs i f p r ->
  Amd64Labels.unique_labels (output_lines outputs) = true -> has_private_entry (entry_plan f p) = true ->
  label_pc (output_lines outputs) (private_label (cx_name (rc_cx r))) =
    Some (start (Item i f p r PrivateEntry)).
Proof.
  intros [tail File] Unique Private. unfold head, allocated_head in File.
  cbn [start index fn lowered context action]. unfold shim. cbn zeta in File |- *.
  rewrite Private in File |- *.
  destruct (typed_locations _ _) as [[ls n] m]. rewrite <- !app_assoc in File.
  rewrite !app_assoc, length_app. cbn [List.length]. rewrite Nat.add_1_r.
  eapply label_pc_at; [exact Unique|]. rewrite <- !app_assoc. exact File.
Qed.

Definition emitted x :=
  let r := context x in
  let ep := entry_plan (fn x) (lowered x) in
  match action x with
  | Entry => if has_private_entry ep then shim (fn x) (lowered x) r else rentry_lines r ep
  | PrivateEntry => rentry_lines r ep
  | Instruction _ eb _ op => reinst_lines r (eb_label eb) op
  | Terminator n eb => rejump_lines r (eb_label eb) (following (lowered x) n) (eb_jump eb)
  | BlockEntry _ _ => []
  end.

(** Only a call to a compiled IR function suspends the caller's
    located frame. A data getter returns to the same IR instruction,
    which still has to use the pointer that the getter fetched. *)
Definition entry_at md pc := existsb (fun x => match action x with
  | Entry | PrivateEntry => Nat.eqb pc (start x)
  | _ => false end) (items md).

Local Open Scope string_scope.
(** The fast call reads the first word of a function object. A buffered
    return takes an extra register, so the object moves from RSI to RDX.
    The next word holds the generic entry and does not select this path. *)
Definition fast_indirect l := match l with
  | Ins "call" (Some "q") [OInd (OMem (LInt off) "rsi")]
  | Ins "call" (Some "q") [OInd (OMem (LInt off) "rdx")] => Z.eqb off function_object_fast_entry
  | _ => false end.

(** A helper returns within a single step. The caller must prove that
    each name it treats as a helper has no label in the file. *)
Definition uninterrupted allow l := negb (fast_indirect l) && match helper_form l with
  | Ins "call" None [OPlt (LSym name)] => allow name
  | _ => true end.

Definition outside_code code name := match label_pc code name with Some _ => false | None => true end.

(** A call to a local variadic function first enters a thunk. The
    thunk has no IR frame, but the function it calls has one. The
    caller therefore needs a resume point after the call to the thunk. *)
Definition variadic_thunk md l := match helper_form l with
  | Ins "call" None [OPlt (LSym target)] =>
      if String.prefix "pizlonatedFI" target then
        existsb (fun call => match Abi.tc_sig call with
          | SigNumber sig =>
              let n := Abi.tc_name call in
              if String.eqb target (entry_symbol (SigNumber sig) (name_text n)) then
                match find_direct n md with Some (Semantics.Defined f) => variadic_func f | _ => false end
              else false
          | _ => false end) (Abi.module_thunk_calls (Abi.module_symbols md) md)
      else false
  | _ => false end.

Definition plan_call md l := match local_call (output_lines outputs) l with
  | Some target => entry_at md target || variadic_thunk md l
  | None => fast_indirect l end.

Lemma uninterrupted_outside allow l :
  (forall name, allow name = true -> label_pc (output_lines outputs) name = None) ->
  uninterrupted allow l = true -> uninterrupted (outside_code (output_lines outputs)) l = true.
Proof.
  intros External. unfold uninterrupted. rewrite !andb_true_iff. intros [Fast Direct]. split; [exact Fast|].
  repeat match type of Direct with (match ?v with _ => _ end) = _ => destruct v; try reflexivity end.
  unfold outside_code. now rewrite (External _ Direct).
Qed.

Lemma uninterrupted_line md l : uninterrupted (outside_code (output_lines outputs)) l = true -> plan_call md l = false.
Proof.
  unfold uninterrupted,plan_call,local_call. rewrite andb_true_iff,negb_true_iff. intros [Fast Direct]. rewrite Fast.
  repeat match type of Direct with (match ?v with _ => _ end) = _ => destruct v; try reflexivity end.
  unfold outside_code in Direct. now destruct (label_pc _ _).
Qed.

Example fast_resumes md :
  plan_call md (ins "call" "q" [ind (mem function_object_fast_entry "rsi")]) = true /\
  plan_call md (ins "call" "q" [ind (mem function_object_fast_entry "rdx")]) = true /\
  plan_call md (ins "call" "q" [ind (mem function_object_generic_entry "rsi")]) = false.
Proof. repeat split. Qed.
Local Close Scope string_scope.

Definition resumes md x := numbered (fun pc l => if plan_call md l then [S pc] else [])
  (start x) (emitted x).

Definition cuts md pc := existsb (fun x => existsb (Nat.eqb pc) (start x :: resumes md x)) (items md).

(** A return address can lie inside an instruction. Ordinary control
    flow must reach the start of an item before it can use the result. *)
Definition item_start md pc := exists x, In x (items md) /\ pc = start x.
Definition ordinary_cut md pc := cuts md pc = true /\ item_start md pc.

(** A return address splits the item that contains the call. The
    prefix includes the call, and the suffix starts with the first
    instruction that the caller runs after the return. *)
Definition window md x pc :=
  let tail := skipn (pc - start x) (emitted x) in
  match find (Nat.ltb pc) (resumes md x) with
  | Some next => firstn (next - pc) tail
  | None => tail end.

(** The source prefix must account for exactly the preceding plan
    instructions. Equal machine addresses alone cannot distinguish
    the two sides of an erased copy. *)
Definition point_at x n eb prefix rest pt := exists b pre post,
  nth_error (fn_blocks (fn x)) n = Some b /\ nth_error (allocated_blocks (lowered x)) n = Some eb /\
  aligned (lowered x) b eb (pre ++ post) /\ flat_map chosen pre = prefix /\ flat_map chosen post = rest /\
  pt = Exec (b_label b) (flat_map source post ++ residual b (pre ++ post)) (b_jump b).

Definition instruction_at x n eb k op pt := exists b pre g post,
  nth_error (fn_blocks (fn x)) n = Some b /\ nth_error (allocated_blocks (lowered x)) n = Some eb /\
  aligned (lowered x) b eb (pre ++ g :: post) /\ flat_map chosen pre = firstn k (eb_insts eb) /\
  chosen g = [op] /\ pt = Exec (b_label b) (source g ++ flat_map source post ++ residual b (pre ++ g :: post)) (b_jump b) /\
  match op with
  | EPlain _ (PInst (FPlain (Let d (W as k) o args))) => source g = [Let d k o args]
  | EPlain _ (PInst (FPlain (Let d (L as k) o args))) => source g = [Let d k o args]
  | EPlain _ (PInst (FPlain (Let d (Single as k) o args)))
  | EPlain _ (PInst (FPlain (Let d (Double as k) o args))) => source g = [Let d k o args]
  | EPlain _ (PInst (FPlain (Flight d o args lw))) => source g = [Flight d o args lw]
  | _ => True end.

(** Two branches can reach the same block with different values.
    We remember where the processor came from so we can pick the
    right [[phi]] inputs. After a return we resume just past the call. *)
Definition matches md x pt pc :=
  let pos := position outputs (index x) (fn x) (lowered x) (context x) pt in
  match action x, pt with
  | (Entry | PrivateEntry), Enter name None => pc = start x /\ exists b bs, fn_blocks (fn x) = b :: bs /\ b_label b = name
  | BlockEntry n eb, Enter name (Some pred) =>
      (pc = start x \/ S pc = start x) /\ pos (start x) [] /\ name = eb_label eb /\
      exists b t, In b (fn_blocks (fn x)) /\ b_label b = pred /\
        In t (jump_targets (b_jump b)) /\ edge_label t = name
  | Instruction n eb k op, Exec _ _ _ =>
      (pc = start x /\ instruction_at x n eb k op pt) \/
      (In pc (resumes md x) /\ point_at x n eb (firstn (S k) (eb_insts eb)) (skipn (S k) (eb_insts eb)) pt)
  | Terminator n eb, Exec _ _ _ => pc = start x /\ point_at x n eb (eb_insts eb) [] pt
  | _,_ => False
  end.

Definition site md x l pc := In x (items md) /\ lf_fn (lc_frame l) = fn x /\
  listing outputs (index x) (fn x) (lowered x) (context x) /\
  matches md x (lf_at (lc_frame l)) pc.

(** The prefix of a group counts the same lines whether we split the
    source into intervals or count the allocator's instructions. *)
Lemma instruction_position x n eb k op pt : action x = Instruction n eb k op ->
  instruction_at x n eb k op pt ->
  position outputs (index x) (fn x) (lowered x) (context x) pt (start x) (emitted x).
Proof.
  intros Act (b & pre & g & post & B & E & Aligned & Prefix & Pick & -> & _).
  pose proof (executing outputs (index x) (fn x) (lowered x) (context x) n b eb pre (g::post) B E Aligned) as Pos.
  unfold start,emitted. rewrite Act. unfold group_lines in Pos.
  rewrite length_app, Prefix, (proj1 Aligned) in Pos. cbn [flat_map List.length app] in Pos.
  rewrite Pick, !app_nil_r, <- app_assoc, Nat.add_succ_r in Pos.
  cbn [flat_map] in Pos. rewrite app_nil_r in Pos. now rewrite (proj1 Aligned).
Qed.

(** The processor can fall through to a label without jumping.
    We let the IR choose the incoming values at the label or on
    the next line, before the block reads them. *)
Definition visible md x pc := window md x pc <> [] \/
  match action x with Terminator _ _ => True | BlockEntry _ _ => S pc = start x | _ => False end.

(** The compiler can omit an instruction that changes where a
    variable lives. We still have to follow that change in the IR.
    We keep the processor at the same address until we reach an
    assembly instruction or the end of the block. *)
Lemma normalize_until md ge lo pc (ok : lconfig -> Prop) (rank : lconfig -> nat)
    (done : plan_item -> Prop) (decide : forall x, done x \/ ~ done x)
    (advance : forall x l, site md x l pc -> ok l -> ~ done x ->
      exists y next, lreachable ge lo l next /\ site md y next pc /\ ok next /\ rank next < rank l)
    x l : site md x l pc -> ok l ->
  exists y next, lreachable ge lo l next /\ site md y next pc /\ ok next /\ done y.
Proof.
  remember (rank l) as bound. revert x l Heqbound. induction bound using lt_wf_ind.
  intros x l Eq Site State. destruct (decide x) as [Done|Empty].
  - exists x,l. split; [apply rt_refl|auto].
  - destruct (advance x l Site State Empty) as (y & next & Step & Here & State' & Smaller).
    destruct (H (rank next) ltac:(lia) y next eq_refl Here State') as (z & last & Path & End).
    exists z,last. split; [eapply rt_trans; eassumption|exact End].
Qed.

Lemma normalize md ge lo pc (ok : lconfig -> Prop) (rank : lconfig -> nat)
    (advance : forall x l, site md x l pc -> ok l -> ~ visible md x pc ->
      exists y next, lreachable ge lo l next /\ site md y next pc /\ ok next /\ rank next < rank l)
    x l : site md x l pc -> ok l ->
  exists y next, lreachable ge lo l next /\ site md y next pc /\ ok next /\ visible md y pc.
Proof.
  refine (normalize_until md ge lo pc ok rank (fun y => visible md y pc) _ advance x l).
  intro y. unfold visible. destruct (window md y pc); [|left; left; discriminate].
  destruct (action y); try tauto. destruct (Nat.eq_dec (S pc) (start y)); tauto.
Qed.

(** The located return has already run when the caller resumes. At
    that address the result may still be in RDX. At the next item the
    same located configuration needs the result in its assigned home. *)
Definition rep md (inv : function_call -> lconfig -> nat -> machine -> Prop) c l pc u :=
  (exists x, site md x l pc) /\ inv c l pc u.
End Listing.

(** ## From coverage to selection

    We start with the arguments that the caller put in registers
    and on the stack. We then follow each path until the processor
    stops or reaches another instruction whose proof can take over. *)
Section Driver.
Context {OutsideStep : OpenIR.effect}.
Context (family : Syntax.module -> plan_item -> bool) (honest : linkage -> Prop)
  (ready : Syntax.module -> function_call -> Prop)
  (owned : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
  (result : function_call -> procedure_exit -> machine -> outcome -> Memory.mem -> Prop)
  (linked : forall rt code, addresses rt code -> Syntax.module -> genv -> Prop)
  (sites : forall rt code, addresses rt code -> Syntax.module -> function_call -> Prop).

Definition layout_of md := allocated_layout (Abi.module_symbols md).

Record family_sound md outputs {rt} (a : addresses rt (output_lines outputs)) hs ge
    (inv : function_call -> lconfig -> nat -> machine -> Prop) : Prop := {
  seed : forall c pc, ready md c -> returns_outside a c /\ sites rt (output_lines outputs) a md c ->
    label_pc (output_lines outputs) (call_label c) = Some pc ->
    exists fr st fuel, call_frame (call_function c) (call_arguments c) = Some fr /\ (fuel < 0)%Z /\
      loaded (lo_place (layout_of md) (call_function c)) (fr_env fr) st /\ cuts outputs md pc = true /\
      rep outputs md inv c (mkLConfig (placed fr st) [] (call_memory c) fuel) pc (call_machine c);
  run_item : forall x c l pc u, family md x = true -> site outputs md x l pc -> cuts outputs md pc = true ->
    amd64_reaches a c pc u -> inv c l pc u ->
    segment owned result a hs ge (layout_of md) (cuts outputs md) (rep outputs md inv) c false l pc u
}.

(** A silent instruction cannot start a segment because the processor
    has no line to execute for it. Instead we append its located steps
    to the incoming transition. The root still executes the same line. *)
Lemma settle_segment {rt code} (a : addresses rt code) hs ge lo cut before after c l pc u :
  (forall last j v, cut j = true -> before c last j v ->
    exists next, lreachable ge lo last next /\ after c next j v) ->
  segment owned result a hs ge lo cut before c false l pc u ->
  segment owned result a hs ge lo cut after c false l pc u.
Proof.
  intros Advance Tree.
  assert (Lift : forall stop last j v, segment owned result a hs ge lo cut before c stop last j v ->
    (stop = true -> cut j = true) -> exists next, (stop = false -> next = last) /\
      lreachable ge lo last next /\ segment owned result a hs ge lo cut after c stop next j v).
  { fix IH 5. intros stop last j v T.
    destruct T as [last j v R|last mid j v name At Path Tail|last j v op suf args At Permit Next Halt Progress]; intro C.
    - destruct (Advance last j v (C eq_refl) R) as (next & Step & End).
      exists next. split; [discriminate|]. split; [exact Step|now apply leaf].
    - destruct (IH _ _ _ _ Tail (fun H => H)) as (next & _ & Step & End).
      exists last. split; [auto|]. split; [apply rt_refl|].
      eapply cross_label; [exact At|eapply rt_trans; eassumption|exact End].
    - exists last. split; [auto|]. split; [apply rt_refl|].
      eapply execute; [exact At|exact Permit| |exact Halt|exact Progress].
      intros tick dst t Go. destruct (Next tick dst t Go) as (mid & Path & Tail).
      destruct (IH _ _ _ _ Tail (fun H => H)) as (next & _ & Step & End).
      exists next. split; [eapply rt_trans; [exact Path|now apply OpenLocated.lift_run]|exact End]. }
  destruct (Lift _ _ _ _ Tree ltac:(discriminate)) as (next & Same & _ & End).
  now rewrite <- (Same eq_refl).
Qed.

(** A runtime helper accepts only calls that the processor can reach.
    We extend the schedule that reached the current instruction with
    the choice of flags for this step. The earlier choices stay fixed. *)
Lemma reaches_step {rt code} (a : addresses rt code) c pc u op suf args h j v :
  amd64_reaches a c pc u -> nth_error code pc = Some (Ins op suf args) ->
  file_step a h pc (Ins op suf args) u = Some (Go j,v) -> amd64_reaches a c j v.
Proof.
  intros (hs & tick & Run) Here Step.
  set (choices := fun n p => if Nat.ltb n tick then hs n p else h).
  exists choices,(S tick). eapply at_next; [|exact Here|].
  - eapply same_prefix; [exact Run|]. intros n p Lt. unfold choices. now rewrite (proj2 (Nat.ltb_lt n tick) Lt).
  - unfold choices. now rewrite Nat.ltb_irrefl.
Qed.

Lemma reaches_resume {rt code} (a : addresses rt code) c pc u op suf args h why v j :
  amd64_reaches a c pc u -> nth_error code pc = Some (Ins op suf args) ->
  file_step a h pc (Ins op suf args) u = Some (Halt why,v) ->
  resumes_at a (call_machine c) why v = Some j -> amd64_reaches a c j v.
Proof.
  intros (hs & tick & Run) Here Step Back.
  set (choices := fun n p => if Nat.ltb n tick then hs n p else h).
  exists choices,(S tick). eapply at_resume; [|exact Here| |exact Back].
  - eapply same_prefix; [exact Run|]. intros n p Lt. unfold choices. now rewrite (proj2 (Nat.ltb_lt n tick) Lt).
  - unfold choices. now rewrite Nat.ltb_irrefl.
Qed.

(** A helper needs evidence that the processor could reach the call.
    We extend the run along each path so the next instruction can
    use that evidence too. *)
Lemma reached_segment {rt code} (a : addresses rt code) hs ge lo cut state c stop l pc u :
  segment owned result a hs ge lo cut state c stop l pc u -> amd64_reaches a c pc u ->
  segment owned result a hs ge lo cut (fun c l pc u => state c l pc u /\ amd64_reaches a c pc u) c stop l pc u.
Proof.
  revert stop l pc u. fix IH 5. intros stop l pc u Tree.
  destruct Tree as [l pc u R|l next pc u name At Path Tail|l pc u op suf args At Permit Next Halt Progress]; intro Reach.
  - apply leaf. now split.
  - eapply cross_label; [exact At|exact Path|]. apply (IH _ _ _ _ Tail). destruct Reach as (flags & tick & Run).
    exists flags,tick. eapply at_label; eassumption.
  - eapply execute; [exact At|exact Permit| |exact Halt|exact Progress].
    intros tick j v Step. destruct (Next tick j v Step) as (next & Path & More).
    exists next. split; [exact Path|]. apply (IH _ _ _ _ More). eapply reaches_step; eassumption.
Qed.

Definition covered md := plain_module md /\ no_dropped_reads md /\ all_in_family family md = true.

Definition sound md := forall outputs rt (a : addresses rt (output_lines outputs)) hs ge,
  validated md -> covered md -> force_pieces (module_code_allocated md) = Some outputs ->
  Amd64Labels.unique_labels (output_lines outputs) = true -> environment_of md rt ge -> honest rt ->
  linked rt (output_lines outputs) a md ge ->
  exists inv, family_sound md outputs a hs ge inv.

(** The invariant can restrict the items that a run reaches. The
    driver only needs the family check at those items. *)
Lemma drive md outputs rt (a : addresses rt (output_lines outputs)) hs ge inv :
  family_sound md outputs a hs ge inv ->
  (forall x c l pc u, site outputs md x l pc -> inv c l pc u -> family md x = true) ->
  inhabited (SelectFile.selected (fun c => ready md c /\ returns_outside a c /\ sites rt (output_lines outputs) a md c)
    owned result a hs ge (layout_of md)).
Proof.
  intros [Seed Run] Check.
  constructor. apply (compose _ _ _ _ _ _ _ (cuts outputs md)
    (fun c l pc u => rep outputs md inv c l pc u /\ amd64_reaches a c pc u)).
  - intros c l pc u Cut [[[x Site] State] Reach]. apply reached_segment; [|exact Reach].
    apply (Run x c l pc u); try assumption.
    exact (Check x c l pc u Site State).
  - intros c pc [Ready Outside] At.
    destruct (Seed c pc Ready Outside At) as (fr & st & fuel & Frame & Neg & Load & Cut & R).
    exists fr,st,fuel. split; [exact Frame|]. split; [exact Neg|]. split; [exact Load|].
    split; [exact Cut|]. split; [exact R|]. exists hs,0. now apply at_entry.
Qed.

Theorem driver md (proofs : sound md) assembly rt (a : line_addresses rt assembly) hs ge :
  validated md -> covered md -> compiles_to_amd64 md assembly -> environment_of md rt ge -> honest rt ->
  linked rt assembly a md ge ->
  inhabited (SelectFile.selected (fun c => ready md c /\ returns_outside a c /\ sites rt assembly a md c)
    owned result a hs ge (layout_of md)).
Proof.
  intros Valid Covered (outputs & Built & -> & Unique) Env Honest Link.
  destruct (proofs outputs rt a hs ge Valid Covered Built Unique Env Honest Link) as [inv Run].
  apply (drive md outputs rt a hs ge inv Run). intros x c l pc u Site _.
  exact (checked family md x (proj2 (proj2 Covered)) (proj1 Site)).
Qed.

Theorem safe (proofs : forall md, sound md) md code : validated md -> covered md -> compiles_to_amd64 md code ->
  memory_safe OutsideStep honest ready owned linked sites md code.
Proof.
  exact (GIMSO OutsideStep covered honest ready owned result linked sites (fun _ H => conj (proj1 H) (proj1 (proj2 H)))
    (fun program => driver program (proofs program)) md code).
Qed.
End Driver.

(** The caller passes zero to a function in another file. The callee
    returns nine. We check the caller's actual offer, the callee's
    memory accesses and the state that reaches the thunk's epilogue. *)

From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64ProcedureLoop
  Gimso SelectRuntime PlainHandles SelectRep SelectRebind SelectRetained SelectContext SelectMap SelectMapStack
  SelectFramed SelectFramedSafety OpenIR SelectImport SelectNine SelectStubExample SelectLinkExample
  SelectCrossMap SelectCrossRun SelectCrossImage SelectCrossCut.
From Backend Require SelectInv SelectDriver SelectFamilies SelectLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition edge := mkCallSite (TAtom "invoke") (CResult (TAtom "y") W) inner
  [Arg W (Tmp (TAtom "x"))] [] (JRet (Tmp (TAtom "y"))).
Definition next := rebind shared saved_bytes.

Lemma caller_link v : v = start \/ v = result -> SelectInv.callers_linked shared input start v.
Proof.
  intros Which p o Path. assert (Only : p = 131360 /\ o = 32768).
  { induction Path as [NZ|p o Path [-> _] NZ]; destruct Which as [->| ->];
      [split|split|exfalso; apply NZ|exfalso; apply NZ]; vm_compute; reflexivity. }
  destruct Only as [-> ->]. split; [vm_compute; discriminate|]. split; [right; vm_compute; discriminate|].
  split; [exists (Some ("outer","c")); right; right; left; destruct Which as [->| ->]; vm_compute; reflexivity|].
  split; [left; vm_compute; discriminate|]. intro Nonzero. exfalso. apply Nonzero.
  destruct Which as [->| ->]; vm_compute; reflexivity.
Qed.

Lemma scan v : v = start \/ v = result -> context_slots shared input (kept frame) ArenaEntry.m v 131312.
Proof.
  intro Which. assert (Back : backed call v) by (intros x X; destruct Which as [->| ->]; reflexivity).
  assert (Range : limit input - stack_slack <= stack v <= stack input) by
    (destruct Which as [->| ->]; vm_compute; split; discriminate).
  assert (Thread : tls v = tls input) by (destruct Which as [->| ->]; vm_compute; reflexivity).
  destruct (cross_scan shared md call v _ _ (proj1 imported_return) caller_ready Back (outer_links v)
    (metadata_intact _ _ _ _ _ _ _ (retained_image v Which)) Range Thread (one_row _ Which) (slots _ Which)) as [[Shape _] _].
  split; [|exact (proj2 (slots _ Which))].
  replace (top_link input v) with (top v) by (change (top_link v v = top_link input v); unfold top_link; now rewrite Thread).
  rewrite <- Thread. unfold saved_origin in Shape. assert (NZ : (top v =? 0) = false) by
    (destruct Which as [->| ->]; vm_compute; reflexivity). rewrite NZ in Shape.
  eapply lower_floor; [|exact Shape]. destruct Which as [->| ->]; vm_compute; discriminate.
Qed.

Lemma actual_offer : offered shared caller_rt caller env table md call edge row [WInt 0] ArenaEntry.m 166 at_call frame.
Proof.
  split.
  - unfold resolved. cbn zeta. do 9 (split; [reflexivity|]). split; [exists 135; now split|].
    do 3 (split; [reflexivity|]). split; [apply same_entry|]; repeat split; vm_compute; discriminate.
  - split; [reflexivity|]. split; [eexists; reflexivity|]. split; [reflexivity|].
    split; [vm_compute; discriminate|]. split; [reflexivity|]. split.
    2: { split; [exact pushed|]. split; [exact (proj1 imported_return)|]. split; [exact caller_ready|].
      split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|].
      split; [exact (outer_links start)|]. split; [exact (one_row start (or_introl eq_refl))|].
      split; [exact (proj1 (slots start (or_introl eq_refl)))|exact sources]. }
    split; [exact (caller_link _ (or_introl eq_refl))|]. split; [intros p cap Bad; contradiction|].
    split; [intros x X; exact X|exact (scan _ (or_introl eq_refl))].
Qed.

Lemma preserved_bytes : frame_unchanged saved_bytes start result.
Proof.
  assert (All : forallb (fun x => bytes result x =? bytes start x) (region 131312 96) = true) by (vm_compute; reflexivity).
  intros x X. split; [|vm_compute; reflexivity]. apply Z.eqb_eq. apply (proj1 (forallb_forall _ _) All). apply within. exact X.
Qed.

Lemma delivered_nine : delivered_with frame next target_env child resume result (Ret (WInt 9)) ArenaEntry.m.
Proof.
  eexists _,(-1),_,(kept frame),(readonly frame),(arrays frame).
  split; [reflexivity|]. split; [lia|]. split; [apply rt_step,step_next; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact I|]. split; [reflexivity|].
  split; [intros n b Bad; contradiction|]. split; [reflexivity|]. split.
  { split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    split; [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; vm_compute; reflexivity|vm_compute; reflexivity]. }
  split; [exact (caller_link _ (or_intror eq_refl))|]. split; [vm_compute; repeat split|]. split.
  { destruct (retained_image _ (or_intror eq_refl)) as [History Locks Caches Storage Data Apart Rules Meta].
    constructor; try assumption; [apply apart_same; exact Apart|apply rules_same; exact Rules]. }
  split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|].
  split.
  { destruct (scan _ (or_intror eq_refl)) as (Shape & Words & _). split; [now split|].
    apply kept_plain. intros b Word key obj Eq Live At. split; [exact Live|now exists obj]. }
  split; [|intros _ _ n _ Room; exact Room]. constructor.
  - exact preserved_bytes.
  - intros p cap Bad. contradiction.
  - apply plain_separated. intros x X b obj Bad. contradiction.
  - intros p o Path. assert (Only : p = 131360 /\ o = 32768).
    { induction Path as [NZ|p o Path [-> _] NZ]; [split|exfalso; apply NZ]; vm_compute; reflexivity. }
    destruct Only as [-> ->]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    intros q (i & (_ & _ & Range) & _). change (0 <= i < 0) in Range. lia.
  - intros i Bad. contradiction.
  - intros b Bad. contradiction.
  - intros k i Bad. contradiction.
Qed.

Lemma built : validated dst /\ compiles_to_amd64 dst listing /\ SelectDriver.covered SelectFamilies.family dst.
Proof.
  split; [vm_compute; reflexivity|]. split; [eexists; vm_compute; easy|].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [].
Qed.

Lemma leaf_safe pc v : amd64_reaches target child pc v -> recognised listing pc /\ amd64_can_step target pc v /\
  exists ir, ir_reaches OpenIR.E_safe target_env child ir /\ forall access, amd64_attempts target pc v access ->
    owns FileCall.owned callee_rt listing child ir v access \/ capability_permits ir access.
Proof.
  intro Reach. destruct built as (Valid & Compiled & Family).
  refine (SelectFamilies.safe OpenIR.E_safe next (fun _ => None) dst listing ltac:(intro Needed; discriminate) Valid Family Compiled _ target target_env child pc v
    _ _ _ (conj (or_introl eq_refl) (conj (proj1 child_ready) _)) (proj2 child_ready) Reach).
  - unfold next. apply honest_rebind; [constructor; intros; contradiction|apply runtime_ok; now right].
  - apply function_environment; [exact no_data|]. split; [reflexivity|]. split; [intros n p Bad; contradiction|intros; discriminate].
  - apply SelectLibrary.no_imports. split; [exact closed_leaf|]. split; [reflexivity|].
    split; [|split; [|split; [reflexivity|SelectFamilies.closed_values]]].
    + intros (_ & _ & _ & _ & f & b & src & [E|[]] & B & I & _). injection E as <-. destruct B as [<-|[]]. contradiction.
    + intros n g (_ & _ & f & b & d & args & [E|[]] & B & I). injection E as <-. destruct B as [<-|[]]. contradiction.
  - vm_compute. reflexivity.
Qed.

Lemma to_edge : execute caller 50 5 input = Some (Go 166,at_call).
Proof.
  assert (A : option_map fst (execute caller 50 5 input) = Some (Go 166)) by (vm_compute; reflexivity).
  unfold at_call. destruct (execute caller 50 5 input) as [[act t]|]; [injection A as E; now subst|discriminate].
Qed.

Lemma from_leaf : execute target 12 5 start = Some (Halt (Procedure (Returned resume)),result) /\
  call_helper caller_rt impl at_call = Some result.
Proof.
  assert (A : option_map fst (execute target 12 5 start) = Some (Halt (Procedure (Returned resume)))) by (vm_compute; reflexivity).
  change (call_helper caller_rt impl at_call) with (dispatch impl at_call).
  unfold result,dispatch. fold start. destruct (execute target 12 5 start) as [[act t]|]; [|discriminate].
  injection A as E. subst act. now split.
Qed.

(** We use the same machine state on both sides of each transfer.
    The first file reaches the indirect call, the second file returns
    to the next line, and the first file returns to its own caller.
    This link keeps the caller's thunk, unlike a link where a definition
    in the same unit [exports the matching signature](https://filnix.org/stream/b-2026-12-29-weak-thunk-override.html). *)
Theorem two_files : validated md /\ compiles_to_amd64 md code /\ validated dst /\ compiles_to_amd64 dst listing /\
  honest shared caller_rt /\ amd64_reaches caller call 166 at_call /\
  offered shared caller_rt caller env table md call edge row [WInt 0] ArenaEntry.m 166 at_call frame /\
  registered_at shared input child frame saved_bytes /\ address_of target 5 = word_at at_call (get_reg S64 RSI at_call) /\
  ready_at_link next dst child target /\
  (forall pc v, amd64_reaches target child pc v -> recognised listing pc /\ amd64_can_step target pc v /\
    exists ir, ir_reaches OpenIR.E_safe target_env child ir /\ forall access, amd64_attempts target pc v access ->
      owns FileCall.owned callee_rt listing child ir v access \/ capability_permits ir access) /\
  amd64_stops target child (Procedure (Returned resume)) result /\ call_helper caller_rt impl at_call = Some result /\
  delivered_with frame next target_env child resume result (Ret (WInt 9)) ArenaEntry.m /\
  E_safe env edge [WInt 0] ArenaEntry.m (Ret (WInt 9)) ArenaEntry.m /\
  amd64_reaches caller call 167 result /\
  exists t, amd64_stops caller call (Procedure (Returned 0)) t /\ get_reg S64 RDX t = 9.
Proof.
  destruct imported_return as [Valid [Compiled _]]. destruct built as [V [C _]].
  destruct (executed caller call 50 5 input 0 (Go 166) at_call ltac:(apply at_entry; reflexivity) to_edge) as [tick At].
  split; [exact Valid|]. split; [exact Compiled|]. split; [exact V|]. split; [exact C|].
  split; [apply runtime_ok; now left|]. split; [now exists quiet,tick|]. split; [exact actual_offer|].
  split; [exact registered_stack|]. split; [vm_compute; reflexivity|]. split; [exact child_ready|].
  split; [exact leaf_safe|]. split.
  { refine (executed target child 12 5 start 0 (Halt (Procedure (Returned resume))) result _ _);
      [apply at_entry; reflexivity|exact (proj1 from_leaf)]. }
  split; [exact (proj2 from_leaf)|]. split; [exact delivered_nine|].
  split; [apply LinkedIR.accept_library, effect_nine; [exact (initial_bytes _ _ _ caller_ready)|reflexivity]|].
  assert (Next : exists k, arrives caller quiet (call_label call) input k 167 result).
  { exists (S tick). eapply at_next; [exact At|exact (proj1 (proj2 actual_offer))|].
    change (file_step caller (quiet tick 166) 166 fast_line at_call = Some (Go 167,result)).
    rewrite (indirect_external caller (quiet tick 166) 166 fast_line (mkAddress RSI 0) at_call impl eq_refl
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    change (helper_result caller_rt 166 impl at_call = Some (Go 167,result)).
    unfold helper_result. now rewrite (proj2 from_leaf). }
  split; [now exists quiet|]. destruct Next as [k Next].
  assert (Done : option_map (fun z => (fst z,get_reg S64 RDX (snd z))) (execute caller 16 167 result) =
    Some (Halt (Procedure (Returned 0)),9)) by (vm_compute; reflexivity).
  destruct (execute caller 16 167 result) as [[act t]|] eqn:Finish; [|discriminate].
  injection Done as Exit Nine. subst act.
  exists t. split; [exact (executed caller call 16 167 result k (Halt (Procedure (Returned 0))) t Next Finish)|exact Nine].
Qed.

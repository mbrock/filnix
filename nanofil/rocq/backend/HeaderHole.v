(** A packet caller can preserve an unmapped byte in the thread header.
    The loader tables and the [[snapshot]] remain readable. The child
    still needs the original admission proof to read the stack limit.
    No top-level theorem uses this counterexample. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks Gimso Amd64NativeHeap
  Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectFootprint SelectRuntime SelectTerms
  SelectContext SelectMap SelectFramedSafety SelectCrossMap SelectImport SelectCrossEdge FunctionImage.
From Backend Require SelectFreeLink ImageViews.
From Backend Require Import SelectRebind SelectRetained SelectMapStack SelectMapOrigin SelectStack SelectFramed OpenIR Amd64Survives Amd64StaticUsesLines.
From Backend Require SelectInv LinkedIR SelectCrossCut.
Import ListNotations SelectContext SelectCrossMap.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectIndirectLink FileCuts.
From Backend Require ImageOrigin SelectGenericSend Receipt History.
From Backend Require Import GenericMiss ImageExtended.
From Backend Require BufferedOrigin.
From Backend Require BufferBody BufferEntry.
From Backend Require MachineReplay FastPair ImageFold BufferedEvent SelectVariadicStep.
From Backend Require Import SelectHeap LocatedMemory.
From Backend Require Import RelayFirst.
From Backend Require DirectInventory.
From Backend Require BackingStep.
Import RelayFirst.Pair.

(** Remove just the first byte of the thread header. The other bytes
    still encode the stack limit, the function pointer and the wide integer. *)
Definition hole v := mkMachineState (regs v) (flags v) (bytes v) (fun x => negb (x =? 128)) (x87 v) (xmm_bits v).
Definition packet x := if x =? 257 then 16 else if x =? 513 then 16 else
  if x =? 264 then 7 else if x =? 268 then 1 else data x.
Definition input := hole (set_reg S64 RDX 16 (set_bytes packet Pair.input)).
Definition first := mkFunctionCall ".Lsend..generic" send (call_arguments Pair.first) ArenaEntry.m input.
Definition how := BufferedOrigin.packet (call_arguments first) (call_arguments first).
Definition u := hole Pair.u.
Definition child := mkFunctionCall impl narrow [WInt wide] ArenaEntry.m (push_address u k).
Definition sent := call_machine child.
Definition frame := Context input (BufferedOrigin.lent first) k [131336] saved_bytes (plain (fun _ => False))
  (fun _ => false) (arrays_of sent) (args_of narrow).

(** Every address above the missing byte remains readable. *)
Lemma good x : 128 < x -> mapped input x = true.
Proof. change (128 < x -> negb (x =? 128) = true). intros. destruct (Z.eqb_spec x 128); [lia|reflexivity]. Qed.

(** The inline argument buffer starts above the hole. *)
Lemma inline c : tls (call_machine c) = 128 -> limit (call_machine c) = 131072 ->
  mapped (call_machine c) = mapped input -> inline_space c.
Proof.
  intros T L M. unfold inline_space,cc,cc_at,stack_slack. rewrite T,L,M.
  split; [vm_compute;easy|]. intros x X. split; [apply good|]; lia.
Qed.
(** The hole misses all the loader's origin records. *)
Lemma tables : origin_tables w src input.
Proof.
  destruct (initial_origins _ _ _ caller_ready) as [Counts [Listed Meta]].
  split.
  - intros f [E|[E|[]]] which Kind; injection E as Eq; subst f;
    destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
      [left; reflexivity| |right; left; reflexivity| |right;right;left;reflexivity| |right;right;right;left;reflexivity|];
      intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split; vm_compute; reflexivity.
  - split.
    + intros o info (key & Rows); repeat destruct Rows as [E|Rows]; try contradiction; injection E as H B C; subst; vm_compute; easy.
    + intros x X. split; [apply good; pose proof (meta _ X);lia|exact (proj2 (Meta x X))].
Qed.
Definition incoming := mkCallSite (TAtom "entry") (CResult (TAtom "r") L) (fn_name send)
  [Arg P (Tmp (TAtom "fn"));Arg L (Tmp (TAtom "x"))] [] (JRet (Tmp (TAtom "r"))).

(** The packet entry check reads the arguments without checking the
    first byte of the thread header. *)
Lemma sender : BufferedOrigin.source w src first how.
Proof.
  split; [now left|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - constructor.
    + left;reflexivity.
    + exact (initial_bytes _ _ _ caller_ready).
    + exact (initial_regions _ _ _ caller_ready).
    + reflexivity.
    + intros n lo x Row Range. pose proof (pin _ _ Row). rewrite (BufferEntry.buffer_loan first eq_refl).
      change (~ (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768)). unfold function_bytes in Range. lia.
    + split; [intros n lk a items l flags [Bad|[Bad|[]]];discriminate|intros;discriminate].
    + exact tables.
    + exists (plain (fun _ => False)),(fun _ => false). split; [intros x Bad;contradiction|].
      split; [intros p cap Bad; contradiction|]. split; [intros x Bad; contradiction|].
      split; [intros p cap Bad;contradiction|]. split; [intros b Bad;contradiction|].
      split; [intros h i Bad;contradiction|split;intros b Bad;contradiction].
    + apply flat_locals; [reflexivity|]. intros g [E|[E|[]]]; injection E as <-; reflexivity.
    + apply inline;reflexivity.
    + intros x X. apply good. change (98304 <= x < 131408) in X. lia.
  - split.
    + constructor.
      * exists (plain (fun _ => False)). apply PlainHandles.empty_callers. reflexivity.
      * intros p0 cap Bad;contradiction.
      * intros x Bad;contradiction.
      * exact tables.
      * intros;discriminate.
      * intros; now split.
    + exists incoming,None,(plain (fun _ => False)),(fun _ => false). eexists. split; [|reflexivity].
      split; [reflexivity|]. split; [vm_compute;easy|]. split; [reflexivity|]. split; [reflexivity|].
      split.
      * split; [exists 4096,4096;split; [split;reflexivity|split;[reflexivity|right;left;exists (fn_name narrow);vm_compute;repeat split;easy]]|].
        split; [exists wide,0;vm_compute;repeat split|exact I].
      * split; repeat constructor; vm_compute; easy.
Qed.
(** The return address write depends only on the stack pointer and bytes. *)
Lemma same_push v z : bytes (push_address (hole v) z) = bytes (push_address v z).
Proof. reflexivity. Qed.

(** The suspended caller still protects the loader's metadata. *)
Lemma retained_image : SelectContext.retained w input ArenaEntry.m sent (kept frame) (readonly frame) (arrays frame).
Proof.
  constructor.
  - left. reflexivity.
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros g Bad. contradiction.
  - intros t Map Change. constructor; intros; contradiction.
  - intros n g flag. discriminate.
  - intros x P b obj Bad. contradiction.
  - apply PlainHandles.empty_shadows.
  - intros x X. split; [|reflexivity]. pose proof (proj1 (metadata_intact _ _ _ _ _ _ _ RelayFirst.retained_image x X)) as Eq.
    change (bytes (push_address (hole Pair.u) k) x = packet x). rewrite same_push.
    change (bytes (push_address Pair.u k) x = data x) in Eq. rewrite Eq. unfold packet. pose proof (meta _ X).
    repeat match goal with |- context [x =? ?a] => destruct (Z.eqb_spec x a) end; try lia;reflexivity.
Qed.
(** The collector can read the stack registration without touching the hole. *)
Lemma registered_stack : SelectImport.registered_generic w input child frame saved_bytes.
Proof.
  split.
  - split.
    + intros x X. change (131328 <= x < 131408) in X. split; [exact X|].
      change (~ (98304 <= x < 131328 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
    + split; [intros p cap Bad;contradiction|].
    split; [intros x X n g flag;discriminate|]. split; [intros p cap Bad;contradiction|].
    split; [apply PlainHandles.plain_separated; intros x X b obj Bad|split; intros i Bad];contradiction.
  - split.
    + intro x. split; [intro X; right; split; [exact X|]|intros [Bad|[X _]]; [contradiction|exact X]].
      change (131328 <= x < 131408) in X. change (~ (98304 <= x < 131328 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
    + split; [intros x cap; change (False <-> False \/ False); tauto|].
    split; [intros b; change (False <-> False \/ False); tauto|].
    split.
    * intros i. split; [intros Bad; contradiction|intros [_ [Bad _]]; contradiction].
    * intros h i. split; [intros Bad|intros [_ Bad]]; contradiction.
Qed.
(** The sender contributes one row to the stack map. *)
Lemma one_row : rows w src input sent (top sent).
Proof.
  assert (Plan : exists pl rc, lower_function (module_symbols src) send = Some pl /\
    allocated_context (module_symbols src) send pl = Some rc /\
    frame_link rc input = 131336 /\ at_slot input (SelectRep.depth rc) = 131328).
  { eexists. eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. repeat split. }
  destruct Plan as (pl & rc & Lower & Ctx & Link & Floor).
  replace (top sent) with (frame_link rc input) by (rewrite Link; vm_compute; reflexivity).
  eapply local; [now left|exact Lower|exact Ctx|rewrite Link; discriminate| | |lia|].
  - rewrite Link. vm_compute in Lower. injection Lower as Eq; subst pl.
    split; [vm_compute;discriminate|]. split; [reflexivity|]. split; [eexists;left;reflexivity|].
    split; [intros d [-> | [-> | ->]];reflexivity|repeat split].
  - rewrite Floor. clear. vm_compute; discriminate.
  - rewrite Link. replace (word_at sent 131336) with (top input) by (vm_compute; reflexivity). constructor.
Qed.

(** No older caller needs a link in the new machine. *)
Lemma outer_links v : surviving input v.
Proof. intros p o Link. assert (NZ : top input <> 0) by (induction Link; assumption). contradiction NZ. reflexivity. Qed.


(** The sender keeps its pointer slots above the hole. *)
Lemma slots : mapped_slots w input (kept frame) ArenaEntry.m sent.
Proof.
  split; [intros x X; reflexivity|].
  assert (Only : forall p o, frame_chain sent (top_link input sent) (word_at sent (top_link input sent+8)) p o -> p = 131336 /\ o = 16543).
  { intros p o Path. induction Path as [NZ|p o Path [-> _] NZ];
      [split|exfalso; apply NZ]; vm_compute; reflexivity. }
  split; [|split]; intros p o Path; destruct (Only _ _ Path) as [-> ->].
  - intros i I. change (0 <= i < 1) in I; assert (i=0) by lia; subst i;
      right;right;left;exists (fn_name narrow);vm_compute;reflexivity.
  - split; [vm_compute; congruence|].
    intros i (_ & _ & I). change (1 <= i < 1) in I; lia.
  - intros i (_ & _ & I). change (1 <= i < 1) in I; lia.
Qed.

(** The saved link leads straight to the end of the chain. *)
Lemma caller_link : SelectInv.callers_linked w input sent sent.
Proof.
  intros p o Path. assert (Only : p = 131336 /\ o = 16543).
  { induction Path as [NZ|p o Path [-> _] NZ];
      [split|exfalso; apply NZ]; vm_compute; reflexivity. }
  destruct Only as [-> ->]. split; [vm_compute; discriminate|]. split; [right; vm_compute; discriminate|].
  split; [exists (Some ("send","c")); left; vm_compute; reflexivity|].
  split; [left; vm_compute; discriminate|]. intro Nonzero. exfalso. apply Nonzero.
  vm_compute; reflexivity.
Qed.

(** The collector can finish its scan at the sender's frame. *)
Lemma scan : context_slots w input (kept frame) ArenaEntry.m sent 131328.
Proof.
  split; [|exact (proj2 slots)]. split.
  - exists [131336]. vm_compute; easy.
  - intros p o Path. assert (Only : p = 131336 /\ o = 16543).
    { induction Path as [NZ|p o Path [-> _] NZ];
        [split|exfalso; apply NZ]; vm_compute; reflexivity. }
    destruct Only as [-> ->]. split; [lia|]. split; [reflexivity|].
    split; [reflexivity|]. split.
    + unfold frame_apart_at,cc_at. change (tls input) with 128. split; [split; [right;lia|intros;lia]|].
      intros ix I. change (0 <= ix < 1) in I; split; [right;lia|intros;lia].
    + split; [discriminate|]. split; [reflexivity|].
      split; [exists (Some ("send","c"));left;vm_compute;reflexivity|].
      clear. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [vm_compute;easy|]. intros ix Ix. change (0 <= ix < 1) in Ix.
      assert (ix=0) by lia. subst ix. reflexivity.
Qed.
Definition args0 := buffer_args (site_args site).

(** The child sees the original word before conversion. *)
Lemma cells K : SelectGenericSend.packet_at child (home_lower w K ArenaEntry.m (readonly frame) sent) sent 0 args0 [WInt wide].
Proof. split; [exists wide,0;vm_compute;repeat split|exact I]. Qed.

(** The transfer preserves the packet and the suspended frame. *)
Lemma arrived : entered_generic frame w child args0.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; reflexivity|].
  split; [intros; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; easy|]. split; [exact retained_image|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split; [intros x cap Bad; contradiction|]. split; [apply PlainHandles.plain_separated; intros x X b r Bad; contradiction|].
  split; [exact (initial_bytes _ _ _ caller_ready)|]. destruct (initial_regions _ _ _ caller_ready) as [Fit Empty].
  split; [exact Fit|]. split; [exact Empty|]. split; [apply inline; reflexivity|].
  split; [vm_compute; lia|]. split; [vm_compute; reflexivity|apply cells].
Qed.
Definition receipt v := exists o t, Receipt.receipt (LinkedIR.E_link link) w ga gb frame saved_bytes child k v site o t.
Definition mode := BufferedOrigin.packet [WInt 7] [WInt wide].

(** The signature miss admits this transfer even with the missing byte. *)
Lemma instance : GenericMiss.miss files locate no_reloc V link i p u j 60 empty_frame first how saved_bytes child mode receipt.
Proof.
  exists child,site. eexists. exists frame,[WInt 7],(Some ([L],[])). eexists.
  split; [|repeat split;reflexivity].
  split; [reflexivity|]. split.
  { intros n b0 T. discriminate. }
  split; [vm_compute;reflexivity|]. split; [split; [vm_compute;lia|vm_compute;easy]|].
  split; [split; [vm_compute;reflexivity|intros z Ne; unfold files; destruct (Fin.eq_dec z i); [congruence|vm_compute;reflexivity]]|].
  exists [WInt wide],narrow,impl,135,input.
  split.
  - eexists _,(-1). split; [reflexivity|]. eapply rt_trans; [apply rt_step,open_core,step_next;reflexivity|].
    apply rt_step,open_core,step_next;reflexivity.
  - split; [split; [reflexivity|exists (TAtom "q"),4096;repeat split]|]. split; [reflexivity|].
    split; [exists send; eexists; exists (TAtom "q"); split; [now left|split; [now left|right;now left]]|].
    do 2 (split; [reflexivity|]). split; [left;reflexivity|]. split; [reflexivity|]. split; [right;vm_compute;easy|]. split; [vm_compute;easy|].
    do 2 (split; [vm_compute;reflexivity|]). do 8 (split; [reflexivity|]).
    split; [|split; [|split;[exact arrived|split;[exact registered_stack|vm_compute; easy]]]].
    + split; [exact caller_link|]. split; [intros x cap Bad; contradiction|].
      split; [intros x X;exact X|exact scan].
    + split; [|apply cells]. split; [vm_compute;reflexivity|]. split; [exact sender|].
      split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute;easy|].
      split; [exact (outer_links sent)|]. split; [exact one_row|]. exact (proj1 slots).
Qed.
(** The inventory agrees with the initial machine, but the child cannot
    read every byte of the thread header. *)
Lemma missing : DirectInventory.anchor w Pair.first first /\ ~ BackingStep.stack_backed child.
Proof.
  split.
  - split; [reflexivity|]. intros x X. split; [|apply good;pose proof (meta _ X);lia].
    change (packet x = data x). unfold packet. pose proof (meta _ X). repeat match goal with |- context [x =? ?a] => destruct (Z.eqb_spec x a) end;try lia;reflexivity.
  - intros (_ & _ & Map). specialize (Map 128).
    change (98304 <= 128 < 131328 \/ 128 <= 128 < 152 -> false = true) in Map.
    assert (Bad : false = true) by (apply Map;lia). discriminate.
Qed.

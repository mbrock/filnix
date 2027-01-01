(** The caller keeps its function pointer on the stack during the call.
    We check the saved slot at entry and return, then read the callee's
    result from the machine that resumed the caller. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld Amd64Checks Gimso Amd64NativeHeap
  Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectFootprint SelectRuntime SelectTerms
  SelectContext SelectMap SelectFramedSafety SelectCrossMap SelectImport SelectCrossEdge FunctionImage.
From Backend Require SelectFreeLink ImageViews.
From Backend Require Import SelectRebind SelectRetained SelectMapStack SelectMapOrigin SelectStack SelectFramed OpenIR Amd64Survives Amd64StaticUsesLines.
From Backend Require SelectInv LinkedIR SelectCrossCut PlainHandles.
From Backend Require Import FastPair FastEntry.
Import ListNotations SelectContext SelectCrossMap.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition result := match run 52 with Some (_,_,_,v) => v | None => input end.
Definition saved_bytes := Footprint (fun x => 131328 <= x < 131408) (fun _ _ => False).
Definition frame := Context input (lent first) k [131336] saved_bytes (plain (fun _ => False))
  (fun _ => false) (arrays_of sent) (args_of narrow).
Lemma retained_image v : v = sent \/ v = result ->
  SelectContext.retained w input ArenaEntry.m v (kept frame) (readonly frame) (arrays frame).
Proof.
  intros Which.
  constructor.
  - reflexivity.
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros g Bad. contradiction.
  - intros t Map Change. constructor; intros; contradiction.
  - intros n g flag. discriminate.
  - intros x P b obj Bad. contradiction.
  - apply PlainHandles.empty_shadows.
  - intros x X. pose proof (meta _ X) as Range.
    assert (All : forallb (fun y => (bytes sent y =? data y) && (bytes result y =? data y))
      (SelectCrossCut.region 2048 16 ++ SelectCrossCut.region 4080 40 ++ SelectCrossCut.region 16543 23 ++
       SelectCrossCut.region 1024 44 ++ SelectCrossCut.region 1280 44) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=x) in All.
    + rewrite andb_true_iff,!Z.eqb_eq in All. destruct Which as [->| ->]; split;
        [exact (proj1 All)|reflexivity|exact (proj2 All)|reflexivity].
    + rewrite !in_app_iff. destruct X as [Free|[(o & info & (key & [E|[E|[]]]) & R)|[(n & lo & Found & R)|(b & Bad & _)]]]; try contradiction.
      * left. apply SelectCrossCut.within. exact Free.
      * injection E as Key B C. subst. right; right. destruct R; [left|right;left]; apply SelectCrossCut.within; cbn; lia.
      * injection E as Key B C. subst. right; right. destruct R; [left|right;right]; apply SelectCrossCut.within; cbn; lia.
      * right; left. rewrite (pin _ _ Found) in R. unfold function_bytes in R. apply SelectCrossCut.within; cbn; lia.
Qed.

Lemma pushed : entered frame w child.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; reflexivity|].
  split; [reflexivity|]. split; [right; intros i [Bad|[]]; discriminate|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; easy|].
  split; [exact (retained_image _ (or_introl eq_refl))|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split; [intros p cap Bad; contradiction|].
  split; [apply PlainHandles.plain_separated; intros x X b obj Bad; contradiction|]. split; [exact (initial_bytes _ _ _ caller_ready)|].
  destruct (initial_regions _ _ _ caller_ready) as [Fit Empty]. split; [exact Fit|]. split; [exact Empty|].
  split; [constructor; [reflexivity|constructor]|]. unfold packet_at. cbn zeta. apply paired_one. vm_compute. reflexivity.
Qed.

Lemma valid_stack : SelectImport.registration_valid w input child frame saved_bytes.
Proof.
  split.
  - intros x X. change (131328 <= x < 131408) in X. split; [exact X|].
    change (~ (98304 <= x < 131328 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
  - split; [intros p cap Bad; contradiction|]. split; [intros x X n g flag; discriminate|].
    split; [intros p cap Bad; contradiction|]. split; [apply PlainHandles.plain_separated; intros x X b obj Bad|split; intros i Bad]; contradiction.
Qed.

Lemma registered_stack : SelectImport.registered_at w input child frame saved_bytes.
Proof.
  split; [exact valid_stack|]. split.
  - intro x. split; [intro X; right; exact (proj1 valid_stack x X)|].
    intros [Bad|[X _]]; [contradiction|exact X].
  - split; [intros x cap; change (False <-> False \/ False); tauto|].
    split; [intros b; change (False <-> False \/ False); tauto|].
    split.
    + intros i. split; [intros Bad; contradiction|intros [_ [Bad _]]; contradiction].
    + intros h i. split; [intros Bad|intros [_ Bad]]; contradiction.
Qed.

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
    split; [intros;reflexivity|repeat split].
  - rewrite Floor. clear. vm_compute; discriminate.
  - rewrite Link. replace (word_at sent 131336) with (top input) by (vm_compute; reflexivity). constructor.
Qed.

Lemma outer_links v : surviving input v.
Proof. intros p o Link. assert (NZ : top input <> 0) by (induction Link; assumption). contradiction NZ. reflexivity. Qed.

Lemma slots v : v = sent \/ v = result -> mapped_slots w input (kept frame) ArenaEntry.m v.
Proof.
  intro Which. split; [intros x X; destruct Which as [->| ->]; reflexivity|].
  assert (Only : forall p o, frame_chain v (top_link input v) (word_at v (top_link input v+8)) p o -> p = 131336 /\ o = 16543).
  { intros p o Path. induction Path as [NZ|p o Path [-> _] NZ]; destruct Which as [->| ->];
      [split|split|exfalso; apply NZ|exfalso; apply NZ]; vm_compute; reflexivity. }
  split; [|split]; intros p o Path; destruct (Only _ _ Path) as [-> ->].
  - intros i I. destruct Which as [->| ->]; change (0 <= i < 1) in I; assert (i=0) by lia; subst i;
      right;right;left;exists (fn_name narrow);vm_compute;reflexivity.
  - split; [destruct Which as [->| ->]; vm_compute; congruence|].
    intros i (_ & _ & I). destruct Which as [->| ->]; change (1 <= i < 1) in I; lia.
  - intros i (_ & _ & I). destruct Which as [->| ->]; change (1 <= i < 1) in I; lia.
Qed.

Lemma sources : argument_sources w frame child.
Proof.
  split; [intros n p b|intros n p h i];
    cbn [child invoke callee bind call_function call_arguments bindings narrow fn_params combine fold_left put Term.lookup];
    destruct (name_eqb _ _); discriminate.
Qed.

Lemma caller_link v : v = sent \/ v = result -> SelectInv.callers_linked w input sent v.
Proof.
  intros Which p o Path. assert (Only : p = 131336 /\ o = 16543).
  { induction Path as [NZ|p o Path [-> _] NZ]; destruct Which as [->| ->];
      [split|split|exfalso; apply NZ|exfalso; apply NZ]; vm_compute; reflexivity. }
  destruct Only as [-> ->]. split; [vm_compute; discriminate|]. split; [right; vm_compute; discriminate|].
  split; [exists (Some ("send","c")); left; destruct Which as [->| ->]; vm_compute; reflexivity|].
  split; [left; vm_compute; discriminate|]. intro Nonzero. exfalso. apply Nonzero.
  destruct Which as [->| ->]; vm_compute; reflexivity.
Qed.

Lemma scan v : v = sent \/ v = result -> context_slots w input (kept frame) ArenaEntry.m v 131328.
Proof.
  intro Which. split; [|exact (proj2 (slots _ Which))]. split.
  - exists [131336]. destruct Which as [->| ->]; vm_compute; easy.
  - intros p o Path. assert (Only : p = 131336 /\ o = 16543).
    { induction Path as [NZ|p o Path [-> _] NZ]; destruct Which as [->| ->];
        [split|split|exfalso; apply NZ|exfalso; apply NZ]; vm_compute; reflexivity. }
    destruct Only as [-> ->]. split; [lia|]. split; [destruct Which as [->| ->];reflexivity|].
    split; [destruct Which as [->| ->];reflexivity|]. split.
    + unfold frame_apart_at,cc_at. change (tls input) with 128. split; [split; [right;lia|intros;lia]|].
      intros ix I. destruct Which as [->| ->]; change (0 <= ix < 1) in I; split; [right;lia|intros;lia|right;lia|intros;lia].
    + split; [discriminate|]. split; [destruct Which as [->| ->];reflexivity|].
      split; [exists (Some ("send","c"));left;destruct Which as [->| ->];vm_compute;reflexivity|].
      clear -Which. destruct Which as [->| ->]; vm_compute; repeat split; intros; easy.
Qed.

Lemma preserved_bytes : frame_unchanged saved_bytes sent result.
Proof.
  assert (All : forallb (fun x => bytes result x =? bytes sent x) (SelectCrossCut.region 131328 80) = true) by (vm_compute; reflexivity).
  intros x X. split; [|vm_compute; reflexivity]. apply Z.eqb_eq. apply (proj1 (forallb_forall _ _) All). apply SelectCrossCut.within. exact X.
Qed.

Lemma delivered_seven : delivered_open_with (LinkedIR.E_link link) frame (rebind w saved_bytes) gb child k result (Ret (WInt 7)) ArenaEntry.m.
Proof.
  eexists _,(-1),_,(kept frame),(readonly frame),(arrays frame).
  split; [reflexivity|]. split; [lia|]. split; [apply rt_step,open_core,step_next; reflexivity|].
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
  - apply PlainHandles.plain_separated. intros x X b obj Bad. contradiction.
  - intros p o Path. assert (Only : p = 131336 /\ o = 16543).
    { induction Path as [NZ|p o Path [-> _] NZ]; [split|exfalso; apply NZ]; vm_compute; reflexivity. }
    destruct Only as [-> ->]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    intros q (i & (_ & _ & Range) & _). change (1 <= i < 1) in Range. lia.
  - intros i Bad. contradiction.
  - intros b Bad. contradiction.
  - intros h i Bad. contradiction.
Qed.

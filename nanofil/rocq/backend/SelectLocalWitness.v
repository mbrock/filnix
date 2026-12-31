(** The two-slot arena can serve a function that needs both heap and
    local storage. Its history records heap payloads even when a
    [[poll]] intervenes between initialization and return. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditTable Amd64File Amd64Poll Amd64Compiled Amd64AuditCompiler Amd64AuditInterface
  Amd64AuditWorld SelectTerms SelectRep Gimso SelectRuntime SelectLocalSpace SelectLocalPath.
Import ListNotations Loop.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma local_history v m t : arena_history v m -> local_change (16,32) m t -> arena_history v t.
Proof.
  intros [Store Data Used Zero Plain] Change. destruct Change as
    [b n Lo Hi Size End Fresh|b e t Lo Hi At Regs Same|b e rs Lo Hi Size End At Repl];
    cbn [fst snd] in *; constructor; try assumption.
  - intros x Range. cbn [allocated m_bytes local_req req_extent]. rewrite (proj2 (Z.ltb_ge x (b+n)) ltac:(lia)),andb_false_r. now apply Store.
  - intros x Range. cbn [allocated m_bytes m_aux local_req req_extent]. rewrite (proj2 (Z.ltb_ge x (b+n)) ltac:(lia)),andb_false_r. now apply Data.
  - intros d r. cbn [allocated m_regions object_region r_id].
    destruct (oid_eqb (new_id m b) d) eqn:E.
    2: { rewrite lookup_retire. destruct (object_region d (m_regions m)) as [s|] eqn:F; [|discriminate]. intro H. injection H as <-. exact (Used _ _ F). }
    apply oid_eqb_eq in E; subst d. intro F. injection F as <-. left.
    destruct Fresh as (_ & Al & _). change (b mod 16 = 0) in Al.
    pose proof (Z.div_mod b 16 ltac:(lia)).
    change (b = 16 /\ 16 <= b+n <= 32). lia.
  - intros x Range. cbn [allocated atomic_address]. rewrite (Plain x Range). now destruct (_ && _)%bool.
  - intros x Range. rewrite (proj1 (Same x ltac:(lia))). now apply Store.
  - intros x Range. destruct (Same x ltac:(lia)) as (E & A & _). rewrite E,A. now apply Data.
  - rewrite Regs. exact Used.
  - intros x Range. rewrite (proj2 (proj2 (Same x ltac:(lia)))). now apply Plain.
  - intros d r. cbn [m_regions]. rewrite (object_region_replace _ _ _ _ d Repl eq_refl).
    destruct (oid_eqb d b) eqn:E; [apply oid_eqb_eq in E; subst d|apply Used]. intro F. injection F as <-.
    destruct (Used _ _ At) as [[Eq _]|[Slot _]]; [left; cbn [r_end]; lia|destruct Slot; lia].
Qed.

Lemma local_ready : ready_all arena_world program c.
Proof.
  assert (Above : above_arena s) by (vm_compute; easy).
  assert (Hist : arena_history s ArenaEntry.m).
  { constructor; [|intros x _; split; [vm_compute; easy|split; [reflexivity|now left]]|discriminate|reflexivity|reflexivity].
    intros x Range. unfold s. cbn [set_bytes bytes mapped].
    repeat match goal with |- context [x =? ?y] => destruct (Z.eqb_spec x y); [lia|] end.
    exact (arena_storage _ _ (initial_history _ _ _ arena_ready) x Range). }
  split; [constructor|].
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros g i [E|[]] Found. injection E as <-.
         change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|].
    exists spec, (Amd64AuditWorld.World s ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor.
      * vm_compute. easy.
      * reflexivity.
      * vm_compute. easy.
      * vm_compute. easy.
      * left. vm_compute. easy.
      * intros r Bad. contradiction.
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (SelectFootprint.plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [apply no_frames; [reflexivity|intros b r Bad; contradiction]|].
      split; [intros n; exact I|].
      split; [intros n g flag; discriminate|]. split; [|split; [split; [intros lw b flag|intros lw n]; intros (d & r & a & Bad & _); contradiction|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]]].
      split.
      * intros fn [E|[]] which Kind. injection E as Eq. subst fn.
        destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
          [do 3 right; left; reflexivity| |do 4 right; left; reflexivity|];
          intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split.
      * split; [intros o info (key & [E|[E|[E|[E|[E|[]]]]]]); injection E as A B C; subst; vm_compute; easy|].
        intros x Meta. split; [reflexivity|]. pose proof (arena_meta _ Meta).
        change (~ (98304 <= x < 131400+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). lia.
  - exact Hist.
  - intros n b x Bad. discriminate.
  - exact (initial_bytes _ _ _ arena_ready).
  - exact (initial_regions _ _ _ arena_ready).
  - reflexivity.
  - split; [intros n lk a items link flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[<-|[]]]; [destruct I as [Bad|[Bad|[]]]; discriminate|contradiction].
  - intros n g sig (((f & b & d & [E|[]] & B & I) & _) & _). injection E as <-.
    destruct B as [<-|[<-|[]]]; [destruct I as [Bad|[Bad|[]]]; discriminate|contradiction].
  - intros n ((g & b & d & args & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[<-|[]]]; [destruct I as [Bad|[Bad|[]]]; discriminate|contradiction].
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[<-|[]]]; [destruct I as [Bad|[Bad|[]]]; discriminate|contradiction].
  - intros v t mem Old Change. split; [|reflexivity]. eapply arena_private; [exact Above|exact Old|exact Change].
  - intros v t mem K ro arrays b obj a z value Old Heap Keep Found _ Lo Hi Map Write.
    pose proof (arena_retained _ _ _ _ _ Old Heap _ _ Keep Found) as [Slot _].
    split; [exact (arena_store _ _ _ _ _ _ _ _ Old Slot Found Lo Hi Map Write)|reflexivity].
  - intros v t mem K ro arrays b obj a p lw Old Heap Keep Found _ _ NZ.
    contradiction (NZ (arena_no_array _ _ _ _ _ _ _ Old Heap Keep Found)).
  - assert (Flat : ~ nested program).
    { intros (f & b & g & d & args & [E|[]] & B & _ & _ & [(n & I & _)|[(p & I)|(p & I)]]);
        injection E as <-; destruct B as [<-|[<-|[]]]; try contradiction; destruct I as [Bad|[Bad|[]]]; discriminate. }
    constructor; [|tauto|tauto|].
    + intros _. split; [vm_compute; easy|]. split; [reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; easy|].
      intros x _ i r Bad. discriminate.
    + intros _ v m t. apply local_history.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
  - intros rt listing a pc l name v mem H (out & Build & Eq & _) Outside Reach Here Actual _ _ _.
    assert (Compiled : force_pieces (module_code_allocated program) = Some output) by (vm_compute; reflexivity).
    rewrite Compiled in Build. injection Build as E. subst out listing.
    split; [|exact Above]. pose proof (bounded a pc v H Outside Reach) as Bound. unfold inside in Bound.
    assert (Sites : forallb (fun i => match nth_error code i with
      | Some line => match file_decode code line with Some (Extra (Indirect _)) => false | _ => true end &&
        match helper_form line with Ins "call" None [OPlt (LSym n)] => String.eqb n poll_helper || String.eqb n "filc_allocate" | _ => true end
      | None => false end) (seq 5 46) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in Sites; [|apply in_seq; lia].
    change (nth_error code pc = Some l) in Here. rewrite Here in Sites. apply andb_true_iff in Sites as [D F].
    destruct Actual as [[_ Form]|[arg [Decode _]]].
    + rewrite Form in F. apply orb_true_iff in F. rewrite !String.eqb_eq in F.
      change (arena_valid name v). unfold arena_valid. tauto.
    + fold code in Decode. rewrite Decode in D. discriminate.
Qed.

(** ## Linking and running the example

    The arena fixes the addresses of the two [[origin]] records. We
    place the first 23 lines below the usual code area so the remaining
    lines put those records at the addresses the caller supplied. *)
Definition addr pc := if Nat.ltb pc 23 then 256 + Z.of_nat pc else sample_address (pc-23).
Definition index_of x := if x <? 4096 then Z.to_nat (x-256) else (Z.to_nat ((x-4096)/256)+23)%nat.
Definition rt := arena_runtime (fun name => match label_pc code name with
  | Some pc => Some (addr pc) | None => sample_symbol arena_origins name end).
Definition link : addresses rt code.
Proof.
  refine (exact_addresses rt code addr (fun x =>
    if Nat.ltb (index_of x) (List.length code) && (addr (index_of x) =? x) then Some (index_of x) else None)
    _ _ (fun _ => None) _ _).
  - intros pc Bound. change (pc < 137)%nat in Bound. unfold addr,sample_address.
    destruct (Nat.ltb_spec pc 23); change (size_modulus S64) with 18446744073709551616; lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff, Nat.ltb_lt, Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. assert (Inverse : index_of (addr pc) = pc).
      { unfold index_of, addr. destruct (Nat.ltb_spec pc 23).
        - destruct (Z.ltb_spec (256 + Z.of_nat pc) 4096); lia.
        - destruct (Z.ltb_spec (sample_address (pc-23)) 4096); [unfold sample_address in *; lia|].
          rewrite sample_inverse. lia. }
      rewrite Inverse,Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
  - discriminate.
  - intros name pc At. cbn [rt arena_runtime symbol_address]. now rewrite At.
Defined.

Definition quiet (_ : nat) (_ : nat) : havoc := fun _ => false.
Fixpoint run (n pc : nat) (v : machine) : option (nat * machine) :=
  match n with
  | O => Some (pc,v)
  | S k => match nth_error code pc with
    | Some (Label (LSym _)) => run k (S pc) v
    | Some (Ins op suf args) => match file_step link (quiet O pc) pc (Ins op suf args) v with
      | Some (Go j,t) => run k j t | _ => None end
    | _ => None end
  end.

Lemma executed n pc u tick j v : arrives link quiet (call_label c) s tick pc u ->
  run n pc u = Some (j,v) -> exists k, arrives link quiet (call_label c) s k j v.
Proof.
  revert pc u tick. induction n as [|n IH]; intros pc u tick Reach; cbn [run].
  - intro E. injection E as E F. subst j v. now exists tick.
  - destruct (nth_error code pc) as [l|] eqn:Here; [|discriminate].
    destruct l as [label|fixed|op suf args|dir]; try discriminate.
    + destruct label; try discriminate. eapply IH. eapply at_label; eassumption.
    + destruct (file_step _ _ _ _ _) as [[ [dst|why] t]|] eqn:Go; try discriminate.
      eapply IH. eapply at_next; eassumption.
Qed.

Example heap_then_local : Validate.valid program = Some true /\ compiles_to_amd64 program code /\
  ready_all arena_world program c /\ honest arena_world rt /\ returns_outside link c /\
  exists v t, amd64_reaches link c 39 v /\ nth_error code 39 = Some (ins0 "call" [plt poll_helper]) /\
    cursor v = 96 /\ word_at v 131336 = 2 /\ amd64_stops link c (Procedure (Returned 0)) t /\ reg64_at t RDX = 2.
Proof.
  split; [exact validated|]. split; [exact compiled|]. split; [exact local_ready|]. split.
  { apply arena_honest_with; [|reflexivity|reflexivity]. intros n which o info [E|[E|[E|[E|[E|[]]]]]];
      [discriminate| | | |]; inversion E; subst; split; reflexivity. }
  split; [reflexivity|].
  assert (Trace : match run 34 5 s with
    | Some (pc,v) => pc = 39%nat /\ cursor v = 96 /\ word_at v 131336 = 2 /\
      match run 11 39 v with
      | Some (last,u) => last = 50%nat /\
        match file_step link (quiet O 50) 50 (ins0 "ret" []) u with
        | Some (Halt (Procedure (Returned 0)),t) => reg64_at t RDX = 2 | _ => False end
      | None => False end
    | None => False end) by (vm_compute; repeat split).
  destruct (run 34 5 s) as [[pc v]|] eqn:First; [|contradiction].
  destruct Trace as (-> & Cursor & Local & Trace). destruct (run 11 39 v) as [[last u]|] eqn:Rest; [|contradiction].
  destruct Trace as [-> Result].
  destruct (file_step link (quiet O 50) 50 (ins0 "ret" []) u) as [[[dst|why] t]|] eqn:Halted; try contradiction.
  destruct why as [why| | | | |]; try contradiction. destruct why as [[|p|p]| |]; try contradiction.
  assert (Start : arrives link quiet (call_label c) s O 5 s) by (apply at_entry; reflexivity).
  destruct (executed _ _ _ _ _ _ Start First) as [k At].
  destruct (executed _ _ _ _ _ _ At Rest) as [j Ret].
  exists v,t. split; [now exists quiet,k|]. split; [reflexivity|].
  split; [exact Cursor|]. split; [exact Local|]. split; [|exact Result].
  exists quiet,j,50%nat,u,"ret",None,[]. now repeat split.
Qed.

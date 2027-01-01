(** A loop reaches the slow [[poll]] when the thread requests a
    handshake. We set that bit before entry and follow the emitted
    instructions to the call. The same runtime that accepts the
    entry must then protect the caller's stack. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditTable Amd64File Amd64Poll Amd64Compiled Amd64AuditCompiler Amd64AuditInterface
  Amd64AuditWorld SelectTerms SelectRep Gimso SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Loop.
Import IRNotation.
Definition spin := ir_fn{ "export" "spin"() -> RVoid {
  @"entry": => goto "loop";
  @"loop": => goto poll "loop"
} }.
End Loop.
Import Loop.
Definition program := [IFunc spin].
Definition output := Eval vm_compute in
  match force_pieces (module_code_allocated program) with Some os => os | None => [] end.
Definition code := output_lines output.
Definition spec : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols program) spin) in
  lazymatch value with Some ?x => exact x end.
Defined.
(** The collector must also check the caller's stack while the caller
    waits. We put a null pointer in the one slot it needs to inspect.
    The caller's frame starts at 131456, above the return address at
    131400. *)
Definition s := set_bytes (fun x => if x =? 136 then 2 else if x =? 144 then 128 else
  if x =? 145 then 1 else if x =? 146 then 2 else if x =? 131465 then 6 else bytes ArenaEntry.s x) ArenaEntry.s.
Definition c := mkFunctionCall (symbol spec) spin [] ArenaEntry.m s.

Example validated : Validate.valid program = Some true.
Proof. vm_compute. reflexivity. Qed.

Lemma compiled : compiles_to_amd64 program code.
Proof. exists output. vm_compute. easy. Qed.

(** ## The loop cannot enter the generic adapter

    The adapter has an indirect call that the arena does not implement.
    We check every branch in the fast body, including both successors
    of the flag test, before accepting an arbitrary reachable call. *)

Definition inside pc := (5 <= pc <= 27)%nat.
Definition confined pc := match nth_error code pc with
  | Some (Label _) => Nat.leb (S pc) 27
  | Some l => match file_decode code l with
    | Some (Basic op) => negb (is_ret l) && match op with Invoke name => existsb (String.eqb name) site_helpers | _ => true end &&
      forallb (fun dst => match next_pc code pc dst with
      | Some j => Nat.leb 5 j && Nat.leb j 27 | None => true end) (successors op)
    | _ => false end
  | None => false end.

Lemma listed name : existsb (String.eqb name) site_helpers = true -> compiler_call name.
Proof. intro Found. apply existsb_exists in Found as (n & Hit & Eq). apply String.eqb_eq in Eq. subst n. right. now right. Qed.

Lemma loop_bounds {rt} (a : addresses rt code) pc v : honest arena_world rt -> amd64_reaches a c pc v -> inside pc.
Proof.
  intro Honest.
  assert (Check : forall i, inside i -> confined i = true).
  { assert (All : forallb confined (seq 5 23) = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in All. intros i Range. apply All. apply in_seq. unfold inside in Range. lia. }
  intros (hs & tick & Run). induction Run as [pc Start|n pc u name _ IH Here|n pc u op suf args t j _ IH Here Go|n pc u op suf args why t j _ IH Here Go Back].
  - change (Some 5%nat = Some pc) in Start. injection Start as E. subst pc. unfold inside. lia.
  - specialize (Check _ IH). unfold confined in Check. rewrite Here in Check. apply Nat.leb_le in Check.
    unfold inside in *. lia.
  - specialize (Check _ IH). unfold confined in Check. rewrite Here in Check.
    unfold file_decode in Check. unfold file_step in Go.
    destruct (local_call _ _) eqn:Local; [discriminate|]. destruct (extra_decode _) eqn:Extra; [discriminate|].
    destruct (audit_decode _) as [i|] eqn:Decode; [|discriminate].
    apply andb_true_iff in Check as [Check Edges]. apply andb_true_iff in Check as [Ret Internal]. apply negb_true_iff in Ret.
    rewrite Ret, (audit_decode_sound _ _ _ _ _ Decode) in Go.
    destruct (audit_step _ _ _ _) as [[ [dst|why] z]|] eqn:Step; [|discriminate|].
    + pose proof (continues_to _ _ _ _ _ _ Step) as Edge.
      apply forallb_forall with (x:=dst) in Edges; [|exact Edge]. cbn [advance_file] in Go.
      destruct (next_pc _ _ _) as [k|] eqn:Next; [|discriminate]. injection Go as E F. subst j.
      apply andb_true_iff in Edges. now rewrite !Nat.leb_le in Edges.
    + unfold procedure_failure in Go. rewrite Decode in Go. destruct i; try discriminate.
      * destruct (step _ _ _) as [z|[]]; discriminate.
      * unfold without_return,runtime_stop in Go. rewrite (helpers_stay _ _ Honest) in Go by exact (listed _ Internal).
        destruct (helper_stop _ _ _); discriminate.
  - destruct why; try discriminate. specialize (Check _ IH). unfold confined in Check. rewrite Here in Check.
    unfold file_decode in Check. unfold file_step in Go.
    destruct (local_call _ _) eqn:Local; [discriminate|]. destruct (extra_decode _) eqn:Extra; [discriminate|].
    destruct (audit_decode _) as [i|] eqn:Decode; [|discriminate].
    apply andb_true_iff in Check as [Check _]. apply andb_true_iff in Check as [Ret Internal]. apply negb_true_iff in Ret.
    rewrite Ret, (audit_decode_sound _ _ _ _ _ Decode) in Go.
    destruct (audit_step _ _ _ _) as [[ [dst|end_] z]|]; cbn [advance_file] in Go;
      [destruct (next_pc _ _ _); discriminate|discriminate|].
    unfold procedure_failure in Go. rewrite Decode in Go. destruct i; try discriminate.
    + destruct (step _ _ _) as [z|[]]; discriminate.
    + unfold without_return,runtime_stop in Go. rewrite (helpers_stay _ _ Honest) in Go by exact (listed _ Internal).
      destruct (helper_stop _ _ _); discriminate.
Qed.

Lemma outer_frame : caller_roots arena_world (SelectFootprint.plain (fun _ => False)) s ArenaEntry.m.
Proof.
  assert (Only : forall p o, linked_frame s (saved_origin s) p o -> p = 131456 /\ o = 1536).
  { intros p o Link. induction Link as [Top|p o Link [-> _] Nonzero]; [split; reflexivity|].
    exfalso. apply Nonzero. reflexivity. }
  split; [exists [131456]; vm_compute; easy|]. split.
  - intros p o Link. destruct (Only _ _ Link) as [-> ->].
    split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. split; [reflexivity|].
    split; [exists None; now left|]. split; [change (131400+8 <= 131456); lia|].
    split; [apply sample_frame; [reflexivity|lia]|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [change (0+0 <= 1); lia|reflexivity].
  - split; [split; [intros k i Bad; contradiction|split; intros; contradiction]|].
    split.
    { intros p o Link. destruct (Only _ _ Link) as [-> ->].
      split; [intros Bad; contradiction Bad; reflexivity|].
      intros i (_ & _ & Range). change (1-0-0 <= i < 1-0) in Range. lia. }
    intros b (p & o & Link & _ & _ & i & Range & _ & Word) Nonzero.
    destruct (Only _ _ Link) as [-> ->]. change (0 <= i < 1) in Range.
    assert (i = 0) by lia. subst i. exfalso. apply Nonzero. now rewrite <- Word.
Qed.

Lemma loop_ready : ready_all arena_world program c.
Proof.
  assert (Above : above_arena s) by (vm_compute; easy).
  assert (Hist : arena_history s ArenaEntry.m).
  { constructor; [|intros x _; split; [vm_compute; easy|split; [reflexivity|now left]]|discriminate|reflexivity|reflexivity].
    intros x Range. unfold s. cbn [set_bytes bytes mapped].
    repeat match goal with |- context [if x =? ?y then _ else _] => destruct (Z.eqb_spec x y); [lia|] end.
    exact (arena_storage _ _ (initial_history _ _ _ arena_ready) x Range). }
  split; [constructor; try solve [intro Bad; exfalso; now apply Bad]|].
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
      split; [intros; contradiction|]. split; [exact outer_frame|].
      split; [intros n; exact I|].
      split; [intros n g flag; discriminate|]. split; [|split; [|split; [intros x Meta b obj Bad; contradiction|apply empty_registration]]].
      2: { split; [intros lw b flag|split; [intros lw n|split; [intros lw n|split; [intros k i Bad; contradiction|intros x (k & i & Bad & _); contradiction]]]];
             intros (d & r & a & Bad & _); contradiction. }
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
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[<-|[]]]; contradiction.
  - intros n f sig (((g & b & d & [E|[]] & B & I) & _) & _). injection E as <-. destruct B as [<-|[<-|[]]]; contradiction.
  - intros n ((g & b & d & args & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[<-|[]]]; contradiction.
  - intros n ((g & b & d & [E|[]] & B & I) & _). injection E as <-. destruct B as [<-|[<-|[]]]; contradiction.
  - intros v t mem Old Change. split; [|reflexivity]. eapply arena_private; [exact Above|exact Old|exact Change].
  - intros v t mem K ro arrays b obj a z value Old Heap Keep Found _ Lo Hi Map Write.
    pose proof (arena_retained _ _ _ _ _ Old Heap _ _ Keep Found) as [Slot _].
    split; [exact (arena_store _ _ _ _ _ _ _ _ Old Slot Found Lo Hi Map Write)|reflexivity].
  - intros v t mem K ro arrays b obj a p lw Old Heap Auth Keep Found _ _ NZ.
    contradiction (NZ (arena_no_array _ _ _ _ _ _ _ Old Heap Keep Found)).
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
  - intros rt listing a pc l name v mem Honest (out & Build & Eq & _) _ Reach Here Actual _ _ _.
    assert (Compiled : force_pieces (module_code_allocated program) = Some output) by (vm_compute; reflexivity).
    rewrite Compiled in Build. injection Build as E. subst out listing.
    split; [|exact Above]. pose proof (loop_bounds a pc v Honest Reach) as Bound. unfold inside in Bound.
    assert (Sites : forallb (fun i => match nth_error code i with
      | Some line => match file_decode code line with Some (Extra (Indirect _)) => false | _ => true end &&
        match helper_form line with Ins "call" None [OPlt (LSym n)] => String.eqb n poll_helper | _ => true end
      | None => false end) (seq 5 23) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=pc) in Sites; [|apply in_seq; lia].
    change (nth_error code pc = Some l) in Here. rewrite Here in Sites. apply andb_true_iff in Sites as [D F].
    destruct Actual as [[_ Form]|[arg [Decode _]]].
    + rewrite Form in F. left. now apply String.eqb_eq.
    + fold code in Decode. rewrite Decode in D. discriminate.
Qed.

(** ## The first slow call

    We place the code between the arena and the stack. We fix the
    values of undefined flags and run the instructions up to the call
    so we can check the arguments the helper receives. *)

Definition index_of x := Z.to_nat ((x-4096)/256).
Definition rt := arena_runtime (fun name => match label_pc code name with
  | Some pc => Some (sample_address pc) | None => sample_symbol arena_origins name end).
Definition link : addresses rt code.
Proof.
  refine (exact_addresses rt code sample_address (fun x =>
    if Nat.ltb (index_of x) (List.length code) && (sample_address (index_of x) =? x) then Some (index_of x) else None)
    _ _ (fun _ => None) _ _).
  - intros pc Bound. vm_compute in Bound. change (0 <= 4096 + 256 * Z.of_nat pc < 18446744073709551616). lia.
  - intros x pc. split.
    + destruct (_ && _) eqn:Test; [|discriminate]. rewrite andb_true_iff, Nat.ltb_lt, Z.eqb_eq in Test.
      intro Eq. injection Eq as E. now subst pc.
    + intros [Bound <-]. unfold index_of. rewrite sample_inverse, Z.eqb_refl. apply Nat.ltb_lt in Bound. now rewrite Bound.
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

Lemma run_reaches n pc u tick j v : arrives link quiet (call_label c) s tick pc u ->
  run n pc u = Some (j,v) -> amd64_reaches link c j v.
Proof.
  revert pc u tick. induction n as [|n IH]; intros pc u tick Reach; cbn [run].
  - intro E. injection E as E F. subst j v. now exists quiet, tick.
  - destruct (nth_error code pc) as [l|] eqn:Here; [|discriminate].
    destruct l as [label|fixed|op suf args|dir]; try discriminate.
    + destruct label; try discriminate. eapply IH. eapply at_label; eassumption.
    + destruct (file_step _ _ _ _ _) as [[ [dst|why] t]|] eqn:Go; try discriminate.
      eapply IH. eapply at_next; eassumption.
Qed.

(** The frame starts at 131360, above the thread at 128. We inspect the
    whole arena after the prologue rather than assuming that the
    prologue's stores missed it. *)
Theorem reached_loan : ready_all arena_world program c /\ honest arena_world rt /\
  exists v, amd64_reaches link c 23 v /\ nth_error code 23 = Some (ins0 "call" [plt poll_helper]) /\
    top v = 131360 /\ valid_call arena_world poll_helper v /\ borrows arena_world c poll_helper v /\
    call_helper rt poll_helper v = Some v /\ borrowed_storage arena_world c poll_helper v v /\
    linked_frame v (reg64_at v RSI) 131456 1536 /\
    forall t, borrowed_storage arena_world c poll_helper v t ->
      same_word v t 131456 /\ same_word v t 131464 /\ same_word v t 131472.
Proof.
  assert (H : honest arena_world rt).
  { apply arena_honest_with; [|reflexivity|reflexivity]. intros n which o info [E|[E|[E|[E|[E|[]]]]]];
      [discriminate| | | |]; inversion E; subst; split; reflexivity. }
  split; [exact loop_ready|]. split; [exact H|].
  assert (Trace : match run 18 5 s with
    | Some (pc,v) => pc = 23%nat /\ stack v = 131360 /\ tls v = 128 /\ top v = 131360 /\
        word_at v 131360 = 131456 /\ word_at v 131464 = 1536 /\ word_at v 1536 = 1792 /\ ordinary v 1792 0 /\
        mapped v = (fun _ => true) /\ word_at v 0 = 0 /\
        forallb (fun i => bytes v (Z.of_nat i) =? arena_byte (Z.of_nat i)) (seq 32 80) = true
    | None => False end) by (vm_compute; easy).
  destruct (run 18 5 s) as [[pc v]|] eqn:Run; [|contradiction].
  destruct Trace as (E & Stack & Thread & Top & Parent & Saved & Info & Slot & Map & Zero & Bytes). subst pc.
  assert (Reach : amd64_reaches link c 23 v).
  { eapply run_reaches with (tick:=O); [apply at_entry; reflexivity|exact Run]. }
  assert (Hist : arena_history v ArenaEntry.m).
  { constructor; [|intros x _; split; [exact (initial_bytes _ _ _ arena_ready x)|split; [reflexivity|left; reflexivity]]|discriminate|exact Zero|reflexivity].
    intros x Range. split; [|now rewrite Map]. change (bytes v x = arena_byte x + 0). rewrite Z.add_0_r.
    apply forallb_forall with (x:=Z.to_nat x) in Bytes;
      [|apply in_seq; lia]. rewrite Z2Nat.id in Bytes by lia. now apply Z.eqb_eq. }
  assert (Site : site s poll_helper v).
  { unfold site. rewrite Stack. split; [change (131072 <= 131360 <= 131400); lia|]. split; [reflexivity|].
    split; [left; exact Thread|]. right. right. right. right. left. reflexivity. }
  assert (Lock : coherent v released).
  { split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor]. }
  destruct (proj2 loop_ready rt code link 23%nat (ins0 "call" [plt poll_helper]) poll_helper v
    ArenaEntry.m H compiled eq_refl Reach eq_refl (or_introl (conj eq_refl eq_refl)) Hist (or_introl Site) Lock
    ltac:(intros Bad; discriminate)) as [Valid Loan].
  exists v. split; [exact Reach|]. split; [reflexivity|]. split; [exact Top|].
  split; [exact Valid|]. split; [exact Loan|]. split; [reflexivity|].
  split; [exact (borrowed_ok _ _ H _ poll_helper _ _ Valid Loan eq_refl)|].
  assert (Link : linked_frame v (reg64_at v RSI) 131456 1536).
  { assert (Head : linked_frame v (reg64_at v RSI) (top v) (reg64_at v RSI)) by (apply current; lia).
    assert (Next : word_at v (top v) <> 0) by (rewrite Top,Parent; discriminate).
    pose proof (parent _ _ _ _ _ Head Next) as Link. unfold linked_frame. rewrite Top,Parent in Link.
    change (frame_chain v 131360 (reg64_at v RSI) 131456 (word_at v 131464)) in Link.
    rewrite Saved in Link. now rewrite Top. }
  split; [exact Link|]. intros t (_ & _ & _ & _ & _ & Frames & _).
  unfold frame_storage in Frames. change (tls (call_machine c)) with 128 in Frames.
  rewrite <- Thread in Frames. destruct (proj1 Frames _ _ _ Link ltac:(lia)) as (Next & Origin & Lower).
  split; [exact Next|]. split; [apply Origin; left; change (131456 <> top v); lia|].
  rewrite Info in Lower. apply (Lower ltac:(exists None; now left) 0 Slot).
Qed.

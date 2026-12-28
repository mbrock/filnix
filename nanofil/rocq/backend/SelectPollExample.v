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
Definition s := set_bytes (fun x => if x =? 136 then 2 else bytes ArenaEntry.s x) ArenaEntry.s.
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
    | Some (Basic op) => negb (is_ret l) && forallb (fun dst => match next_pc code pc dst with
      | Some j => Nat.leb 5 j && Nat.leb j 27 | None => true end) (successors op)
    | _ => false end
  | None => false end.

Lemma loop_bounds {rt} (a : addresses rt code) pc v : amd64_reaches a c pc v -> inside pc.
Proof.
  assert (Check : forall i, inside i -> confined i = true).
  { assert (All : forallb confined (seq 5 23) = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in All. intros i Range. apply All. apply in_seq. unfold inside in Range. lia. }
  intros (hs & tick & Run). induction Run as [pc Start|n pc u name _ IH Here|n pc u op suf args t j _ IH Here Go].
  - change (Some 5%nat = Some pc) in Start. injection Start as E. subst pc. unfold inside. lia.
  - specialize (Check _ IH). unfold confined in Check. rewrite Here in Check. apply Nat.leb_le in Check.
    unfold inside in *. lia.
  - specialize (Check _ IH). unfold confined in Check. rewrite Here in Check.
    unfold file_decode in Check. unfold file_step in Go.
    destruct (local_call _ _) eqn:Local; [discriminate|]. destruct (extra_decode _) eqn:Extra; [discriminate|].
    destruct (audit_decode _) as [i|] eqn:Decode; [|discriminate].
    apply andb_true_iff in Check as [Ret Edges]. apply negb_true_iff in Ret.
    rewrite Ret, (audit_decode_sound _ _ _ _ _ Decode) in Go.
    destruct (audit_step _ _ _ _) as [[ [dst|why] z]|] eqn:Step; [|discriminate|].
    + pose proof (continues_to _ _ _ _ _ _ Step) as Edge.
      apply forallb_forall with (x:=dst) in Edges; [|exact Edge]. cbn [advance_file] in Go.
      destruct (next_pc _ _ _) as [k|] eqn:Next; [|discriminate]. injection Go as E F. subst j.
      apply andb_true_iff in Edges. now rewrite !Nat.leb_le in Edges.
    + unfold procedure_failure in Go. rewrite Decode in Go. destruct i; try discriminate.
      * destruct (step _ _ _) as [z|[]]; discriminate.
      * unfold runtime_stop in Go. destruct (helper_stop _ _ _); discriminate.
Qed.

Lemma loop_ready : ready arena_world program c.
Proof.
  assert (Above : above_arena s) by (vm_compute; easy).
  assert (Hist : arena_history s ArenaEntry.m).
  { constructor; [|intros; split; reflexivity|discriminate].
    intros x Range. unfold s. cbn [set_bytes bytes mapped].
    destruct (Z.eqb_spec x 136); [lia|].
    exact (arena_storage _ _ (initial_history _ _ _ arena_ready) x Range). }
  constructor.
  - split; [|constructor]. split; [now left|].
    exists spec, (Amd64AuditWorld.World s ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i Member; contradiction|exact I]]].
    split.
    + constructor.
      * vm_compute. easy.
      * vm_compute. easy.
      * vm_compute. easy.
      * left. vm_compute. easy.
      * intros b obj. discriminate.
      * intros b obj. discriminate.
      * intros b obj d other. discriminate.
      * intros b obj. discriminate.
      * intros b obj. discriminate.
      * intros r Bad. contradiction.
    + split; [constructor; intros; discriminate|]. split; [vm_compute; easy|].
      split; [intros x R b obj; discriminate|]. split; [left; vm_compute; easy|reflexivity].
  - exact Hist.
  - exact (initial_bytes _ _ _ arena_ready).
  - split; [exists []; reflexivity|].
    assert (Empty : forall p o, linked_frame s (saved_origin s) p o -> False).
    { intros p o Link. induction Link; [apply H; reflexivity|assumption]. }
    split; [intros p o Link; contradiction (Empty p o Link)|].
    exists (fun _ => False), (fun _ => false). split; [intros b obj Bad; contradiction|].
    split; [constructor; intros; contradiction|]. split; [intros p Bad; contradiction|].
    intros b (p & o & Link & _). contradiction (Empty p o Link).
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros cache Bad. contradiction.
  - split; [split; [intros n lk a items link flags [Bad|[]]; discriminate|intros; discriminate]|intros; discriminate].
  - intros v t mem Old Change. split; [|reflexivity]. eapply arena_private; [exact Above|exact Old|exact Change].
  - intros rt listing a pc l name v mem _ (out & Build & Eq & _) _ Reach Here Actual _ _ _.
    assert (Compiled : force_pieces (module_code_allocated program) = Some output) by (vm_compute; reflexivity).
    rewrite Compiled in Build. injection Build as E. subst out listing.
    split; [|exact Above]. pose proof (loop_bounds a pc v Reach) as Bound. unfold inside in Bound.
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

    The linker assigns distinct addresses above the arena and the
    stack. The runner takes one fixed choice for undefined flags and
    stops before the helper, so the proof can inspect its arguments. *)

Definition addr pc := 4096 + Z.of_nat pc.
Definition rt := arena_runtime (fun name => option_map addr (label_pc code name)).
Definition link : addresses rt code.
Proof.
  refine (Build_addresses rt code addr (fun x =>
    if (4096 <=? x) && (x <? 4096 + Z.of_nat (List.length code)) then Some (Z.to_nat (x-4096)) else None)
    _ _ (fun _ => None) _ _).
  - intros pc Bound. unfold addr. vm_compute in Bound. change (0 <= 4096 + Z.of_nat pc < 18446744073709551616). lia.
  - intros x pc. unfold addr. destruct (_ && _) eqn:Test.
    + rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Test. split; [intro E; injection E as E; lia|].
      intros Range. f_equal. lia.
    + rewrite andb_false_iff, Z.leb_gt, Z.ltb_ge in Test. split; [discriminate|lia].
  - discriminate.
  - intros name pc At. change (option_map addr (label_pc code name) = Some (addr pc)). now rewrite At.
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

(** The frame starts at 288, above the thread at 128. We inspect the
    whole arena after the prologue rather than assuming that the
    prologue's stores missed it. *)
Theorem reached_loan : ready arena_world program c /\ honest arena_world rt /\
  exists v, amd64_reaches link c 23 v /\ nth_error code 23 = Some (ins0 "call" [plt poll_helper]) /\
    top v = 288 /\ valid_call arena_world poll_helper v /\ borrows arena_world c poll_helper v /\
    call_helper rt poll_helper v = Some v /\ borrowed_storage arena_world c poll_helper v v.
Proof.
  assert (H : honest arena_world rt) by apply arena_honest_with.
  split; [exact loop_ready|]. split; [exact H|].
  assert (Trace : match run 18 5 s with
    | Some (pc,v) => pc = 23%nat /\ stack v = 288 /\ tls v = 128 /\ top v = 288 /\
        mapped v = (fun _ => true) /\
        forallb (fun i => bytes v (Z.of_nat i) =? arena_byte (Z.of_nat i)) (seq 48 64) = true
    | None => False end) by (vm_compute; easy).
  destruct (run 18 5 s) as [[pc v]|] eqn:Run; [|contradiction].
  destruct Trace as (E & Stack & Thread & Top & Map & Bytes). subst pc.
  assert (Reach : amd64_reaches link c 23 v).
  { eapply run_reaches with (tick:=O); [apply at_entry; reflexivity|exact Run]. }
  assert (Hist : arena_history v ArenaEntry.m).
  { constructor; [|intros; split; reflexivity|discriminate].
    intros x Range. split; [|now rewrite Map]. apply forallb_forall with (x:=Z.to_nat x) in Bytes;
      [|apply in_seq; lia]. rewrite Z2Nat.id in Bytes by lia. now apply Z.eqb_eq. }
  assert (Site : site s poll_helper v).
  { unfold site. rewrite Stack. split; [change (176 <= 288 <= 328); lia|]. split; [reflexivity|].
    split; [left; exact Thread|]. right. right. right. right. left. reflexivity. }
  assert (Lock : coherent v released).
  { split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor]. }
  destruct (accepts_site _ _ _ loop_ready rt code link 23 (ins0 "call" [plt poll_helper]) poll_helper v
    ArenaEntry.m H compiled eq_refl Reach eq_refl (or_introl (conj eq_refl eq_refl)) Hist Site Lock) as [Valid Loan].
  exists v. split; [exact Reach|]. split; [reflexivity|]. split; [exact Top|].
  split; [exact Valid|]. split; [exact Loan|]. split; [reflexivity|].
  exact (borrowed_ok _ _ H _ _ _ _ Valid Loan eq_refl).
Qed.

(** A function pointer survives a store, a [[poll]] and a load. We
    follow the emitted instructions for one input, including both slow
    calls. We also check that the selection proof covers a caller
    that compares the addresses and one that reads through a data pointer. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditTable Amd64File Amd64Poll Amd64Compiled Amd64AuditCompiler Amd64AuditInterface
  Amd64AuditWorld Amd64Checks Amd64Published Amd64Aux SelectHeap SelectFootprint SelectRep Gimso
  SelectRuntime SelectFunctionArgument SelectDriver SelectFamilies SelectClearForm.
Import ListNotations Argument.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Source.
Import IRNotation.
Definition pass := ir_fn{ "export" "pass"(P %"p", P %"v") -> (RClass P) {
  @"entry": %"w" : A = (Check 0 8 Write 8) %"p";
    store.ptr [%"w" + 0] <- %"v" => goto poll "read";
  @"read": %"r" : A = (Check 0 8 Read 8) %"p";
    %"x" : P = (RawLoadPointer 0 [AuxRead;LowerResolve;AddressRead]) %"r" => ret %"x"
} }.
End Source.
Import Source.
Definition program := [IFunc pass].
Definition output := Eval vm_compute in
  match force_pieces (module_code_allocated program) with Some os => os | None => [] end.
Definition code := output_lines output.
Definition index_of x := Z.to_nat ((x-4096)/256).
Definition rt := mkLinkage (fun name => match label_pc code name with
  | Some pc => Some (sample_address pc) | None => symbol_address runtime name end)
  (call_helper runtime) (helper_stop runtime).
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
  - intros name pc At. cbn [rt symbol_address]. now rewrite At.
Defined.

Definition start := mkMachine (fun r => match r with RDX | RCX => 64 | R8 => 123 | R9 => 4096 | _ => regs s r end)
  (fun _ => false) image (fun _ => true).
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

Definition before := mkMem (fun _ => 0) [obj] (fun _ => CNone) (fun _ => None).
Definition after := store_aux (store_bytes before 64 8 123) 64 (Fn target).
Definition request := mkFunctionCall "pizlonatedFIP12777_pass" pass
  [WPtr (mkPtr 64 (Obj (Oid 64 O))); WPtr (mkPtr 123 (Fn target))] before start.
Definition snapshot n := match run n 5 start with Some (_,v) => v | None => start end.
Definition finish := match file_step link (quiet O O) 117 (ins0 "ret" []) (snapshot 101) with
  | Some (_,v) => v | None => start end.

Lemma linked_store : honest model rt.
Proof.
  destruct linked_argument. constructor; try assumption; try (intros; discriminate).
  - intros n which o info [E|[E|[]]]; inversion E; subst; split; reflexivity.
  - intros n b Found. destruct (pin _ _ Found) as [-> ->]. split; [reflexivity|exact fixed_header].
Qed.

Lemma run_reaches n pc u tick j v : arrives link quiet (call_label request) start tick pc u ->
  run n pc u = Some (j,v) -> exists k, arrives link quiet (call_label request) start k j v.
Proof.
  revert pc u tick. induction n as [|n IH]; intros pc u tick Reach; cbn [run].
  - intro E. injection E as E F. subst j v. now exists tick.
  - destruct (nth_error code pc) as [l|] eqn:Here; [|discriminate].
    destruct l as [label|fixed|op suf args|dir]; try discriminate.
    + destruct label; try discriminate. eapply IH. eapply at_label; eassumption.
    + destruct (file_step _ _ _ _ _) as [[ [dst|why] t]|] eqn:Go; try discriminate.
      eapply IH. eapply at_next; eassumption.
Qed.

(** The machine writes different words to the field and the shadow.
    Reading the field as the lower would return 123 instead of 4096. *)
Definition retained := plain (fun b => b = Oid 64 O).
Definition arrays (_ : oid) := 96.
Definition writable (_ : oid) := false.
Lemma stored_heap v : mapped v = (fun _ => true) ->
  (forall x, 48 <= x < 72 \/ 96 <= x < 104 -> bytes v x = write_at S64 (write_at S64 image 96 4096) 64 123 x) ->
  function_header v 4096 -> heap_on retained after writable arrays v.
Proof.
  intros Map Bytes Header.
  assert (Tag : read_at S64 (bytes v) 96 = 4096).
  { rewrite (read_at_agree S64 _ (write_at S64 (write_at S64 image 96 4096) 64 123) 96); [reflexivity|].
    intros i I. apply Bytes. change (0 <= i < 8) in I. lia. }
  constructor.
  10: { intros k i Bad. contradiction. }
  10: { intros k i h j Bad. contradiction. }
  10: { intros x (k & i & Bad & _). contradiction. }
  2: { intros b r d other -> -> _ _ Ne. contradiction. }
  8: { intros b a q -> (r & Found & [Lo [Hi _]] & _ & Align & Word).
       change (Some obj = Some r) in Found. injection Found as <-.
       change (a+8 <= 72) in Hi. change (64 <= a) in Lo. assert (a = 64) by lia. subst a.
       change (read_at S64 (bytes v) 96 = q+1) in Word. rewrite Tag in Word.
       assert (q = 4095) by lia. subst q. discriminate. }
  all: intros b r Hb Found; change (b = Oid 64 O) in Hb; subst b; change (Some obj = Some r) in Found; injection Found as <-.
  - assert (Read : forall z a, 48 <= a -> a + Z.of_nat (size_bytes z) <= 72 ->
        read_at z (bytes v) a = read_at z (write_at S64 (write_at S64 image 96 4096) 64 123) a).
    { intros z a Lo Hi. apply read_at_agree. intros i I. apply Bytes. lia. }
    constructor; try reflexivity; try (unfold accessible; rewrite mapped_set_reg, Map; reflexivity);
      try (rewrite bytes_set_reg, Read by (vm_compute; easy)); vm_compute; easy.
  - intros x Range. change (64 <= x < 72) in Range. rewrite Bytes by lia.
    assert (Cases : x = 64 \/ x = 65 \/ x = 66 \/ x = 67 \/ x = 68 \/ x = 69 \/ x = 70 \/ x = 71) by lia.
    destruct Cases as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; easy.
  - intros x _. now rewrite Map.
  - split; [unfold accessible; rewrite Map; reflexivity|]. unfold aux_address. cbv [Values.addr].
    rewrite (read_at_agree S64 _ (write_at S64 (write_at S64 image 96 4096) 64 123) (64-8)); [reflexivity|].
    intros i I. apply Bytes. change (0 <= i < 8) in I. lia.
  - intros x [_ Range] d other -> Eq. change (Some obj = Some other) in Eq. injection Eq as <-.
    change (96 <= x < 96+(72-64)) in Range. split; [right; change (Z.max 64 72 <= x); lia|congruence].
  - intros a [Lo [Hi _]]. change (a+8 <= 72) in Hi. change (64 <= a) in Lo. assert (a = 64) by lia. subst a.
    unfold shadow_on. change (arrays (Oid 64 O)) with 96. change (96 =? 0) with false. cbv [Values.addr]. cbn beta iota zeta.
    split; [lia|]. split; [vm_compute; easy|]. split; [unfold accessible; rewrite Map; reflexivity|].
    change (96+(64-64)) with 96. rewrite Tag. split; [reflexivity|].
    split; [reflexivity|]. right. left. exists target. now split.
  - reflexivity.
Qed.

Lemma reached n pc : option_map fst (run n 5 start) = Some pc ->
  exists k, arrives link quiet (call_label request) start k pc (snapshot n).
Proof.
  unfold snapshot. destruct (run n 5 start) as [[j v]|] eqn:E; [|discriminate].
  intro Eq. injection Eq as <-. eapply run_reaches; [apply at_entry; reflexivity|exact E].
Qed.

Definition saved v := forallb (fun i => let x := Z.of_nat i in
  bytes v x =? write_at S64 (write_at S64 image 96 4096) 64 123 x) (seq 48 24 ++ seq 96 8).

Lemma stored v : mapped v = (fun _ => true) -> saved v = true -> function_header v 4096 ->
  heap_on retained after writable arrays v.
Proof.
  intros Map Check. apply stored_heap; [exact Map|]. intros x Range.
  unfold saved in Check. apply forallb_forall with (x:=Z.to_nat x) in Check.
  - rewrite Z2Nat.id in Check by lia. now apply Z.eqb_eq.
  - rewrite in_app_iff, !in_seq. lia.
Qed.

(** The same run reaches the barrier before the two writes and the
    poll after them. The final return restores the caller's stack and
    carries the function's identity in RCX. *)
Theorem function_roundtrip : validated program /\ compiles_to_amd64 program code /\ honest model rt /\
  amd64_reaches link request 56 (snapshot 46) /\
  nth_error code 56 = Some (ins0 "call" [plt barrier]) /\
  function_lower model target = Some (get_reg S64 RSI (snapshot 46)) /\
  valid_call model barrier (snapshot 46) /\ call_helper rt barrier (snapshot 46) = Some (snapshot 46) /\
  function_header (snapshot 46) 4096 /\
  amd64_reaches link request 71 (snapshot 61) /\ nth_error code 71 = Some (ins0 "call" [plt poll_helper]) /\
  valid_call model poll_helper (snapshot 61) /\ call_helper rt poll_helper (snapshot 61) = Some (snapshot 61) /\
  function_header (snapshot 61) 4096 /\ heap_on retained after writable arrays (snapshot 61) /\
  shadow_ref retained after arrays (snapshot 61) 4096 (Fn target) /\
  amd64_stops link request (Procedure (Returned 0)) finish /\ function_header finish 4096 /\
  heap_on retained after writable arrays finish /\
  FileCall.result table request (Returned 0) finish (Ret (WPtr (mkPtr 123 (Fn target)))) after.
Proof.
  split; [vm_compute; easy|]. split; [exists output; vm_compute; easy|]. split; [exact linked_store|].
  split; [exists quiet; apply reached; vm_compute; reflexivity|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|]. split; [now right|]. split; [reflexivity|].
  split; [vm_compute; repeat split; easy|].
  split; [exists quiet; apply reached; vm_compute; reflexivity|]. split; [reflexivity|].
  split; [now left|]. split; [reflexivity|].
  assert (Poll : function_header (snapshot 61) 4096) by (vm_compute; repeat split; easy).
  split; [exact Poll|]. split; [apply stored; [vm_compute; reflexivity|vm_compute; reflexivity|exact Poll]|].
  split; [exists (Oid 64 O),obj,64; vm_compute; repeat split; easy|].
  split.
  - destruct (reached 101 117 ltac:(vm_compute; reflexivity)) as [k Path].
    exists quiet,k,117%nat,(snapshot 101),"ret",None,[]. split; [exact Path|]. split; [reflexivity|].
    assert (Stop : option_map fst (file_step link (quiet O O) 117 (ins0 "ret" []) (snapshot 101)) =
        Some (Halt (Procedure (Returned 0)))) by (vm_compute; reflexivity).
    change (file_step link (quiet O O) 117 (ins0 "ret" []) (snapshot 101) = Some (Halt (Procedure (Returned 0)),finish)).
    unfold finish. destruct (file_step _ _ _ _ _) as [[why v]|]; [|discriminate]. now injection Stop as ->.
  - assert (Header : function_header finish 4096) by (vm_compute; repeat split; easy).
    assert (Heap : heap_on retained after writable arrays finish) by (apply stored; [vm_compute; reflexivity|vm_compute; reflexivity|exact Header]).
    split; [exact Header|]. split; [exact Heap|]. split.
    + exists retained,writable,arrays. split; [exact Heap|]. split; [vm_compute; reflexivity|].
      split; [vm_compute; reflexivity|]. right. left. exists target. split; [reflexivity|].
      assert (Lower : get_reg S64 RCX finish = 4096) by (vm_compute; reflexivity). now rewrite Lower.
    + split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
      split; [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.

(** ## Using the pointer after collection *)

(** A data pointer must still authorize a read after the program
    loads it from a field. A function pointer needs no such permission:
    the program can compare its address with the one it stored. *)
Module RoundTrip.
Import IRNotation.
Definition through := ir_fn{ "export" "through"(P %"box", P %"v") -> (RClass L) {
  @"entry": %"w" : A = (Check 0 8 Write 8) %"box";
    store.ptr [%"w" + 0] <- %"v" => goto poll "read";
  @"read": %"r" : A = (Check 0 8 Read 8) %"box";
    %"p" : P = (RawLoadPointer 0 [AuxRead;LowerResolve;AddressRead]) %"r";
    %"q" : A = (Check 0 8 Read 8) %"p";
    %"x" : L = (RawLoad LdL 0) %"q" => ret %"x"
} }.
Definition same := ir_fn{ "export" "same"(P %"box", P %"v") -> (RClass W) {
  @"entry": %"w" : A = (Check 0 8 Write 8) %"box";
    store.ptr [%"w" + 0] <- %"v" => goto poll "read";
  @"read": %"r" : A = (Check 0 8 Read 8) %"box";
    %"p" : P = (RawLoadPointer 0 [AuxRead;LowerResolve;AddressRead]) %"r";
    %"a" : L = Ptoi %"p"; %"b" : L = Ptoi %"v";
    %"x" : W = (Cmp Eq L) %"a", %"b" => ret %"x"
} }.
End RoundTrip.
Import RoundTrip.

Definition run_ir f v m :=
  let ge := mkGenv [IFunc f] [] (fun _ _ => None) in
  match call_frame f [WPtr (mkPtr 64 (Obj (Oid 64 O))); WPtr v] with
  | Some fr => Nat.iter 12 (fun r => match r with Semantics.Next c => Semantics.step ge c | _ => r end)
      (Semantics.Next (mkConfig fr [] m 2))
  | None => Stuck "entry" end.

Example use_stored_pointer :
  run_ir through (mkPtr 128 (Obj (Oid 128 O)))
    (store_bytes (mkMem (fun _ => 0) [obj;mkRegion (Oid 128 O) 136 Heap Live] (fun _ => CNone) (fun _ => None)) 128 8 37) = Done (Ret (WInt 37)) /\
  run_ir same (mkPtr 123 (Fn target)) before = Done (Ret (WInt 1)).
Proof. vm_compute; easy. Qed.

Example stores_covered f : In f [pass;through;same] ->
  let md := [IFunc f] in validated md /\ existsb fam_variable (items md) = true /\ covered family md.
Proof.
  intros [<-|[<-|[<-|[]]]] md.
  all: split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split;
    [intros g [E|[]]; injection E as <-; reflexivity|]; split; [|vm_compute; reflexivity];
    intros g p r bs b i [E|[]]; injection E as <-;
    intros _ _ _ [<-|[<-|[]]] H; repeat (destruct H as [<-|H]; [exact I|]); contradiction.
Qed.

Example stores_correct w f : In f [pass;through;same] ->
  let md := [IFunc f] in exists asm, compiles_to_amd64 md asm /\
    SelectFamilies.closed_safe w md asm /\ SelectFamilies.closed_outcomes w md asm.
Proof.
  intros Cases md. destruct (stores_covered f Cases) as (Valid & _ & Covered).
  set (os := match force_pieces (module_code_allocated md) with Some pieces => pieces | None => [] end).
  assert (Built : compiles_to_amd64 md (output_lines os)).
  { exists os. destruct Cases as [<-|[<-|[<-|[]]]]; vm_compute; now repeat split. }
  exists (output_lines os). split; [exact Built|].
  split; [apply SelectFamilies.safe_all|apply SelectFamilies.outcomes_all]; try assumption;
    destruct Cases as [<-|[<-|[<-|[]]]]; SelectFamilies.closed_calls.
Qed.

(** A call into another file changes the names available to the
    collector. We transfer the saved [[root]]s to the callee and back
    without changing the arguments, the result or the memory. *)
From Stdlib Require Import List Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep
  SelectRuntime SelectContext SelectFramedSafety SelectImport SelectIndirectLink SelectCrossEdge
  SelectCrossProtect Amd64ProcedureLoop FunctionImage FileCuts ImageViews Receipt BufferReturn.
From Backend Require BufferEntry BufferBody BufferCells ViewTransport LinkedIR LinkedRows ExitHistory Ledger.
Local Open Scope Z_scope.

Section Cross.
Context {count : nat} (V : @views count) (old : footprint).
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> String.string -> option Z.
Variable L : LinkedIR.links.
Variable i j : id.
Let A := files i.
Let B := files j.
Let src := active_world V i old.
Let dst := active_world V j old.
Let E := LinkedIR.E_link L.
Variable origin : function_call.
Variable p : nat.
Variable u : machine.
Variable site : call_site.
Variable b : binding.
Variable xs : list Values.word.
Variable m : mem.
Let k := address_of (addr A) (S p).
Let c := invoke b xs m u k.

(** A short packet still reaches the adapter. Only a packet with
    enough cells gives the body values for all its fixed parameters. *)
Theorem enter F thread D q :
  request files locate relocate L i j src origin p u site b xs m F thread D q ->
  honest src (rt A) -> static_link dst (program B) (call_machine origin) (limit (call_machine origin)) ->
  (forall n lk a items, In (IData n lk a items) (program B) -> existsb (name_eqb n) (imported_data_names dst) = false) ->
  local_requirements dst (program B) c ->
  BufferBody.body (rebind dst D) (program B) c /\
  get_reg S64 RDX (call_machine c) = 8 * Z.of_nat (length (site_args site)) /\
  (indirect_call_conv (callee b) (site_result site) (site_args site) xs = Some (ConvTrap ArgumentSize) \/
   exists ys words, BufferEntry.cells (rebind dst D) c (kept F) (readonly F) site ys words).
Proof.
  intros ((_ & _ & _ & _ & _ & Check & Label & _) & _ & _ & _ & _ & _ &
    (_ & Ready & Base & Loan & _) & Entry & Reg & _) Honest Static Local Locals.
  split; [exact (BufferBody.crossing V old i j (program A) (program B) origin F c thread D (rt A) _
    Ready Honest Static Local Locals Base Loan Entry Reg Label)|].
  split.
  - destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Size & _).
    unfold buffer_args in Size. now rewrite length_map in Size.
  - destruct (Nat.lt_ge_cases (length (site_args site)) (length (fn_params (callee b)))) as [Short|Enough].
    + left. unfold indirect_call_conv. cbv zeta. now rewrite length_map,(proj2 (Nat.ltb_lt _ _) Short).
    + right. exact (BufferCells.bind F src c site Check Enough Entry).
Qed.

(** The callee reports its return in its own view of the image.
    We recover the caller's names for the same objects before we
    restore its saved pointers. *)
Theorem leave F thread D q v o t first :
  request files locate relocate L i j src origin p u site b xs m F thread D q ->
  LinkedRows.environments L -> stack_space src origin -> slots_at origin v ->
  ExitHistory.trace src E first m -> Ledger.account src m t ->
  report E (rebind dst D) (env B) c k v site o t ->
  receipt E src (env A) (env B) F D c k v site o t /\ ExitHistory.trace src E first t.
Proof.
  intros ((_ & Link & _ & Found & Name & _ & Label & _) & _ & _ & _ & _ & Valid &
    (_ & Ready & Base & Loan & _ & Survive & _) & Entry & Reg & _) Envs Space Slots Trace Account Report.
  refine (BufferReturn.resume L src (program A) origin c F thread D (env A) (env B) k v site o t first
    Envs Link Name Found Label (SelectRetained.fixed_preservation _ _ _ Ready)
    Space Slots Base Loan Valid Entry Survive Reg Trace Account _).
  destruct Report as (ys & words & raw & fr & fuel & ir & K & ro & arr & Conv & Out & Frame & Neg & Run & Stack & Final & Exit & Clean & Free &
    Restore & Parents & Words & Heap & Lock & Back & End & (Scan & Cells & Aux) & Held & Fit & Typed).
  exists ys,words,raw,fr,fuel,ir,K,ro,arr. do 11 (split; [assumption|]). split.
  - intros a z C. destruct (Parents a z C) as (X & Y & R & Tail).
    exact (conj X (conj Y (conj (ViewTransport.origin V D j i _ _ R) Tail))).
  - split; [exact Words|]. split; [exact (ViewTransport.keep V D j i _ _ _ _ _ _ Heap)|].
    split; [exact Lock|]. split; [exact Back|]. split; [exact End|].
    split; [exact (conj (ViewTransport.shape V D j i _ _ _ _ _ Scan) (conj Cells Aux))|].
    split; [destruct Held; constructor; assumption|now split].
Qed.
End Cross.

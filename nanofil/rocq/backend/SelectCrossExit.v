(** When a function returns to another file, the caller needs its own
    view of the heap and stack. We recover that view from the callee's
    result and the bytes that the caller registered at the call. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64File
  Gimso SelectTerms SelectFile SelectRep SelectRuntime SelectContext SelectFramedSafety
  SelectImport SelectCrossMap SelectCrossProtect SelectCrossRestore SelectFileExit.
From Backend Require SelectFamilies SelectDriver SelectLibrary.
Import ListNotations.

Definition framed E {rt code} (a : addresses rt code) F w ge c :=
  forall why v, amd64_stops a c why v ->
    (ir_outcome E (FileCall.result (function_lower w)) ge c why v \/ processor_exception why \/ runtime_exception why v) /\
    forall j, why = Procedure (Returned j) -> j = continuation F /\
      exists o m, delivered_open_with E F w ge c j v o m /\
        Runtime.objects_fit (m_regions m) /\ packet (fn_ret (call_function c)) o.

Theorem framed_outcomes E w src md origin c F thread D ge table {rt code} (a : addresses rt code) :
  let W := rebind w D in
  SelectFamilies.dispatch_closed W md ->
  validated md -> SelectDriver.covered SelectFamilies.family md -> compiles_to_amd64 md code ->
  honest W rt -> environment_of md rt ge -> SelectLibrary.open_links E W table rt code a md ge c ->
  ready_at_link W md c a -> returns_outside a c ->
  stack_space w origin -> overflow_backed w origin -> valid_context w F c -> entered F w c ->
  provenance w src origin F c -> registered_at w thread c F D -> framed E a F W ge c.
Proof.
  intros W Registry Valid Cover Built Honest Env Link [Entry Sites] Outside Space Overflow Context Enter
    (_ & Ready & Base & Loan & _ & Survive & _) Registered why v Stop.
  pose proof (SelectFamilies.file_outcomes E W table ge c md code Registry Valid Cover Built rt a ge c why v
    Honest Env (conj eq_refl Link) (conj (proj1 (proj1 (initial_call _ _ _ Entry))) (conj (conj Entry eq_refl) Outside)) Sites Stop) as Result.
  split.
  - destruct Result as [IR|Other]; [left|now right]. destruct why as [reason| | | | |]; try exact IR.
    destruct IR as (o & m & Done & Exit & Old & _). exists o,m. exact (conj Done (conj Exit Old)).
  - intros j ->. destruct Result as [(o & m & _ & _ & _ & Report)|[[Bad|Bad]|Bad]]; try discriminate; try contradiction.
    destruct (Report j eq_refl) as (t & Delivered & Bounds).
    pose proof (restore E w src origin c F thread D ge j v o t Ready Space (Overflow v t) Base Loan
      Context Enter Survive Registered Delivered) as Whole.
    split; [|exists o,t; now split]. destruct Whole as (fr & fuel & ir & K & ro & arr & _ & _ & _ & _ & _ & _ & _ & _ & Address & _).
    exact Address.
Qed.

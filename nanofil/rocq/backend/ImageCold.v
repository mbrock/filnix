(** A data [[getter]] in another file may have to initialize the
    object before returning its address. The caller owns the roots
    throughout initialization, even when the runtime calls other
    getters to resolve pointers in the object. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Amd64AuditRegisters Amd64AuditTransfer
  Located Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectHelper SelectCold Amd64GetterCold
  SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require SelectGetter EmitData ImageOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Cold.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable D : footprint.
Variable i : id.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let s := call_machine c.

(** Either word can send the processor down the slow path. The
    caller supplies [miss] from the same [cache_state] that supplies
    [published] when both words are nonzero. [SelectCold.entry_roots]
    requires the lock to be released before the call. *)
Definition request_for (source body sites : Prop) j q n p u l K ro arrays g flag receive :=
  nth_error (code A) p = Some (ins0 "call" [plt (getter_symbol (name_text n))]) /\
  foreign files locate relocate i (ins0 "call" [plt (getter_symbol (name_text n))]) u = Some (j,q) /\
  (exists log, reaches files locate relocate i c log i p u /\ depth log O) /\
  source /\ built (files j) /\ honest (active_world V j D) (rt (files j)) /\
  getter_route files locate i j q n /\ getter_return_pc files locate i p j /\
  pushable files i p u /\ FunctionImage.room c u /\ data_binding files w i j n g /\
  imported_data w n = Some (g,flag) /\ provider_row files w (at_file V j) i j n /\
  body /\ sites /\ miss u g /\
  retained_on w (program A) c l u K ro arrays /\ SelectCold.entry_roots w c l K u /\
  receive = FunctionImage.cold_result files w i c l K ro u g flag.

Definition request_by source j q n p u l K ro arrays g flag :=
  request_for source (FunctionImage.no_relocations files j n flag)
    (FunctionImage.provider_sites files locate relocate (active_world V j D) i c j q p u)
    j q n p u l K ro arrays g flag.
Definition request := request_by (ImageOrigin.source w (program A) c).

(** The provider borrows both the logical frame and its physical backing.
    Only a getter with a relocation table needs the third helper. The
    visit proves [helper_input] before it asks for a permission, so
    nobody has to permit the release of a lock that is free. *)
Definition permissions names j q p u := let W := active_world V j D in
  forall log r name v m, depth log O ->
    reaches files locate relocate i c (into i p u j q :: log) j r v ->
    nth_error (code (files j)) r = Some (ins0 "call" [plt name]) ->
    In name names -> represents_memory W v m -> site s name v ->
    coherent v (lock_state W (bytes v) (tls s)) -> helper_input W s name v ->
    foreign files locate relocate j (ins0 "call" [plt name]) v = None /\
    valid_call W name v /\ borrows W c name v /\ borrows W (ImageOrigin.lender c) name v.

(** The getter passes the original RSI to the start helper. A zero
    leaves the saved origin of the top frame in force. *)
Definition helper_for names j origin name v := let W := active_world V j D in
  In name names /\ valid_call W name v /\ borrows W c name v /\
  reg64_at v RDI = tls s /\ (name = begin_name -> reg64_at v RSI = origin).
Definition helper := helper_for [begin_name;end_name].

Definition stopped j name v why :=
  call_helper (rt (files j)) name v = None /\ helper_stop (rt (files j)) name v = Some why /\
  allowed_stop (active_world V j D) name v why.

(** The processor can skip a label, stay in the provider, return to
    the exact continuation or stop at an authorized helper. The
    caller needs no result or continuation proof after a stop. *)
Definition visits_for names j p u (receive : machine -> Prop) (state : nat -> machine -> Prop) :=
  forall r v, state r v -> let B := files j in
  recognised (code B) r /\ progress files locate relocate j r v /\
  ((exists op suf args, nth_error (code B) r = Some (Ins op suf args)) \/
   (exists label, nth_error (code B) r = Some (Label (LSym label)) /\ state (S r) v)) /\
  (forall ir access, amd64_attempts (addr B) r v access -> owns PacketRoot.image_owned (rt B) (code B) c ir v access) /\
  (forall name, nth_error (code B) r = Some (ins0 "call" [plt name]) ->
    local_call (code B) (ins0 "call" [plt name]) = None /\
    foreign files locate relocate j (ins0 "call" [plt name]) v = None /\ helper_for names j (reg64_at u RSI) name v) /\
  forall op suf args h a t, let line := Ins op suf args in
    nth_error (code B) r = Some line -> step files locate relocate j r h line v = Some (a,t) ->
    (exists k, a = next j k None /\ state k t) \/
    (a = next i (S p) (Some (back j i (S p) t)) /\ receive t) \/
    exists name why, line = ins0 "call" [plt name] /\ a = done (RuntimeStop name why) /\ stopped j name v why.

Definition visits := visits_for [begin_name;end_name].
Definition cold_structure j q n p u l K ro arrays g flag receive :=
  request j q n p u l K ro arrays g flag receive ->
  exists state, visits j p u receive state /\ state q (push_address u (address_of (addr A) (S p))).
End Cold.

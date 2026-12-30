(** An import returns the machine state that the other file reached.
    We use the same execution to justify the IR call, including the
    words the caller receives and the memory it sees after the return. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Steps ExternalMachine.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure Amd64File
  Amd64ProcedureLoop SelectTerms Gimso OpenIR SelectFile SelectRep SelectRuntime SelectContext
  SelectFramedSafety SelectImport SelectCrossExit.
From Backend Require LinkedIR LinkedExact LinkedRows SelectDriver SelectFamilies.
Import ListNotations.
Local Open Scope Z_scope.

Record file := File { program : Syntax.module; code : list line; rt : linkage;
  addr : addresses rt code; env : genv; table : imports }.

Definition good A := validated (program A) /\ SelectDriver.covered SelectFamilies.family (program A) /\
  compiles_to_amd64 (program A) (code A) /\ environment_of (program A) (rt A) (env A).

Definition ask w A origin site b xs m pc u F thread D :=
  offered w (rt A) (addr A) (env A) (table A) (program A) origin site b xs m pc u F /\
  registered_at w thread (invoke b xs m u (address_of (addr A) (S pc))) F D.

Definition answer E w A site b xs m pc u F D :=
  let k := address_of (addr A) (S pc) in let c := invoke b xs m u k in
  match call_helper (rt A) (symbol_name b) u with
  | Some v => exists o t, delivered_open_with E F (rebind w D) (environment b) c k v o t /\
      LinkedIR.accepted E (env A) site xs m o t
  | None => exists why, helper_stop (rt A) (symbol_name b) u = Some why /\
      runtime_exception (RuntimeStop (symbol_name b) why) u
  end.

(** The dispatch table must name the same entry that the thunk reads
    from the function object. A call with no continuation can stop
    or run forever. Neither case gives the caller a result. *)
Definition routes (L : LinkedIR.links) A B site b u := L (env A) (site_name site) = Some (env B,callee b) /\
  environment b = env B /\ exists j, label_pc (code B) (symbol_name b) = Some j /\
  external_at (addr A) (address_of (addr B) j) = Some (symbol_name b) /\
  address_of (addr B) j = word_at u (get_reg S64 RSI u).

Definition dispatches w A B b u k c := ~ valid_call w (symbol_name b) u /\
  match call_helper (rt A) (symbol_name b) u with
  | Some v => amd64_stops (addr B) c (Procedure (Returned k)) v
  | None => helper_stop (rt A) (symbol_name b) u = Some CallbackExit
  end.

Theorem edge L w A B origin site b xs m pc u F thread D :
  let k := address_of (addr A) (S pc) in let c := invoke b xs m u k in
  LinkedRows.environments L -> ask w A origin site b xs m pc u F thread D ->
  routes L A B site b u -> dispatches w A B b u k c ->
  framed (LinkedIR.E_link L) (addr B) F (rebind w D) (env B) c ->
  answer (LinkedIR.E_link L) w A site b xs m pc u F D.
Proof.
  intros k c Envs [[Resolve [_ [_ [_ [_ [_ [_ [Enter _]]]]]]]] Reg] [Link [Env _]] [_ Dispatch] Frame.
  unfold answer. fold k c. destruct (call_helper _ _ _) as [v|].
  2: { exists CallbackExit. exact (conj Dispatch I). }
  destruct Resolve as (_ & _ & _ & _ & Name & Found & _ & Sig & Params & (tag & Code & _) & _). rewrite Env in Found |- *.
  destruct (proj2 (Frame _ _ Dispatch) k eq_refl) as (_ & o & t & Delivery & Fit & Typed).
  exists o,t. split; [exact Delivery|]. destruct (Typed (site_result site) Sig) as [ys Packet].
  assert (Effect : LinkedIR.E_link L (env A) site xs m o t).
  { refine (LinkedIR.compiled_return _ _ _ _ _ _ _ _ _ Link Name Found _).
    destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Args & _).
    apply (proj2 (LinkedExact.exact_abi _ _ _ site xs _ _ _ tag Sig Params Code Args)).
    destruct Delivery as (fr & fuel & ir & K & ro & arr & Start & Neg & Steps & End & Final & _ & Clean & _).
    exists fr,fuel,ir,o. split; [exact Start|]. split; [exact Neg|]. split; [exact Steps|].
    split; [exact End|]. split; [exact Final|]. split; [exact Clean|].
    destruct (site_result site),o; try contradiction; reflexivity. }
  split; [exact Effect|]. intros [_ Empty].
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canonical & _).
  exact (LinkedRows.E_link_boundary _ _ _ _ _ _ _ Envs Effect Canonical Empty Fit (ex_intro _ ys Packet)).
Qed.

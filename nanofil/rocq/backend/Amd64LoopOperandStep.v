(** Each integer instruction that touches an object must find all
    the bytes of its operand mapped. We prove this from one step
    of the procedure runner, including a [[cas|compare-and-exchange]]
    whose comparison fails and leaves the object unchanged. *)

From Stdlib Require Import String List ZArith Bool.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Checks Amd64Flow Amd64Procedure Amd64LoopOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ## Moves through registers

    A move between a register and memory runs in the basic
    interpreter. If the move faults there, the procedure runner
    cannot recover by interpreting the line another way. *)

Local Definition basic_move l :=
  forall rt h s i,
    decode_line l = Some i ->
    procedure_step rt h l s =
    match step h i s with
    | Next t => Some (Continue None,t)
    | Fault _ => None
    end.

Local Lemma valid_suffix suffix w :
  suffix_size suffix = Some w ->
  suffix = "b" \/ suffix = "w" \/ suffix = "l" \/ suffix = "q".
Proof.
  unfold suffix_size. intro Width.
  repeat match type of Width with
  | context [if String.eqb suffix ?n then _ else _] =>
      destruct (String.eqb suffix n) eqn:E;
      [apply String.eqb_eq in E; subst suffix|clear E]
  end; try discriminate; auto.
Qed.

Local Lemma basic_register_move suffix w d b r :
  suffix_size suffix = Some w ->
  basic_move (Ins "mov" (Some suffix) [OReg r; OMem d b]) /\
  basic_move (Ins "mov" (Some suffix) [OMem d b; OReg r]).
Proof.
  intro Width. destruct (valid_suffix _ _ Width) as [-> | [-> | [-> | ->]]].
  all: split; intros rt h s i D;
    cbn [procedure_step]; unfold flow_step; cbn [check_step extra_step]; rewrite D;
    destruct (step h i s); reflexivity.
Qed.

Local Lemma basic_extending_move op suffix sx w d b r :
  extension_named op = Some (sx,w) ->
  basic_move (Ins op (Some suffix) [OMem d b; OReg r]).
Proof.
  unfold extension_named. intro Name.
  repeat match type of Name with
  | context [if String.eqb op ?n then _ else _] =>
      destruct (String.eqb op n) eqn:E;
      [apply String.eqb_eq in E; subst op|clear E]
  end; try discriminate.
  all: intros rt h s i D; cbn [procedure_step]; unfold flow_step;
    cbn [check_step extra_step]; rewrite D; destruct (step h i s); reflexivity.
Qed.

Local Definition memory_move i :=
  match i with
  | ILoad _ _ _ | ILoadExt _ _ _ _ _ | IStore _ _ _ => True
  | _ => False
  end.

(** The integer selector uses register sources for its
    conditional moves. We rule these out along with shifts,
    immediate products and address calculations before
    considering moves and extending loads. *)
Local Ltac register_only D Move :=
  repeat lazymatch type of D with
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate D
  | (if ?b then _ else _) = _ => destruct b; try discriminate D
  end; injection D as <-; inversion Move.

Local Lemma two_operand_move op suffix w src dst i :
  suffix_size suffix = Some w ->
  decode_two op w src dst = Some i ->
  memory_move i ->
  basic_move (Ins op (Some suffix) [src;dst]).
Proof.
  intros Width D Move. unfold decode_two in D.
  destruct (String.eqb op "mov") eqn:Mov.
  - apply String.eqb_eq in Mov. subst op. unfold decode_move in D.
    destruct (memory_operand src) eqn:Src, (memory_operand dst) eqn:Dst;
      try discriminate.
    + destruct (sized_register w dst) eqn:Reg; try discriminate.
      destruct src; try discriminate Src. destruct dst; try discriminate Reg.
      exact (proj2 (basic_register_move _ w _ _ _ Width)).
    + destruct (sized_register w src) eqn:Reg; try discriminate.
      destruct dst; try discriminate Dst. destruct src; try discriminate Reg.
      exact (proj1 (basic_register_move _ w _ _ _ Width)).
    + destruct (sized_source w src), (sized_register w dst); try discriminate.
      injection D as <-. inversion Move.
  - destruct (String.eqb op "movabs").
    + unfold decode_wide_move in D.
      destruct w; try discriminate. destruct src as [[[n|]|]| | | | | | | | | | | ];
        try discriminate.
      destruct (sized_register S64 dst), (wide_immediate_fits n); try discriminate.
      injection D as <-. inversion Move.
    + destruct (String.eqb op "shr"); [unfold decode_shift in D; register_only D Move|].
      destruct (String.eqb op "shl"); [unfold decode_shift in D; register_only D Move|].
      destruct (String.eqb op "sar"); [unfold decode_shift in D; register_only D Move|].
      destruct (String.eqb op "imul"); [unfold decode_factors in D; register_only D Move|].
      destruct (String.eqb op "lea"); [unfold decode_lea32 in D; register_only D Move|].
      destruct (String.eqb op "cmovne"); [unfold decode_cmov in D; register_only D Move|].
      destruct (binary_named op).
      * destruct (sized_source w src), (sized_register w dst); try discriminate.
        injection D as <-. inversion Move.
      * destruct (extension_named op) as [[sx z]|] eqn:Ext; try discriminate.
        destruct (sized_register z src), (sized_register w dst) eqn:Reg; try discriminate.
        -- injection D as <-. destruct sx; inversion Move.
        -- destruct (memory_operand src) eqn:Src; try discriminate.
           destruct src; try discriminate Src. destruct dst; try discriminate Reg.
           eapply basic_extending_move. exact Ext.
Qed.

Local Lemma memory_move_basic l i :
  decode_line l = Some i -> memory_move i -> basic_move l.
Proof.
  intros D Move. destruct l as [| |op [suffix|] args|]; try discriminate.
  - cbn [decode_line] in D. destruct (suffix_size suffix) as [w|] eqn:Width; try discriminate.
    destruct args as [|src [|dst [|extra rest]]]; try discriminate.
    + unfold decode_one in D. destruct (sized_register w src); try discriminate.
      destruct (String.eqb op "idiv"), (String.eqb op "div"), (unary_named op);
        try discriminate; injection D as <-; inversion Move.
    + eapply two_operand_move; eassumption.
    + destruct rest; try discriminate. unfold decode_product in D. register_only D Move.
  - cbn [decode_line] in D. unfold decode_bare in D.
    destruct args as [|dst [|extra rest]]; try discriminate.
    + destruct (String.eqb op "cwtd"), (String.eqb op "cltd"), (String.eqb op "cqto");
        try discriminate; injection D as <-; inversion Move.
    + destruct (set_condition op), (sized_register S8 dst); try discriminate.
      injection D as <-. inversion Move.
Qed.

(** ## The mapping check

    The procedure runner also handles immediate stores and locked
    exchanges. Those forms decode the width and memory operand in
    the extended interpreter. Both interpreters reject an unmapped
    access before they update the machine. *)

(** A register load leaves memory alone. A store can replace
    precisely one word of the decoded size. A locked comparison
    can do either, according to the low bits of the accumulator. *)
Theorem decoded_payload_frame rt h l s action t z addr :
  procedure_step rt h l s = Some (action,t) ->
  decoded_payload l = Some (z,addr) ->
  accessible z (effective_address addr s) s = true /\
  action = Continue None /\ mapped t = mapped s /\
  (bytes t = bytes s \/
    (match decode_line l with Some i => stores i | None => true end = true /\
     exists v, bytes t = write_at z (bytes s) (effective_address addr s) v)).
Proof.
  intros Run Access. unfold decoded_payload in Access.
  destruct (decode_line l) as [i|] eqn:D.
  - pose proof (memory_move_basic l i D) as Basic.
    destruct i; try discriminate Access;
      injection Access as <- <-; rewrite (Basic I rt h s _ D) in Run;
      cbn [step] in Run;
      repeat match type of Run with
      | context [if ?c then _ else _] => destruct c; try discriminate
      end; injection Run as <- <-; repeat split;
      first [left; reflexivity|right; split; [reflexivity|eexists; reflexivity]].
  - destruct l as [| |op [suffix|] [|src args]|]; try discriminate.
    destruct src as [[[n|]|]|r| | | | | | | | | | ]; try discriminate;
      destruct args as [|[| |d b| | | | | | | | | ] [|extra rest]]; try discriminate.
    + destruct (String.eqb op "mov") eqn:Mov; try discriminate.
      apply String.eqb_eq in Mov. subst op.
      destruct (suffix_size suffix) as [w|] eqn:Width,
        (memory_operand (OMem d b)) as [a|] eqn:Mem;
        try discriminate.
      injection Access as <- <-.
      cbn [procedure_step] in Run. unfold flow_step in Run. cbn [check_step] in Run.
      rewrite D in Run. cbn [extra_step] in Run. unfold immediate_store in Run.
      rewrite Width, Mem in Run.
      destruct (immediate_fits w n && accessible w (effective_address a s) s) eqn:OK.
      * apply andb_true_iff in OK. split; [exact (proj2 OK)|].
        destruct (valid_suffix _ _ Width) as [-> | [-> | [-> | ->]]];
          injection Run as <- <-; repeat split; right; repeat split; eexists; reflexivity.
      * destruct (valid_suffix _ _ Width) as [-> | [-> | [-> | ->]]]; discriminate.
    + destruct (String.eqb op "lock cmpxchg") eqn:Cas; try discriminate.
      apply String.eqb_eq in Cas. subst op.
      destruct (suffix_size suffix) as [w|] eqn:Width,
        (memory_operand (OMem d b)) as [a|] eqn:Mem;
        try discriminate.
      destruct (sized_register w (reg r)) eqn:Reg; try discriminate.
      injection Access as <- <-.
      cbn [procedure_step] in Run. unfold flow_step in Run. cbn [check_step] in Run.
      rewrite D in Run. cbn [extra_step] in Run. unfold locked_exchange in Run.
      rewrite Width, Mem, Reg in Run.
      destruct (accessible w (effective_address a s) s); [|discriminate].
      injection Run as <- <-. split; [reflexivity|]. split; [reflexivity|].
      unfold cmpxchg_state. rewrite bytes_set_flags, mapped_set_flags.
      destruct (Z.eqb _ _); split; try reflexivity.
      * right. split; [reflexivity|]. eexists. reflexivity.
      * left. reflexivity.
Qed.

Theorem decoded_payload_accessible rt h l s action t z addr :
  procedure_step rt h l s = Some (action,t) ->
  decoded_payload l = Some (z,addr) ->
  accessible z (effective_address addr s) s = true.
Proof.
  intros Run Access. exact (proj1 (decoded_payload_frame _ _ _ _ _ _ _ _ Run Access)).
Qed.

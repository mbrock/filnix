(** Calling a variadic function can allocate memory even when the
    caller and callee share a file. We record the copy of the arguments
    so the caller can account for that memory when it returns. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Plan Layout Amd64Memory Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64ProcedureLoop Gimso SelectTerms SelectCrossEdge FunctionImage Amd64File Amd64AuditCompiler
  Amd64Compiled SelectRouting SelectDriver SelectFamilies SelectTrack SelectInv SelectRep.
From Backend Require ImageOutside SameFileVariadic ImageLibraryLines ImageLibrary SelectRuntime ImageViews
  SelectScope SelectRun Regs LinkedIR ImagePolicy ExitHistory ReturnCut Lift.

Section File.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let A := files i.
Let md := program A.
Let ge := env A.
Context {extra : list Values.ptr}.
Variable E : OpenIR.effect.
Let history := LinkedIR.E_link_roots extra L.
Let w := ImageViews.active_world V i D.

(** When the adapter allocates a copy, we add it to the history.
    When the caller only moves a result, we keep the history unchanged. *)
Theorem row enabled s : built A -> image_linked files locate units relocate ->
  SelectRuntime.honest w (rt A) -> SelectScope.all_on (family_with true enabled) md s = true ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    SelectRun.leaves (policy_of mode) = ImagePolicy.leaves files locate relocate i ->
    forall x l pc u, s (fn x) = true -> SelectScope.outgoing md s (fn x) ->
    thunk_with true false false true md x = true -> SameFileVariadic.selected files units relocate V i x = true ->
    SameFileVariadic.loader files V i x ->
    site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
    let state := tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode)) in
    state c l pc u -> run_by mode (OutsideStep:=E) FileCall.owned (ReturnCut.result_by (ir_runs E) w ge) ge (layout_of md)
      (cuts os md) (rep os md state) c false l pc u.
Proof.
  intros Good Linked Honest All os a mode Built Listing Policy x l pc u Scope Calls Pass Pick Load Site Cut Machine
    state [[Before Inv] [_ Actual]].
  pose proof (ImageOutside.call_operands files V i D Good) as Typed.
  destruct Good as (Valid & _ & (_ & _ & _ & Unique) & _). fold A in Unique. rewrite Listing in Unique.
  set (record := Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode)).
  refine (track_by a mode ge (fun _ => True) record c false l pc u _ _ (fun _ _ _ _ _ H => H) _ I Actual).
  refine (thunk_to (OutsideStep:=E) w md os a ge (fun _ _ _ => false) true enabled Built Unique Typed Valid s All mode
    (table A) false false true _ (rep os md record) (ReturnCut.local_by (ir_runs E) w ge) ltac:(discriminate) Honest x c l pc u
    _ _ Scope Calls ltac:(discriminate) _ ltac:(discriminate) Pass Site Cut Machine Inv).
  - intros xs base Fresh Room t j v Eq [At Next]. split; [exact At|]. split; [|exact Next].
    rewrite Eq. exact (ExitHistory.copied w history _ _ _ _ Before Fresh Room).
  - intros t j v [Same [At Next]]. exact (conj At (conj (ExitHistory.same w history _ _ _ Before Same) Next)).
  - intros _ ord eb off op idx dest name sig args g Act Decode Direct.
    destruct (SameFileVariadic.binding files locate units relocate V i D x Pick Load _ _ _ _ _ _ _ _ _ _ Act Decode Direct) as
      ((p & Label & Size & Local & Inside) & (q & Get & Last & Here & Getter) & Link).
    split; [fold A in Link; rewrite Listing in Link; exact Link|]. split.
    + apply ImageLibraryLines.caller. intro v. unfold stays. rewrite Policy.
      exact (ImageLibrary.direct_here files locate i units relocate _ p v Linked Local Inside Label Size).
    + split.
      * intro v. unfold stays. rewrite Policy.
        pose proof (ImageLibrary.direct_here files locate i units relocate _ q v Linked Here Getter Get Last) as At.
        unfold ImagePolicy.leaves,foreign,destination,file_decode,local_call,outside_call in At |- *.
        cbn [helper_form ins0 plt sym] in At |- *. unfold A in Get. now rewrite Get in At |- *.
      * split; intros v dst At; unfold stays; rewrite Policy; unfold ImagePolicy.leaves,foreign,destination; fold A; rewrite Listing; cbn [code].
        -- assert (D0 : file_decode (output_lines os) SelectAdapterCall.generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
           rewrite D0. assert (Found : line_at (addr A) (SelectRuntime.word_at v (effective_address (mkAddress RSI 8) v)) = Some dst) by (rewrite Listing; exact At).
           unfold FunctionImage.lookup. fold A. rewrite Found.
           destruct (accessible S64 _ _); [destruct (Fin.eq_dec i i); [reflexivity|contradiction]|reflexivity].
        -- assert (D0 : file_decode (output_lines os) SelectFastCall.indirect_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
           rewrite D0. unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range.
           assert (Found : line_at (addr A) (SelectRuntime.word_at v (get_reg S64 RSI v)) = Some dst) by (rewrite Listing; exact At).
           unfold FunctionImage.lookup. fold A. rewrite Found.
           destruct (accessible S64 _ _); [destruct (Fin.eq_dec i i); [reflexivity|contradiction]|reflexivity].
Qed.
End File.

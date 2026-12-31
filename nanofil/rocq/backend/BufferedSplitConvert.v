(** A conversion to or from an unsigned long branches at the signed
    limit. We use the same [[frame]] and the same result move on both paths. *)
From Backend Require BufferedFrame BufferedCut BufferedAdvance FixedPublic FixedSender.
From Backend Require BufferedOrigin.
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ieee Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Text Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64Xmm
  Amd64StaticUsesLines Amd64File Located LocatedFloat SelectRep SelectFile SelectMoves SelectLet
  SelectCompare SelectALU SelectSpill SelectScratch SelectLanes SelectSplit SelectLimit
  Amd64AuditEffect Amd64LoopGuard Amd64Labels Gimso SelectFragment Amd64ProcedureLoop
  SelectSplitLet SelectRoutes SelectInv SelectDriver LocatedAllocation LocatedTyped Fuse Amd64Compiled Amd64AuditCompiler.
From Backend Require Import SelectRouting SelectLetRoute.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectSticky SelectUnsigned.
From Backend Require RootLet BufferEntry PacketTransfer.
From Backend Require Import BufferedSplitLet.
Theorem run_unsigned_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md os a ge result route fam_unsigned.
Proof.
  intros V Plain Keep Built Labels. apply (run_split_let w md os a ge route _ V Plain Keep Built).
  - intros item ord eb off idx d k o args Act Ok.
    destruct (unsigned_shape _ _ _ _ _ Ok) as (p & arg & src & -> & -> & -> & Dest & _).
    split; [right; destruct p; auto|]. apply no_resumes. unfold emitted. rewrite Act,unsigned_emitted.
    unfold unsigned_lines,rstore_key,slot_store,with_slot. rewrite Dest. rewrite !Forall_app.
    split; [split; [exact (stage_form _ _ _ false _)|destruct p; repeat constructor]|destruct (slot _ _); repeat constructor].
  - intros c local contract rep entry rc idx f st locals cs b locs rest j m fuel d k o args u pm i l Ok Input.
    destruct (unsigned_shape _ _ _ _ _ Ok) as (p & arg & src & -> & -> & -> & Dest & X & Loc).
    split; [exact Loc|]. split; [congruence|].
    destruct (scalar_operand rc arg src ge pm st c entry m u L (or_introl (or_intror eq_refl)) X) as [Access Value].
    { intros n E. subst arg. apply Input. exists [L]. split; [destruct p; reflexivity|]. split; [now left|left;auto]. }
    set (x := read_input S64 src u). set (site := local_label (rc_cx rc) b (Text.decimal idx)).
    pose proof (stage_operand a c (layout_of md) l rc arg src false "a" RAX u X Access (or_introl (conj eq_refl eq_refl))) as Load.
    change (moves a c (layout_of md) l u (rload rc arg L "a") (set_reg S64 RAX x u)) in Load.
    assert (Nonempty : rload rc arg L "a" <> []) by (destruct Load as (op & suf & args & Eq & _); congruence).
    exists (unsigned_lines rc b (Text.decimal idx) p arg),(ieee_from_int (format_of p) x).
    split; [apply unsigned_emitted|]. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    split; [destruct p; [apply (rounded SingleLane)|apply (rounded DoubleLane)]|]. split.
    + change (value_x ge (view pm st) L arg = Some (WInt x)) in Value.
      unfold l,i. unfold pm in Value. destruct p; cbn -[value_x view lo_place op_res ieee_from_int] in Value |- *;
        rewrite Value; reflexivity.
    + intros pc last Here Open End. unfold unsigned_lines in Here. fold site in Here.
      destruct (placed_split _ _ _ _ Here) as [Start Tail]. destruct (placed_split _ _ _ _ Tail) as [Body Stop].
      set (first := (pc + List.length (rload rc arg L "a"))%nat) in *.
      set (mid := (first + List.length (paths (site "small") (site "converted") p))%nat) in *.
      assert (Len : last = S mid) by (unfold last,unsigned_lines,mid,first,site; rewrite !length_app;
        destruct p; cbn [from_xmm floating List.length]; lia).
      assert (Less : (pc < first < mid)%nat).
      { split; [unfold first; destruct (rload _ _ _ _); [contradiction|cbn; lia]|unfold mid; destruct p; cbn; lia]. }
      assert (Pre : trace a c (layout_of md) l (rload rc arg L "a") u (delivered u RAX x)).
      { eapply trace_move; [exact Load|]. split; [split; [reflexivity|split; [reflexivity|]]|].
        - intros r Obs Ne. now rewrite get_set_reg_other by assumption.
        - rewrite get_set_reg_same by easy. apply input_range. }
      pose proof (straight (OutsideStep:=OutsideStep) (result:=contract) a c ge (layout_of md) l local (cuts os md) rep
        _ _ _ _ Start ltac:(intros; apply Open; lia) (load_stays local rc arg L "a") Pre) as Head.
      fold first in Head. rewrite Open in Head by lia.
      replace false with (match rload rc arg L "a" with [] => cuts os md pc | _ => false end)
        by (destruct (rload _ _ _ _); contradiction || reflexivity). apply Head. intros v A.
      eapply unsigned_run; [exact Labels|exact Body|intros; apply Open; lia|exact A|].
      fold mid. intros t Lane. rewrite Open by lia.
      assert (Size : last = (mid + List.length (from_xmm (floating p) "xmm0" "a"))%nat)
        by (destruct p; cbn; lia).
      rewrite Size in End. pose proof (straight (OutsideStep:=OutsideStep) (result:=contract) a c ge (layout_of md) l local (cuts os md) rep
        _ _ _ _ Stop ltac:(intros; apply Open; lia) ltac:(destruct p; (apply ins_stays; [discriminate|intros line []])) (extract_trace a c _ _ _ _ _ _ Lane) End) as Done.
      destruct p; exact Done.
Qed.
From Backend Require Import SelectRestore.
Theorem run_restore_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  BufferedLet.handles (OutsideStep:=OutsideStep) w md os a ge result route fam_restore.
Proof.
  intros V Plain Keep Built Labels. apply (run_split_let w md os a ge route _ V Plain Keep Built).
  - intros item ord eb off idx d k o args Act Ok.
    destruct (restore_shape _ _ _ _ _ Ok) as (p & arg & src & -> & -> & -> & _).
    split; [left; auto|]. apply no_resumes. unfold emitted. rewrite Act,restore_emitted.
    unfold restore_code,split_code,compare_code,rstore_key,slot_store,with_slot. rewrite !Forall_app.
    split; [split; [split; [apply stage_form|destruct p; repeat constructor]|destruct p; repeat constructor]|].
    destruct (nm_find _ _); [|destruct (slot _ _)]; repeat constructor.
  - intros c local contract rep entry rc idx f st locals cs b locs rest j m fuel d k o args u pm i l Ok Input.
    destruct (restore_shape _ _ _ _ _ Ok) as (p & arg & src & -> & -> & -> & Width & Loc & X).
    split; [exact Loc|]. split; [auto|].
    assert (K : scalar_class (floating p)) by (right; destruct p; auto).
    destruct (scalar_operand rc arg src ge pm st c entry m u _ K X) as [Access Value].
    { intros n E. subst arg. apply Input. exists [floating p]. split; [destruct p; reflexivity|]. split; [now left|exact K]. }
    replace (integer_size (floating p)) with (lane p) in Access,Value by (destruct p; reflexivity).
    set (x := read_input (lane p) src u) in *.
    assert (Fit : fits (format_of p) x).
    { pose proof (wrap_range (lane p) x) as R. unfold x in R. rewrite input_range in R. destruct p; exact R. }
    exists (restore_code rc b (decimal idx) p arg),(wrap S64 (sse_integer (format_of p) Unsigned L x (2^64))).
    split; [apply restore_emitted|].
    assert (Nonempty : compare_code rc p arg <> []) by
      (intro E; apply app_eq_nil in E as [_ E]; destruct p; discriminate).
    split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|]. split; [apply wrap_wrap|]. split.
    + unfold l,i. unfold pm in Value. destruct p; cbn -[value_x view lo_place op_res sse_integer wrap] in Value |- *;
        rewrite Value; reflexivity.
    + intros pc last Here Open End. set (site := local_label (rc_cx rc) b (decimal idx)).
      refine (split_run a c ge (layout_of md) l local (cuts os md) rep pc u
        (compare_code rc p arg) "jb" (site "small") (adjust_code p) (truncate_float (floating p) L) (site "converted")
        CondB (compared u p x) _ Labels Here Open Nonempty ltac:(destruct p; discriminate) ltac:(discriminate)
        ltac:(discriminate) _ _ _
        eq_refl (fun _ _ _ => eq_refl) (compare_trace a c _ l rc p arg src u X Access) _ End).
      all: try solve [destruct p; try unfold compare_code; repeat first [apply append_stays | apply load_stays | apply ins_stays; [discriminate|] | solve [intros line []]]].
      intros v C. pose proof C as [[B [M Other]] [A [T Flag]]].
      cbn [condition_holds]. rewrite Flag, <- (unsigned_agrees (format_of p) x ltac:(destruct p; reflexivity) Fit).
      destruct (below _ _); [|now apply adjust_trace].
      eapply scalar_trace with (ops:=[ToInteger p S64 XMM0 RAX]); [destruct p; repeat constructor|].
      cbn [fold_left xmm_step]. rewrite A,trunc_value. split.
      * split; [exact B|]. split; [exact M|]. intros r Obs Ne. rewrite get_set_reg_other by exact Ne. now apply Other.
      * now rewrite get_set_reg_same by easy.
Qed.

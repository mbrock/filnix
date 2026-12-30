(** The processor has four registers for argument words. We check
    that loading a pointer through RAX leaves the arguments already
    in those registers intact. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import SelectRouting Asm Plan Layout EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64AuditDecode Amd64File Amd64Labels Located Gimso SelectRep SelectFile SelectMoves SelectPacket
  SelectRoutes SelectSnapshotKeep SelectSnapshotAccess SelectSnapshotLoad SelectSnapshotArgs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma place_scratch rs zs s t : scratch s t -> scratch (place rs zs s) (place rs zs t).
Proof.
  revert zs s t. induction rs as [|r rs IH]; intros [|z zs] s t Same; try exact Same.
  apply IH. destruct Same as (B & M & Reg). split; [exact B|]. split; [exact M|]. intros q Ne.
  destruct (gpr_eqb q (snd r)) eqn:E.
  - apply gpr_eqb_eq in E. subst q. now rewrite !get_set_reg_same.
  - assert (Other : q <> snd r) by (intros ->; now rewrite gpr_eqb_refl in E).
    rewrite !get_set_reg_other by exact Other. exact (Reg q Ne).
Qed.

Definition line_for w r g := adapter_registers [adapter_word true w] [loc r] g.

Definition via w z s := match w with
  | Wf _ (SrcAux _) => read_aux s z
  | Wf _ SrcSnapshot => set_reg S64 RAX (get_reg S64 R12 s) s
  | _ => s end.

Fixpoint fill (rs : list lane) ws zs s := match rs,ws,zs with
  | r::rs',w::ws',z::zs' => fill rs' ws' zs' (set_reg S64 (snd r) z (bare (via w z s)))
  | _,_,_ => bare s end.

Section Bank.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (mode : routing a) (ge : genv) (cut : nat -> bool)
  (rep : function_call -> lconfig -> nat -> machine -> Prop).
Let run := run_by mode FileCall.owned result ge lo cut rep c.
Context (v : machine) (b : Z) (n : nat) (g : string).
Hypothesis Readable : reads c lo l v b n.
Hypothesis Count : (n <= 32)%nat.
Hypothesis Unique : unique_labels code = true.

Lemma copy pc s r z : In r bank -> get_reg S64 RAX s = z ->
  nth_error code pc = Some (ins "mov" "q" [reg "rax";reg (reg64 (fst r))]) ->
  run (cut (S pc)) l (S pc) (set_reg S64 (snd r) z s) -> run false l pc s.
Proof.
  intros Lane <- Here Next. destruct Lane as [<-|[<-|[<-|[<-|[]]]]].
  all: eapply routed_line; [exact Here|apply ordinary_here; discriminate| |intro h; exists l; split; [apply rt_refl|exact Next]].
  all: eexists; split; [reflexivity|intros p size rights Touch; discriminate].
Qed.

Lemma one pc s r w z : In r bank -> fetch v b (lc_mem l) n w z ->
  bytes s = bytes v -> mapped s = mapped v -> get_reg S64 R12 s = b -> ((0 < n)%nat -> get_reg S64 R13 s = Amd64Aux.aux_address (Amd64Machine.bytes v) b) ->
  let lines := line_for w r g in let last := (pc + List.length lines)%nat in
  placed_at code pc lines -> (forall j, (pc < j < last)%nat -> cut j = false) ->
  (forall t, scratch s t -> bare t = bare (via w z s) -> run (cut last) l last (set_reg S64 (snd r) z t)) -> run false l pc s.
Proof.
  intros Lane Fetch B M Base Array lines last Here Open Done. unfold last,lines,line_for in *. destruct Fetch as [i k I Kind|i I|].
  - destruct (payload a c lo l v b n Readable Count s i r (or_intror Lane) I B M Base) as (op & suf & args & Eq & Permit & Move).
    injection Eq as <- <- <-. destruct Kind as [->| ->]; apply placed_cons in Here as [Line _].
    all: eapply routed_line; [exact Line|apply ordinary_here; discriminate|exact Permit|intro h; rewrite Move; exists l; split; [apply rt_refl|]].
    all: cbn [adapter_registers adapter_word adapter_operand_of loc fst snd is_single app List.length] in Done;
      rewrite Nat.add_1_r in Done; apply Done; repeat split; auto.
  - change (placed_at code pc (snapshot_load (AoSnapshotLower (8*Z.of_nat i)) g ++
      [ins "mov" "q" [reg "rax";reg (reg64 (fst r))]])) in Here.
    destruct (placed_split _ _ _ _ Here) as [First Tail]. apply placed_cons in Tail as [Last _].
    cbn [adapter_registers adapter_load snapshot_load adapter_word adapter_operand_of loc fst snd is_single app List.length] in Open,Done.
    refine (shadow a c lo l mode ge cut rep v b n Readable Count pc s g i I B M (Array ltac:(lia)) Unique First ltac:(intros; apply Open; lia) _).
    intros t Same Word Exact. rewrite Open by lia. eapply copy; [exact Lane|exact Word|exact Last|].
    replace (pc+6)%nat with (S (pc+5)) in Done by lia. now apply Done.
  - apply placed_cons in Here as [First Tail]. apply placed_cons in Tail as [Last _].
    cbn [adapter_registers adapter_load snapshot_load adapter_word adapter_operand_of loc fst snd is_single app List.length] in Open,Done.
    eapply routed_line; [exact First|apply ordinary_here; discriminate| |].
    + eexists. split; [reflexivity|intros p size rights Touch; discriminate].
    + intro h. exists l. split; [apply rt_refl|]. set (t := set_reg S64 RAX (get_reg S64 R12 s) s).
      change (run (cut (S pc)) l (S pc) t). rewrite Open by lia. eapply copy; [exact Lane| |exact Last|].
      * unfold t. rewrite get_set_reg_same,wrap_small by (try reflexivity; apply get_reg_range). exact Base.
      * replace (pc+2)%nat with (S (S pc)) in Done by lia. apply Done; [|reflexivity]. split; [reflexivity|]. split; [reflexivity|].
        intros q Ne. now apply get_set_reg_other.
Qed.

Lemma registers ws zs : Forall2 (fetch v b (lc_mem l) n) ws zs ->
  forall rs pc s, incl rs bank -> (List.length zs <= List.length rs)%nat ->
  bytes s = bytes v -> mapped s = mapped v -> get_reg S64 R12 s = b -> ((0 < n)%nat -> get_reg S64 R13 s = Amd64Aux.aux_address (Amd64Machine.bytes v) b) ->
  let lines := adapter_registers (map (adapter_word true) ws) (map loc (firstn (List.length zs) rs)) g in
  let last := (pc + List.length lines)%nat in
  placed_at code pc lines -> (forall j, (pc <= j <= last)%nat -> cut j = false) ->
  (forall t, scratch (place rs zs s) t -> bare t = fill rs ws zs s -> run false l last t) -> run false l pc s.
Proof.
  intro Fetch. induction Fetch as [|w z ws zs Word Tail IH]; intros rs pc s Sub Fit B M Base Array lines last Here Open Done.
  - unfold last,lines in Done. cbn [adapter_registers map List.length] in Done.
    rewrite Nat.add_0_r in Done. destruct rs; apply Done; repeat split; auto.
  - destruct rs as [|r rs]; [cbn in Fit; lia|]. pose proof (Sub r (or_introl eq_refl)) as Lane.
    set (rest := adapter_registers (map (adapter_word true) ws) (map loc (firstn (List.length zs) rs)) g).
    assert (Split : lines = line_for w r g ++ rest).
    { unfold lines,line_for,rest. destruct Word as [i k I [->| ->]|i I|]; reflexivity. }
    unfold last in *. rewrite Split in Here,Open,Done. rewrite length_app,Nat.add_assoc in Open,Done.
    apply placed_split in Here as [First Rest].
    refine (one pc s r w z Lane Word B M Base Array First ltac:(intros; apply Open; lia) _).
    intros t Same Exact. rewrite Open by lia. destruct Same as (Bt & Mt & Reg).
    refine (IH rs _ (set_reg S64 (snd r) z t) ltac:(intros q Q; apply Sub; now right) ltac:(cbn in Fit; lia) (eq_trans Bt B) (eq_trans Mt M) _ _ Rest
      ltac:(intros; apply Open; unfold rest; lia) _).
    + rewrite get_set_reg_other,Reg by (destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; discriminate). exact Base.
    + rewrite get_set_reg_other,Reg by (destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; discriminate). exact Array.
    + intros u (Bu & Mu & Ru) Final. apply Done.
      2: { cbn [fill]. rewrite <- Exact. rewrite Final. clear -rs ws zs t r z.
           destruct rs,ws,zs; try reflexivity. destruct w; destruct s; try reflexivity.
           cbn [fill via read_aux]. unfold read_aux. change (get_reg S64 R13 (set_reg S64 (snd r) z (bare t))) with
             (get_reg S64 R13 (set_reg S64 (snd r) z t)).
           destruct (get_reg S64 R13 (set_reg S64 (snd r) z t) =? 0); reflexivity. }
      destruct (place_scratch (r::rs) (z::zs) s t (conj Bt (conj Mt Reg))) as (Bp & Mp & Rp).
      split; [exact (eq_trans Bu Bp)|]. split; [exact (eq_trans Mu Mp)|]. intros q Q. rewrite Ru by exact Q. now apply Rp.
Qed.
End Bank.

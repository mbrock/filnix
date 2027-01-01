(** A call to free can release an object while an older caller waits.
    We check that the [[thunk]] reaches the library. When the call
    returns, we use the IR step to update the caller's allocation history. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64AuditCompiler Located SelectTerms SelectRep SelectDriver SelectFragment SelectImportResume
  SelectCrossEdge FunctionImage SelectRuntime OpenLocated SelectImportRoots.
From Backend Require SelectFree SelectOutsideForm ImageLibrary LibraryMixed SelectOutsideCall
  LibraryRegistered SelectImportLane SelectResult ExitHistory LinkedIR.
Import ListNotations.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Routes.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable i : id.
Variable w : world.
Let A := files i.
Let target := SelectOutsideForm.target free_name 1065.

(** A registered entry must name both addresses that the machine uses.
    The caller enters its own thunk, even if another file has a weak
    definition with the same name. *)
Definition check (r : LibraryMixed.spec) :=
  match symbol_address (rt A) SelectFree.implementation, fast_object w free_name,
      symbol_address (rt A) (getter_symbol "free") with
  | Some dst, Some (_,entry), Some g =>
      Z.eqb dst entry && Z.eqb dst (LibraryMixed.destination r) && Z.eqb g (LibraryMixed.getter r) &&
      Z.eqb (LibraryMixed.signature r) 1065 && LibraryMixed.abi r CVoid [Arg P (Const 0)] &&
      ImageLibrary.external_fast files locate i w free_name 1065 && ImageLibrary.local_entry files i relocate target
  | _,_,_ => false end.

Lemma routing units r : check r = true -> free_at files locate units relocate i.
Proof.
  unfold check. destruct (symbol_address _ _) as [dst|] eqn:Impl; [|discriminate].
  destruct (fast_object _ _) as [[tag entry]|] eqn:Entry; [|discriminate].
  destruct (symbol_address (rt A) (getter_symbol "free")) as [g|]; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[[-> _] _] _] _] Out] Here] _.
  destruct (ImageLibrary.routes files locate i w free_name 1065 units Out) as ((d & Fast & Away) & Get & No & _).
  rewrite Entry in Fast. injection Fast as _ <-. split; [exact Get|]. split; [now exists entry|].
  split; [exact No|]. intros z (p & k & (_ & _ & Lab) & _ & Rel & Diff & _).
  unfold ImageLibrary.local_entry in Here. fold A in Here. change (label_pc (code A) target = Some p) in Lab.
  change (relocate i target = Some z) in Rel. rewrite Lab,Rel in Here. now apply Z.eqb_eq in Here.
Qed.
End Routes.

(** The IR handles free directly. A successful step tells us which
    argument the IR evaluated and which memory the caller receives. *)
Lemma core ge c d label src rest jump : ge_free ge = free_res -> find_fn ge free_name = None ->
  external_target ge free_name = true -> step_rel ge c d -> fr_doomed (c_frame c) = None ->
  fr_at (c_frame c) = Exec label (Call CVoid (Global free_name) [Arg P src] :: rest) jump ->
  exists x, free_res x (c_mem c) = Some (ok,c_mem d).
Proof.
  intros Free Find Global Step Doom At. destruct Step as [c d H|c q k base H Fresh];
    unfold Semantics.step in H; rewrite At,Doom in H; unfold inst_step,external_call in H;
    rewrite Find,Global,Free in H; destruct (map_option _ _) as [xs|]; try discriminate;
    destruct xs as [|x [|y ys]]; try discriminate; destruct (free_res _ _) as [[[[ ]|why|why] t]|] eqn:Done;
    try discriminate; cbn [doomed_result] in H; rewrite ?Doom in H; try discriminate.
  injection H as <-. now exists x.
Qed.

Variable OutsideStep : OpenIR.effect.

Lemma advance w L ge lo m l next label src rest jump : ge_free ge = free_res -> find_fn ge free_name = None ->
  external_target ge free_name = true -> lf_doomed (lc_frame l) = None ->
  lf_at (lc_frame l) = Exec label (Call CVoid (Global free_name) [Arg P src] :: rest) jump ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) m (lc_mem l) -> open_lstep OutsideStep ge lo l next ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) m (lc_mem next).
Proof.
  intros Free Find Global Doom At Before Move. destruct Move as [l next Step|l site xs o t e s0 s1 s2 lf pm c _ Site].
  - destruct Step as [lf cs u fuel s0 d s1 s2 s3 f pm _ Step|lf cs u fuel s0 d caller pd st f _ Step|lf caller pd cs u fuel d s1 s2 pm Step];
      destruct (core _ _ _ label src rest jump Free Find Global Step Doom At) as [x Done];
      exact (ExitHistory.freed _ _ _ _ _ _ Before Done).
  - destruct Site as [(_ & Point & _ & _ & Other)|(_ & q & b & Point & _)].
    + unfold c,lf in Point. cbn [config_of c_frame fr_at frame_of lc_frame with_store lf_at] in Point.
      assert (Name : site_name site = free_name) by congruence. rewrite Name in Other. discriminate.
    + unfold c,lf in Point. cbn [config_of c_frame fr_at frame_of lc_frame with_store lf_at] in Point. congruence.
Qed.

(** The caller must know which objects remain live after free returns.
    We update its allocation history using the memory it receives. *)
Lemma receipt L w md os {rt} (a : addresses rt (output_lines os)) ge c parent rc resume l site out exit pc v src
    (result : FileCall.exit_contract) :
  let dest := SelectImportLane.General (SelectResult.Plain None) in
  ge_free ge = free_res -> find_fn ge free_name = None -> external_target ge free_name = true ->
  lf_doomed (lc_frame l) = None ->
  lf_at (lc_frame l) = Exec (site_label site) (Call CVoid (Global free_name) [Arg P src] :: site_rest site) (site_jump site) ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
  fragment result a c ge (layout_of md) (SelectOutsideCall.after_import (OutsideStep:=OutsideStep)
    (allow_locals:=true) (result:=result) w md os a ge c parent rc dest 0 resume l site out exit pc) [SelectImport.fast_line] pc l v ->
  fragment result a c ge (layout_of md) (LibraryRegistered.after_import (extra:=extra) (allow_locals:=true) (result:=result)
    L OutsideStep w md os a ge c parent rc dest 0 resume l site out exit pc) [SelectImport.fast_line] pc l v.
Proof.
  intros dest Free Find Global Doom At Before Run.
  eapply conclude; [exact Run|]. intros dst mid u (-> & -> & Jump). split; [reflexivity|]. split; [reflexivity|].
  eapply conclude; [exact Jump|]. intros dst mid u' (-> & -> & Ret). split; [reflexivity|]. split; [reflexivity|].
  eapply conclude; [exact Ret|]. intros dst mid t (-> & -> & Back). split; [reflexivity|]. split; [reflexivity|].
  destruct Back as (_ & _ & m & Keep & st & Step & Rest).
  split; [reflexivity|]. split; [reflexivity|]. exists m. split.
  - exact (advance w L ge (layout_of md) _ l _ _ src _ _ Free Find Global Doom At Before Step).
  - split; [exact Keep|]. exists st. now split.
Qed.
End PrivateRoots.

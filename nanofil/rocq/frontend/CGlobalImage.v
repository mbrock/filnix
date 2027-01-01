(** A linker can combine files that the C compiler built with different
    options. Each file supplies its own final IR and AMD64 listing.
    The linker chooses where the files go and which definition answers
    each request for a symbol. *)
From Stdlib Require Import List ZArith.
From Backend Require Import Asm Amd64Compiled Amd64AuditCompiler Amd64AuditOptimized.
From Backend Require CertifiedImage CertifiedShared Checks Compile Encode GetterSource GetterPromotion
  Gimso ImageBuild ImageEnvironment ImageLines ImageResume Joint JointStructure Ownership Regs
  SelectCrossEdge SelectGetterLink SelectValidated.
From Frontend Require Import CAudit CGlobalHandoff.
From Frontend Require CGlobalInput.
Local Open Scope Z_scope.

(** We ask only for the results of ordinary compilation and encoding.
    A file need not carry a certificate or a proof about its names. *)
Definition compiled_by mode md listing :=
  exists opts levels c23 file input opt src ps os pad obj,
    prepare_chars opts levels c23 file input = InputIR opt src /\
    allocate_ir opt mode src = Compile.Pieces ps /\
    force_pieces ps = Some os /\ listing = output_lines os /\
    Encode.encode_lines pad listing = inl obj /\
    (if opt then checked_final else final_module) mode src = Some md.

Definition compiled md listing := exists mode, compiled_by mode md listing.

(** The driver returns pieces of assembly. Its success also identifies
    the validated module that the linker needs for replay. *)
Lemma allocated opt mode src ps : allocate_ir opt mode src = Compile.Pieces ps ->
  exists md, (if opt then checked_final else final_module) mode src = Some md /\
    Gimso.validated md /\ ps = Regs.module_code_allocated md.
Proof. destruct opt; [apply checked_allocated_valid|apply allocated_valid]. Qed.

(** The compiler's choice of passes determines which global operands
    can reach a copy. In both cases the final module uses string names
    for the definitions and for the addresses that its functions copy. *)
Lemma file_facts md listing : compiled md listing ->
  Gimso.validated md /\ GetterSource.result SelectGetterLink.string_name md /\
  (exists os, force_pieces (Regs.module_code_allocated md) = Some os /\ listing = output_lines os) /\
  (exists pad obj, Encode.encode_lines pad listing = inl obj).
Proof.
  intros (mode & opts & levels & c23 & file & input & opt & src & ps & os & pad & obj &
    Ready & Ordinary & Built & Same & Enc & Final).
  unfold prepare_chars,prepare_tokens in Ready. destruct (CLex.lex_chars file input); try discriminate.
  destruct (CParse.c_parse _) as [items|]; [|discriminate].
  destruct (chosen _ _ _ _ _ Ready) as [Keys Program].
  pose proof (CGlobalInput.input opt _ Keys Program) as Names.
  destruct (allocated _ _ _ _ Ordinary) as (m & E & V & ->). rewrite Final in E. injection E as <-.
  split; [exact V|]. split.
  - destruct opt; [exact (GetterSource.checked _ _ _ _ Names Final)|exact (GetterPromotion.final _ _ _ _ Names Final)].
  - split; [now exists os|now exists pad,obj].
Qed.

(** Both default pipelines retain the reads that register allocation
    expects. The linker can therefore reproduce the AMD64 listing
    before it knows which files will supply the imported functions. *)
Theorem replay opts levels c23 file input opt src mode ps os pad obj :
  prepare_chars opts levels c23 file input = InputIR opt src ->
  allocate_ir opt mode src = Compile.Pieces ps -> force_pieces ps = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj ->
  mode <> Checks.CMGuard -> mode <> Checks.CMHoist ->
  exists md, (if opt then checked_final else final_module) mode src = Some md /\
    ImageBuild.replay md (output_lines os) = true.
Proof.
  intros Ready Ordinary Built Enc Guard Hoist.
  destruct (allocated _ _ _ _ Ordinary) as (md & Final & V & ->). exists md. split; [exact Final|].
  unfold prepare_chars,prepare_tokens in Ready. destruct (CLex.lex_chars file input); try discriminate.
  destruct (CParse.c_parse _) as [items|]; [|discriminate].
  pose proof (CGlobalInput.unstaged _ (proj2 (chosen _ _ _ _ _ Ready))) as Clean.
  destruct (GetterPromotion.before_optimization opt mode _ _ Clean Final) as (initial & U & ->).
  exact (CertifiedImage.pipeline _ _ _ _ _ U Guard Hoist V Built Enc).
Qed.

(** Each file may choose its own check optimizations. Outside guard
    insertion and limit hoisting, the first image check asks only
    about the layout and the symbol table. The linker checks the
    bodies and their calls separately. *)
Theorem placement table base source listing points count :
  (forall i, (i < count)%nat -> exists mode, compiled_by mode (source i) (listing i) /\
    mode <> Checks.CMGuard /\ mode <> Checks.CMHoist) ->
  (ImageBuild.check table base source listing points count = true <->
   0 <= base < 2^48 /\ forall i, (i < count)%nat ->
     ImageLines.checked (listing i) (points i) = true /\
     (forall n s, nth_error (listing i) n = Some (Label (LSym s)) ->
       ImageEnvironment.symbol table i s = Some (base + ImageLines.offset (points i) n)) /\
     exists env, ImageEnvironment.candidate table ImageBuild.inert i (source i) = Some env).
Proof.
  intro Files. apply CertifiedImage.placement. intros i I.
  destruct (Files i I) as (mode & File & Guard & Hoist).
  destruct File as (opts & levels & c23 & file & input & opt & src & ps & os & pad & obj &
    Ready & Ordinary & Built & Same & Enc & Final).
  rewrite Same in Enc |- *.
  destruct (replay _ _ _ _ _ _ _ _ _ _ _ _ Ready Ordinary Built Enc Guard Hoist) as (md & E & Replay).
  rewrite Final in E. now injection E as <-.
Qed.

(** The linker supplies byte offsets. The compiler can choose the
    line to resume at each offset. With those choices, certification
    and the first image check leave only the body checks, the layout
    and the symbol table. Later checks still have to justify calls. *)
Theorem ordinary_image table base source listing offsets count :
  (forall i, (i < count)%nat -> compiled (source i) (listing i)) ->
  (ImageBuild.check table base source listing (fun i => ImageResume.points (listing i) (offsets i)) count = true /\
    (forall i, (i < count)%nat -> CertifiedShared.checked (source i) = Some (listing i)) <->
   0 <= base < 2^48 /\ forall i, (i < count)%nat ->
     ImageResume.fits (listing i) (offsets i) /\
     (forall n s, nth_error (listing i) n = Some (Label (LSym s)) ->
       ImageEnvironment.symbol table i s = Some (base + ImageLines.offset (offsets i) n)) /\
     (exists env, ImageEnvironment.candidate table ImageBuild.inert i (source i) = Some env) /\
     SelectValidated.bodies false false (source i)).
Proof.
  intro Files. rewrite ImageResume.complete.
  exact (CertifiedImage.ordinary_image _ _ _ _ _ _ (fun i I => file_facts _ _ (Files i I))).
Qed.

(** A program that uses the linked calling conventions may fail the
    standalone check. The layout and table still suffice to place it
    when its functions pass the body rules for linked calls. *)
Theorem linked_placement table base source listing points count :
  (forall i, (i < count)%nat -> compiled (source i) (listing i) /\
    SelectValidated.bodies true true (source i) /\
    exists env, ImageEnvironment.candidate table ImageBuild.inert i (source i) = Some env) ->
  (ImageBuild.check table base source listing points count = true <->
   0 <= base < 2^48 /\ forall i, (i < count)%nat ->
     ImageLines.checked (listing i) (points i) = true /\
     forall n s, nth_error (listing i) n = Some (Label (LSym s)) ->
       ImageEnvironment.symbol table i s = Some (base + ImageLines.offset (points i) n)).
Proof.
  intro Files.
  assert (Replay : forall i, (i < count)%nat -> ImageBuild.replay (source i) (listing i) = true).
  { intros i I. destruct (Files i I) as (C & Body & [ge rt] & Table).
    destruct (file_facts _ _ C) as (V & Names & (os & Built & Same) & pad & obj & Enc).
    rewrite Same in Enc |- *. exact (CertifiedImage.reproduce true true _ _ _ _ V Built Enc Names Table Body). }
  rewrite (CertifiedImage.placement _ _ _ _ _ _ Replay). split; intros [Base All]; split; [exact Base| |exact Base|].
  - intros i I. destruct (All i I) as (Lines & Labels & _). now split.
  - intros i I. destruct (All i I) as [Lines Labels]. exact (conj Lines (conj Labels (proj2 (proj2 (Files i I))))).
Qed.

(** The linker can route a call to a function in another file. We
    therefore use the rules for linked calls here, without requiring
    each file to pass the standalone checker. The same table that
    placed the code supplies all the evidence about global names. *)
Theorem linked_selection table base source listing points count
    (Placed : ImageBuild.check table base source listing points count = true)
    choose helpers imports units view providers locate relocate library provide marks dyn local :
  let raw := ImageBuild.files table base source listing points count Placed choose helpers imports in
  (forall i, (i < count)%nat -> compiled (source i) (listing i)) ->
  (Joint.checked_with raw units view providers locate relocate library provide marks dyn local = true <->
    forall i, let md := SelectCrossEdge.program (raw i) in
      SelectValidated.bodies true true md /\ JointStructure.variadic_locals md /\
      forall os, force_pieces (Regs.module_code_allocated md) = Some os ->
        JointStructure.bindings raw units view providers locate relocate library provide marks dyn local i os).
Proof.
  intros raw Files. unfold Joint.checked_with. rewrite forallb_forall.
  assert (File : forall i os, let md := SelectCrossEdge.program (raw i) in
    force_pieces (Regs.module_code_allocated md) = Some os ->
    (Joint.file_check_with raw units view providers locate relocate library provide marks dyn local i = true <->
      SelectValidated.bodies true true md /\ JointStructure.variadic_locals md /\
      JointStructure.bindings raw units view providers locate relocate library provide marks dyn local i os)).
  { intros i os md Built.
    destruct (file_facts _ _ (Files _ (proj2_sig (Fin.to_nat i))))
      as (V & Names & (out & Run & Same) & pad & obj & Enc).
    change (force_pieces (Regs.module_code_allocated md) = Some out) in Run.
    rewrite Built in Run. injection Run as <-.
    pose proof (ImageBuild.row_ok _ _ _ _ _ _ Placed i) as Row.
    unfold ImageBuild.check_file in Row. apply Bool.andb_true_iff in Row as [_ Table].
    destruct (ImageEnvironment.candidate _ _ _ _) as [[ge rt]|] eqn:E in Table; [|discriminate].
    exact (JointStructure.file_selection raw units view providers locate relocate library provide marks dyn local
      i os V Names Built Same Enc E). }
  split.
  - intros All i. specialize (All i (Ownership.full _ i)).
    destruct (file_facts _ _ (Files _ (proj2_sig (Fin.to_nat i)))) as (_ & _ & (os & Built & _) & _).
    destruct (proj1 (File i os Built) All) as (Body & Locals & _).
    split; [exact Body|]. split; [exact Locals|].
    intros out Run. exact (proj2 (proj2 (proj1 (File i out Run) All))).
  - intros All i _. destruct (All i) as (Body & Locals & Bind).
    destruct (file_facts _ _ (Files _ (proj2_sig (Fin.to_nat i)))) as (_ & _ & (os & Built & _) & _).
    exact (proj2 (File i os Built) (conj Body (conj Locals (Bind os Built)))).
Qed.

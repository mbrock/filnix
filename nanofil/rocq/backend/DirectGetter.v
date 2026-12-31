(** A [[getter]] call can return the address of data or a function.
    A local label lets us follow the emitted instructions. For a library
    import we check that no compiled file supplies that label and that
    the runtime and IR agree on the pointer. When another file supplies
    the address, we follow the call into that file and check the pointer
    that the getter returns. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64AuditDecode Amd64Checks Amd64Labels Located Gimso SelectTerms
  SelectCrossEdge FunctionImage ImageViews SelectRep SelectDriver SelectInv SelectRouting
  SelectGetterForm SelectGetterRun.
From Backend Require Ownership ImageGet ImagePolicy SelectRuntime SelectFamilies SelectRun DirectPolicy DirectProvider ImageGetterRow LinkedIR.
Import ListNotations.
Local Open Scope string_scope.

Definition agrees w ge n :=
  match SelectRuntime.function_lower w n, SelectRuntime.imported_data w n, Term.lookup n (ge_globals ge) with
  | Some b,None,Some (mkPtr x (Fn f)) => SelectRuntime.imported w n && Z.eqb b x && name_eqb n f
  | None,Some (g,flag),Some p => let b := SelectRuntime.payload_base g in
      Z.eqb b (ptr_addr p) && cap_eqb (object_cap (global_id b) flag) (ptr_cap p)
  | _,_,_ => false end.

Definition absent listing n := match label_pc listing (getter_symbol (name_text n)) with
  | None => true | Some _ => false end.

Definition accepts (provide : name -> bool) os md x := fam_get md x && ImageGet.visible (output_lines os) &&
  match external_name x with Some n => imported_ok md n && provide n | None => true end.

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable i : id.
Variable D : SelectRuntime.footprint.
Let A := files i.
Let md := program A.
Let ge := env A.
Let w := active_world V i D.

Definition library n := agrees (at_file V i) ge n &&
  forallb (fun j => absent (code (files j)) n) (Ownership.enumerate count).

(** The linker can only send this call to a library or to a file that
    defines the requested label. The scan rules out the second case,
    even if two IR names have the same assembly spelling. *)
Lemma outside n u : image_linked files locate units relocate -> services_at files locate V i ->
  library n = true -> In (ins0 "call" [plt (getter_symbol (name_text n))]) (code A) ->
  ImagePolicy.leaves files locate relocate i (ins0 "call" [plt (getter_symbol (name_text n))]) u = false.
Proof.
  intros Linked Services Check At. unfold library in Check. apply andb_true_iff in Check as [_ All].
  set (s := getter_symbol (name_text n)) in *.
  assert (Missing : forall j, label_pc (code (files j)) s = None).
  { intros j. pose proof (proj1 (forallb_forall _ _) All j (Ownership.full _ j)) as H.
    unfold absent in H. fold s in H. now destruct (label_pc _ _). }
  destruct (Services _ s At (Missing i) eq_refl) as [Away|(j & q & k & Eq & (_ & Label & _) & _)].
  2: { rewrite <- Eq,Missing in Label. discriminate. }
  destruct (proj1 Linked i s) as [(j & q & (_ & _ & [a [_ [_ Label]]] & _) & _)|[[_ Link]|(x & a & key & (_ & _ & Label) & _)]].
  1,3: rewrite Missing in Label; discriminate.
  unfold ImagePolicy.leaves,foreign,destination,file_decode,outside_call,local_call.
  cbn [helper_form ins0 plt]. rewrite Missing. cbn [extra_decode helper_form ins0 plt].
  destruct (reporter_reason s); [|destruct (String.eqb s "_setjmp")]; cbn [option_map].
  3: destruct (audit_decode (ins0 "call" [plt s])); cbn [option_map].
  all: rewrite Link; destruct (symbol_address (rt (files i)) s) as [x|]; [|reflexivity].
  all: unfold FunctionImage.lookup; rewrite (Away x eq_refl); destruct (line_at (addr (files i)) x); [|reflexivity].
  all: destruct (Fin.eq_dec i i); [reflexivity|contradiction].
Qed.

Definition provided n := library n || (agrees (at_file V i) ge n && DirectProvider.check files locate relocate V i n).
Definition supply c (provide : name -> bool) := forall n, provide n = true ->
  library n = true \/ (agrees (at_file V i) ge n = true /\ DirectProvider.check files locate relocate V i n = true /\
    DirectProvider.contract files locate relocate V i D c).

Theorem run {E : OpenIR.effect} {result : FileCall.exit_contract} L provide os (a : addresses (rt A) (output_lines os))
    (mode : routing a) c x l pc u : image_linked files locate units relocate -> services_at files locate V i ->
  validated md -> force_pieces (Regs.module_code_allocated md) = Some os -> code A = output_lines os ->
  unique_labels (output_lines os) = true -> environment_of md (rt A) ge -> SelectRuntime.honest w (rt A) ->
  SelectRuntime.ready w md c -> policy_of mode = DirectPolicy.policy files locate units relocate V L i D ->
  supply c provide -> accepts provide os md x = true -> site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
  inv_by w md os a ge true mode c l pc u ->
  run_by mode (OutsideStep:=E) FileCall.owned result ge (layout_of md) (cuts os md)
    (region_post (lc_mem l) (rep os md (inv_by w md os a ge true mode))) c false l pc u.
Proof.
  intros Linked Services Valid Built Code Unique Env Honest Ready Policy Supply Test Site Cut Reach Inv.
  unfold accepts in Test. rewrite !andb_true_iff in Test. destruct Test as [[Get Visible] Remote].
  refine (getter_run_by w md os a ge mode Honest Valid Built Unique Env
    (fun y Y => SelectFamilies.origin_address md os a Built y "c" Y (or_introl eq_refl)) _ c x _ l pc u Get Site Cut Reach Inv).
  - intros n dst remote t Label Bound. unfold stays. rewrite Policy. rewrite <- Code in Label,Bound,Visible.
    exact (ImageGet.here files locate units relocate i n dst remote t Visible Linked Label Bound).
  - intros n Name Copy. rewrite Name in Remote. apply andb_true_iff in Remote as [Import Bind].
    specialize (Supply n Bind). split; [congruence|]. intros _.
    assert (Function : forall base, SelectRuntime.function_lower w n = Some base -> Term.lookup n (ge_globals ge) = Some (mkPtr base (Fn n))).
    { intros b Row. assert (Agree : agrees (at_file V i) ge n = true).
      { destruct Supply as [Lib|[Agree _]]; [now apply andb_true_iff in Lib as [Lib _]|exact Agree]. }
      unfold agrees in Agree.
      change (SelectRuntime.function_lower (at_file V i) n = Some b) in Row. rewrite Row in Agree.
      destruct (SelectRuntime.imported_data _ _); [discriminate|].
      destruct (Term.lookup _ _) as [[v cap]|]; [|discriminate]. destruct cap; try discriminate.
      rewrite !andb_true_iff,Z.eqb_eq in Agree. destruct Agree as [[_ ->] NameEq].
      apply term_eqb_eq in NameEq. now subst. }
    split; [exact Function|]. intros p v state K ro arr s line At Size Leaves Range Align Limit Low Sep Access State Roots Keep.
    rewrite Policy in Leaves |- *. cbn [DirectPolicy.policy SelectRun.leaves] in Leaves.
    rewrite <- Code in At,Size. destruct Supply as [Lib|(_ & Check & Contract)].
    { unfold line in Leaves. rewrite (outside n v Linked Services Lib (nth_error_In _ _ At)) in Leaves. discriminate. }
    destruct (imported_copy md os n Valid Built Import) as [Kind Missing]. specialize (Kind Copy).
    rewrite <- Code in Missing. unfold ImagePolicy.leaves in Leaves.
    destruct (foreign files locate relocate i line v) as [[j q]|] eqn:Hit.
    2: { unfold outside_call in Leaves. cbn [line helper_form ins0 plt] in Leaves. unfold A in Missing. rewrite Missing in Leaves. discriminate. }
    destruct (DirectProvider.resolved files locate relocate V i D n v j q Check Env Honest Kind Hit)
      as (Route & _ & _ & _ & Binding).
    assert (Receive : (exists b, function_binding files w i j n b) \/
      exists g flag, data_binding files w i j n g /\ SelectRuntime.imported_data w n = Some (g,flag) /\
        (SelectHelper.miss v g -> no_relocations files j n flag)).
    { destruct Binding as [Fn|(g & flag & Data & Row & Plain)]; [now left|]. right. exists g,flag. auto. }
    destruct (ImageGetterRow.receive files units relocate V i D c state v K ro arr n j
      Receive
      (fun _ => Function) Honest Ready (conj Range (conj Align (conj Limit (conj Low (conj Sep Access))))) State Roots Keep)
      as (accept & Request & Resume).
    exists accept. split; [|exact Resume]. eapply DirectPolicy.getter with (j:=j) (q:=q) (n:=n).
    split; [exact Check|]. split; [exact Kind|]. split; [exact Hit|]. split; [exact Route|].
    split; [split; [exact Size|split; [lia|apply Access; now left]]|].
    split; [exact Align|]. split; [exact Limit|]. split; [rewrite Limit; unfold stack_slack; lia|].
    split; [exact (proj2 Range)|]. split; [eexists; exact (SelectRetained.history_at _ _ _ _ _ _ _ _ State)|now split].
Qed.
End Image.

(** A caller can use a library contract only after ruling out a
    definition in another file. We inspect the whole image, including
    files that the caller's entry cannot reach by a direct call. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Plan Layout Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64File SelectDriver SelectRuntime SelectImport SelectCrossEdge SelectCrossLinks FunctionImage.
From Backend Require SelectFamilies SelectInvoke SelectOutsideForm LinkedIR ImagePush ImagePolicy.
From Backend Require Import Amd64Word Amd64Machine Amd64Step Amd64AuditDecode.
Import ListNotations.

Fixpoint every {k} : (Fin.t k -> bool) -> bool :=
  match k with
  | O => fun _ => true
  | S m => fun test => test Fin.F1 && @every m (fun j => test (Fin.FS j))
  end.

Lemma every_at {k} (test : Fin.t k -> bool) : every test = true -> forall j, test j = true.
Proof.
  induction k as [|k IH].
  - intros _ j. inversion j.
  - cbn [every]. intros H j. apply andb_true_iff in H as [First Rest].
    refine (Fin.caseS' j (fun i => test i = true) First _). exact (IH _ Rest).
Qed.

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable i : id.
Let A := files i.

(** A definition or alias in the IR can lead to compiled code. The
    global symbol in the listing decides whether the caller enters
    its own [[thunk]]. We check both names independently. *)
Definition absent n sig j :=
  match find_alias n (program (files j)) with None => true | _ => false end &&
  negb (existsb (fun it => match it with IFunc f => term_eqb (fn_name f) n | _ => false end)
    (program (files j))) &&
  negb (existsb (fun l => match l with
    | Dir (DGlobl (LSym s)) => String.eqb s (SelectOutsideForm.target n sig)
    | _ => false end) (code (files j))).

Definition external_fast w n sig :=
  match fast_object w n, symbol_address (rt A) (getter_symbol (name_text n)) with
  | Some (tag,dest), Some g =>
      match locate dest,locate g with
      | None,None => Z.eqb tag sig && every (absent n sig)
      | _,_ => false end
  | _,_ => false end.

Definition local_entry (relocate : id -> string -> option Z) name :=
  match label_pc (code A) name, relocate i name with
  | Some p, Some x => Z.eqb x (address_of (addr A) p)
  | _,_ => false end.

Definition fast_library relocate w x := match SelectDriver.action x with
  | Instruction _ _ _ op => match SelectInvoke.decode_named (SelectFamilies.unmark op) with
    | Some (_,_,TEntry n (SigNumber sig),_) =>
        external_fast w n sig && local_entry relocate (SelectOutsideForm.target n sig)
    | _ => false end
  | _ => false end.

Lemma routes w n sig units : external_fast w n sig = true ->
  (exists dest, fast_object w n = Some (sig,dest) /\ locate dest = None) /\
  (exists g, symbol_address (rt A) (getter_symbol (name_text n)) = Some g /\ locate g = None) /\
  (forall j q, ~ overrides files units i (SelectOutsideForm.target n sig) j q) /\
  forall j site, site_name site = n -> ~ defines (files j) site.
Proof.
  unfold external_fast. destruct (fast_object _ _) as [[tag dest]|]; try discriminate.
  destruct (symbol_address _ _) as [g|]; try discriminate.
  destruct (locate dest) eqn:Dest; try discriminate. destruct (locate g) eqn:Get; try discriminate.
  rewrite andb_true_iff,Z.eqb_eq. intros [-> All]. split; [exists dest; auto|]. split; [exists g; auto|]. split.
  - intros j q (_ & _ & _ & Public & _).
    pose proof (every_at _ All j) as H. apply andb_true_iff in H as [_ H].
    apply negb_true_iff in H. apply Bool.not_true_iff_false in H. apply H.
    apply existsb_exists. eexists. split; [exact Public|apply String.eqb_refl].
  - intros j site Name (f & Member & Fn).
    pose proof (every_at _ All j) as H. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ H].
    apply negb_true_iff in H. apply Bool.not_true_iff_false in H. apply H.
    apply existsb_exists. eexists. split; [exact Member|]. cbn. now rewrite Fn,Name,term_eqb_refl.
Qed.

(** A single library call needs no promises about the other rows.
    We hide those rows before applying the file's import proof. *)
Definition only n : imports := fun k => if term_eqb k n then table A k else None.

Lemma answers units relocate V L D c n :
  links_at files locate units relocate V L i -> entry files locate relocate (ImageViews.active_world V i D) i c ->
  (forall j site, site_name site = n -> ~ defines (files j) site) ->
  open_imports (LinkedIR.E_link L) (ImageViews.active_world V i D) (rt A) (addr A) (env A) (only n) (program A) c.
Proof.
  intros Links Start Absent site b xs m p u F thread R [[Row Rest] Offer] k inner Registered.
  unfold only in Row. destruct (term_eqb (site_name site) n) eqn:Name; [|discriminate].
  apply term_eqb_eq in Name.
  destruct (Links D c Start) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Calls).
  destruct (Calls site b xs m p u F thread R (conj (conj (conj Row Rest) Offer) Registered))
    as [(j & q & _ & _ & _ & Defined & _)|(_ & _ & _ & Answer)].
  - exact (False_rect _ (Absent j site Name Defined)).
  - exact Answer.
Qed.

Lemma fast_here relocate u addr : word_at u (get_reg S64 RSI u) = addr -> locate addr = None ->
  ImagePolicy.leaves files locate relocate i fast_line u = false.
Proof.
  intros Word Out. unfold ImagePolicy.leaves. destruct (foreign _ _ _ _ _ _) as [[j q]|] eqn:Away; [|reflexivity].
  pose proof (ImagePush.indirect files locate relocate i u j q Away). congruence.
Qed.

Lemma getter_here units relocate n g u : image_linked files locate units relocate ->
  label_pc (code A) (getter_symbol (name_text n)) = None ->
  symbol_address (rt A) (getter_symbol (name_text n)) = Some g -> locate g = None ->
  ImagePolicy.leaves files locate relocate i (ins0 "call" [plt (getter_symbol (name_text n))]) u = false.
Proof.
  intros Linked Miss Symbol Out. set (s := getter_symbol (name_text n)) in *.
  destruct (proj1 Linked i s) as [(j & q & (_ & _ & [a [_ [_ Label]]] & _) & _)|[[_ Link]|(x & a & key & (_ & _ & Label) & _)]].
  3: { unfold A in Miss. congruence. }
  { unfold A in Miss. congruence. }
  unfold ImagePolicy.leaves,foreign,destination,file_decode,outside_call. fold A.
  cbn [helper_form ins0 plt]. rewrite Miss.
  change (local_call (code A) (ins0 "call" [plt s]) = None) in Miss. rewrite Miss.
  cbn [extra_decode helper_form ins0 plt].
  destruct (reporter_reason s); [|destruct (String.eqb s "_setjmp"%string)]; cbn [option_map].
  3: destruct (audit_decode (ins0 "call" [plt s])); cbn [option_map].
  all: unfold A in Symbol; rewrite Link,Symbol; unfold lookup; rewrite Out; destruct (line_at _ _); [|reflexivity].
  all: destruct (Fin.eq_dec i i); [reflexivity|contradiction].
Qed.

(** A folded weak thunk still has a line in the caller's listing.
    The image looks there first, even if another file shares the
    same machine address. *)
Lemma direct_here units relocate s p u : image_linked files locate units relocate ->
  (forall j q, ~ overrides files units i s j q) -> (forall x, ~ bound_outside files locate units relocate i s x) ->
  label_pc (code A) s = Some p ->
  (p < List.length (code A))%nat ->
  ImagePolicy.leaves files locate relocate i (ins0 "call" [sym s]) u = false.
Proof.
  intros Linked No Local Label Bound. destruct (proj1 Linked i s) as [(j & q & Over & _)|[[_ Link]|[x Outside]]].
  3: { contradiction (Local x Outside). }
  { exact (False_rect _ (No j q Over)). }
  pose proof (@Amd64File.linked _ _ (addr A) s p Label) as Address.
  destruct (Amd64File.covers _ _ (addr A) p Bound) as (dst & Line & _).
  unfold ImagePolicy.leaves,foreign,destination,file_decode,local_call,outside_call. cbn [helper_form ins0 sym plt].
  unfold A in Label,Address,Line. rewrite Label,Link,Address,Z.eqb_refl. unfold lookup. rewrite Line.
  destruct (Fin.eq_dec i i); [reflexivity|contradiction].
Qed.

End Image.

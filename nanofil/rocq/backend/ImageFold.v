(** Two files can share a [[thunk]] when both emit the same body and
    resolve its operands alike. We compare both copies with the plan
    from the file that the address lookup chooses as the owner. *)
From Stdlib Require Import List String Ascii Bool ZArith Lia.
From Stdlib Require Fin.
From Backend Require Import Asm Layout Amd64ProcedureLoop Amd64File ImageLines SelectCrossEdge FunctionImage.
From Backend Require EmitThunk Plan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition lit_dec (a b : lit) : {a=b}+{a<>b}.
Proof. decide equality; auto using Z.eq_dec, string_dec. Defined.
Definition expr_dec (a b : expr) : {a=b}+{a<>b}.
Proof. decide equality; apply lit_dec. Defined.
Definition op_dec (a b : Asm.operand) : {a=b}+{a<>b}.
Proof. decide equality; auto using expr_dec, lit_dec, Z.eq_dec, string_dec. Defined.
Definition dir_dec (a b : directive) : {a=b}+{a<>b}.
Proof.
  decide equality; try apply lit_dec; try apply expr_dec; try (apply list_eq_dec; auto using lit_dec, ascii_dec).
  decide equality; decide equality; apply lit_dec.
Defined.
Definition line_dec (a b : line) : {a=b}+{a<>b}.
Proof. decide equality; auto using dir_dec, lit_dec, string_dec; try (apply list_eq_dec; apply op_dec); decide equality; apply string_dec. Defined.
Definition equal xs ys := if list_eq_dec line_dec xs ys then true else false.
Definition ident t := entry_symbol (Plan.th_sig t) (name_text (Plan.th_name t)).
Section Check.
Variable count : nat.
Variable listing : nat -> list line.
Variable points : nat -> ImageLines.rows.
Variable plan : nat -> string -> option Plan.thunk.
Variable outside_call : nat -> nat -> string -> bool.

(** The entry follows six lines, including the label. We compare the
    directives too, so an ordinary function cannot pass as a weak thunk. *)
Definition label_at ls s p := match label_pc ls s with Some q => Nat.eqb q p | _ => false end.
Definition copy i a s ls :=
  label_at (listing i) s a && Nat.eqb (a-6+6) a &&
  equal (firstn (List.length ls) (skipn (a-6) (listing i))) ls.
Definition no_global s i := forallb (fun l => match l with
  | Dir (DGlobl (LSym n)) => negb (String.eqb n s) | _ => true end) (listing i).
Definition agrees i j o := match o with
  | OSym (ELit (LSym s)) => match label_pc (listing i) s, label_pc (listing j) s with
    | Some p, Some q => Z.eqb (offset (points i) p) (offset (points j) q)
    | _,_ => false end
  | OPlt (LSym s) | OGotpcrel (LSym s) => outside_call i j s
  | OReg _ | OImm (ELit (LInt _)) | OMem (LInt _) _ | OInd (OMem (LInt _) _) => true
  | _ => false end.
Definition spelled l := match l with Ins "call" None [OSym _] => false | _ => true end.
Definition operands i j l := match l with Ins _ _ args => forallb (agrees i j) args | _ => true end.
Definition check_pair row := let '(i,a,j,b,n,s) := row in
  match plan j s with
  | None => false
  | Some t => let ls := EmitThunk.thunk_lines t in let body := firstn n (skipn 6 ls) in
    negb (Nat.eqb i j) && String.eqb (ident t) s && label_at ls s 6 &&
    existsb (fun l => if line_dec l (Dir (DHidden (LSym s))) then true else false) ls &&
    existsb (fun l => if line_dec l (Dir (DWeak (LSym s))) then true else false) ls &&
    Nat.eqb (List.length body) n && equal (skipn 6 ls) (body ++ [Dir (DSize (LSym s))]) &&
    copy i a s ls && copy j b s ls && forallb (no_global s) (seq 0 count) &&
    forallb (fun k => Z.eqb (offset (points i) (a+k)) (offset (points j) (b+k))) (seq 0 n) &&
    forallb spelled body && forallb (operands i j) body
  end.

Lemma eq_lines xs ys : equal xs ys = true -> xs = ys.
Proof. unfold equal. destruct (list_eq_dec _ _ _); congruence. Qed.
Lemma member ls x : existsb (fun l => if line_dec l x then true else false) ls = true -> In x ls.
Proof. rewrite existsb_exists. intros (l & Hit & E). destruct (line_dec l x); congruence. Qed.
Lemma labeled ls s p : label_at ls s p = true -> label_pc ls s = Some p.
Proof. unfold label_at. destruct (label_pc ls s); [rewrite Nat.eqb_eq; congruence|discriminate]. Qed.
Lemma full_copy ls a s i : label_pc ls s = Some 6 -> copy i a s ls = true ->
  exists pre post, listing i = (pre ++ ls ++ post)%list /\ a = List.length pre + 6 /\ label_pc (listing i) s = Some a.
Proof.
  intro Entry. unfold copy. rewrite !andb_true_iff, Nat.eqb_eq. intros [[Lab Start] Eq].
  apply eq_lines in Eq. apply labeled in Lab.
  exists (firstn (a-6) (listing i)), (skipn (List.length ls) (skipn (a-6) (listing i))).
  split.
  - pose proof (firstn_skipn (List.length ls) (skipn (a-6) (listing i))) as E.
    rewrite Eq in E. rewrite E. symmetry. apply firstn_skipn.
  - split; [|exact Lab]. rewrite length_firstn. pose proof (f_equal (@List.length _) Eq) as Len.
    rewrite length_firstn, length_skipn in Len.
    destruct ls; [discriminate|]. cbn [List.length] in Len. lia.
Qed.

Lemma original l s : spelled l = true -> helper_form l = ins0 "call" [plt s] -> l = ins0 "call" [plt s].
Proof.
  intro Good. unfold helper_form. destruct l as [| |op suf args|]; try discriminate.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
    try discriminate; auto.
Qed.

Section Placement.
Variable files : Fin.t count -> file.
Variable locate : Z -> option (Fin.t count * nat).
Variable units : Fin.t count -> nat.
Variable reloc : Fin.t count -> string -> option Z.
Variable base : Z.
Let idx (i : Fin.t count) := proj1_sig (Fin.to_nat i).
Hypothesis Code : forall i, code (files i) = listing (idx i).
Hypothesis Address : forall i p, address_of (addr (files i)) p = (base + ImageLines.offset (points (idx i)) p)%Z.
Hypothesis outside_ok : forall i j s, outside_call (idx i) (idx j) s = true ->
  same_operand files locate reloc i j (OPlt (LSym s)).

Lemma operand_ok i j o : agrees (idx i) (idx j) o = true -> same_operand files locate reloc i j o.
Proof.
  destruct o; try discriminate; try exact (fun _ => I).
  all: try (destruct o; try discriminate).
  all: try match goal with x : expr |- _ => destruct x; try discriminate end.
  all: try match goal with x : lit |- _ => destruct x; try discriminate end.
  all: try exact (fun _ => I); try apply outside_ok.
  cbn [agrees same_operand].
  destruct (label_pc (listing (idx i)) s) as [p|] eqn:A; [|discriminate].
  destruct (label_pc (listing (idx j)) s) as [q|] eqn:B; [|discriminate].
  rewrite Z.eqb_eq. intro E. exists p,q. split; [now rewrite Code|].
  split; [now rewrite Code|]. rewrite !Address,E. reflexivity.
Qed.
(** The lookup must choose the same copy for every landing in the body.
    Labels that the local lookup skips impose no extra destination. *)
Lemma shared i a j b n name : units i = units j -> check_pair (idx i,a,idx j,b,n,name) = true ->
  (forall k, k < n -> let x := address_of (addr (files i)) (a+k) in
    line_at (addr (files i)) x = Some (a+k) -> locate x = Some (j,b+k)) ->
  forall d, d < n -> folded files locate units reloc i (a+d) j (b+d).
Proof.
  intros Unit V Canon d D.
  unfold check_pair in V. destruct (plan (idx j) name) as [t|]; [|discriminate].
  set (ls := EmitThunk.thunk_lines t) in *.
  set (body := firstn n (skipn 6 ls)) in *.
  apply andb_true_iff in V as [V Args]. apply andb_true_iff in V as [V Calls].
  apply andb_true_iff in V as [V Off]. apply andb_true_iff in V as [V Global].
  apply andb_true_iff in V as [V B]. apply andb_true_iff in V as [V A].
  apply andb_true_iff in V as [V End]. apply andb_true_iff in V as [V Len].
  apply andb_true_iff in V as [V Weak]. apply andb_true_iff in V as [V Hidden].
  apply andb_true_iff in V as [V Entry]. apply andb_true_iff in V as [Ne Name].
  apply negb_true_iff, Nat.eqb_neq in Ne. apply String.eqb_eq in Name. apply Nat.eqb_eq in Len.
  apply labeled in Entry. apply member in Hidden. apply member in Weak. apply eq_lines in End.
  exists name,a,b,body,d. split; [congruence|]. split; [apply Unit|]. split.
  - intros k r (_ & _ & _ & G & _). rewrite Code in G.
    apply forallb_forall with (x:=idx k) in Global;
      [|apply in_seq; split; [apply Nat.le_0_l|exact (proj2_sig (Fin.to_nat k))]].
    unfold no_global in Global. apply forallb_forall with (x:=Dir (DGlobl (LSym name))) in Global; [|exact G].
    cbn beta iota in Global. rewrite String.eqb_refl in Global. discriminate.
  - split; [|split].
    + destruct (full_copy _ _ _ _ Entry A) as (pre & post & C & P & E).
      exists t,pre,post,6. rewrite Code. repeat split; try assumption. symmetry. exact Name.
    + destruct (full_copy _ _ _ _ Entry B) as (pre & post & C & P & E).
      exists t,pre,post,6. rewrite Code. repeat split; try assumption. symmetry. exact Name.
    + split; [reflexivity|]. split; [reflexivity|]. split; [now rewrite Len|]. split.
      * intros k K. rewrite Len in K. split; [|apply Canon; exact K].
        apply forallb_forall with (x:=k) in Off; [|apply in_seq; lia].
        apply Z.eqb_eq in Off. rewrite !Address,Off. reflexivity.
      * split.
        -- intros l s M. apply forallb_forall with (x:=l) in Calls; [|exact M].
           now apply original.
        -- intros op suf args M. apply forallb_forall with (x:=Ins op suf args) in Args; [|exact M].
           cbn [operands] in Args. apply Forall_forall. intros o O. apply operand_ok.
           now apply forallb_forall with (x:=o) in Args.
Qed.
End Placement.
End Check.

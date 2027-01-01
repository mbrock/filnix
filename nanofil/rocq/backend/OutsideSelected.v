(** Startup enumerates the requested items before it decides which ones
    to admit. A service can offer evidence at a requested instruction
    without changing that decision. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values.
From Backend Require Import Asm Regs Amd64Compiled Amd64File SelectCrossEdge ImageViews
  SelectDriver SelectImport FunctionImage OutsideDispatch.
From Backend Require ImageBuild ImageEnvironment ImageFold NextChoice DirectManifest
  JointFamilies IndirectStartup Indirect Sites SelectFamilies OutsideEntry.

Section Startup.
Context {count:nat} (raw:Fin.t count -> file) (locate:Z -> option (Fin.t count * nat))
  (V : @views count) (names:list (name * Fin.t count)) (T:ImageEnvironment.table)
  (abort:Indirect.decoder) (shared:Z -> option string) (request:JointFamilies.test count).
Let files := NextChoice.image raw (DirectManifest.owner names) V.
Let calls := IndirectStartup.selected raw V names request.

(** A selected pair omits its listing. Recover it from the same module
    that startup compiled rather than accepting a listing from the helper. *)
Lemma selected i item : In (i,item) calls <-> exists os,
  force_pieces (module_code_allocated (program (raw i))) = Some os /\
  In item (items (program (raw i))) /\ request i os item = true.
Proof.
  unfold calls,IndirectStartup.selected. rewrite in_flat_map. split.
  - intros (j & _ & Member). cbv beta zeta in Member.
    change (In (i,item) (match force_pieces (module_code_allocated (program (raw j))) with
      | Some os => map (fun x => (j,x)) (filter (request j os) (items (program (raw j))))
      | None => nil end)) in Member.
    destruct (force_pieces _) as [os|] eqn:Build; [|contradiction].
    apply in_map_iff in Member as (x & Eq & Hit). injection Eq as -> ->.
    exists os. split; [exact Build|now apply filter_In].
  - intros (os & Build & Member & On). exists i. split; [apply Ownership.full|].
    cbv beta zeta. change (force_pieces (module_code_allocated (program (files i))) = Some os) in Build.
    unfold files in Build. rewrite Build. apply in_map_iff. exists item. split; [reflexivity|now apply filter_In].
Qed.

(** The item and the loaded listing must contain the same call. Use the
    existing return check at its offset to identify the continuation. *)
Definition window i os item := match checked_pc (raw i) os item with
  | Some q => let off := (q - start os item)%nat in
    match nth_error (emitted item) off with
    | Some l => if ImageFold.line_dec l fast_line then
      Nat.leb (start os item) q && Sites.returns raw V names locate i os item off else false
    | None => false end
  | None => false end.

Lemma saved i os item q : checked_pc (raw i) os item = Some q -> window i os item = true ->
  unique_line files locate i (S q).
Proof.
  intro At. unfold window. rewrite At. cbv zeta. unfold Sites.returns.
  destruct (nth_error _ _) as [l|]; [|discriminate].
  destruct (ImageFold.line_dec l fast_line); [|discriminate].
  rewrite andb_true_iff,Nat.leb_le. intros [Bound Ok].
  replace (start os item + (q - start os item))%nat with q in Ok by lia.
  now apply NextChoice.single.
Qed.

Definition permissions extra := forall i item, In (i,item) calls ->
  match force_pieces (module_code_allocated (program (raw i))) with
  | Some os => SelectFamilies.fam_dynamic_for true (program (raw i)) item = true /\
      window i os item = true /\ grant (extra:=extra) raw locate V names abort shared i T os item /\
      Indirect.clear raw V names i item
  | None => False end.

Theorem consume extra i os item : permissions extra ->
  force_pieces (module_code_allocated (program (raw i))) = Some os ->
  In item (items (program (raw i))) -> request i os item = true ->
  SelectFamilies.fam_dynamic_for true (program (raw i)) item = true /\
  (exists q, checked_pc (raw i) os item = Some q /\ unique_line files locate i (S q)) /\
  grant (extra:=extra) raw locate V names abort shared i T os item /\ Indirect.clear raw V names i item.
Proof.
  intros Permit Build Member On. specialize (Permit i item (proj2 (selected i item)
    (ex_intro _ os (conj Build (conj Member On))))). rewrite Build in Permit.
  destruct Permit as (Family & Pass & Rest). split; [exact Family|]. split; [|exact Rest].
  destruct (checked_pc _ _ _) as [q|] eqn:At.
  - exists q. split; [reflexivity|exact (saved _ _ _ _ At Pass)].
  - unfold window in Pass. rewrite At in Pass. discriminate.
Qed.
End Startup.

(** Each accepting file must choose the key in the common map. Other
    addresses may have different local bindings in different files. *)
Lemma chosen T base src ls points count ok choose runtime V names locate shared i x key :
  let raw := ImageBuild.files T base src ls points count ok choose runtime (fun _ _ => None) in
  let files := NextChoice.image raw (DirectManifest.owner names) V in
  OutsideEntry.restrict files locate shared i x = Some key -> shared x = Some key /\ choose i x = Some key.
Proof.
  intros raw files At. destruct (OutsideEntry.coherent _ _ _ _ _ _ At) as (Key & _ & _ & _ & Ext & _).
  split; [exact Key|]. change (ImageBuild.helper T ls count choose i x = Some key) in Ext.
  unfold ImageBuild.helper in Ext. destruct (choose i x) as [k|]; [|discriminate].
  destruct (ImageEnvironment.symbol _ _ _); [|discriminate].
  destruct (Amd64ProcedureLoop.label_pc _ _); [discriminate|].
  destruct (Z.eqb _ _); [exact Ext|discriminate].
Qed.

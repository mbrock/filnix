(** The caller prepares register arguments and a generic packet from the same source values. Both
    representations must preserve the lower bounds that protect pointer arguments. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64File SelectRuntime SelectDriver SelectImport
  SelectCrossEdge ImageViews SelectInv SelectRetained Located Amd64AuditCompiler OpenLocated.
From Backend Require DirectManifest NextChoice Sites Indirect SelectDynamicForm SelectFamilies SelectTyped
  LocatedTyped SelectMixed SelectIndirectWords LinkedIR.
From Backend Require BufferedLet FixedSender RootCallRow CallerInputs.
Local Open Scope Z_scope.
Section Image.
Context {extra:list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (marks:id -> bool) (abort:Indirect.decoder)
  (ptr:id -> list (list (list line)) -> plan_item -> bool).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Import ListNotations.
Lemma dynamic i D os (a:addresses (rt (files i)) (output_lines os)) x ord eb pos op idx out p sig size cells need results s c priv l parent xs how :
  let w := active_world V i D in let A := files i in let md := program A in let ge := env A in
  let args := site_args s in let lf := lc_frame l in let pm := lo_place (layout_of md) (lf_fn lf) in
  let R := fun u lw cap => forall K ro, active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap in
  SelectFamilies.fam_dynamic_for true md x = true -> SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,out,p,sig,args,size,cells,need,results) ->
  In x (items md) -> lf_fn lf = fn x -> program_ok md ge -> FixedSender.ready w md c how ->
  open_reached LinkedIR.E_boundary md ge c l -> indirect_site ge (config_of (layout_of md) l) s ->
  map_option (arg_x ge (view pm (lf_store lf))) args = Some xs ->
  0 <= sig < size_modulus S64 /\ SelectIndirectWords.supported args /\ (List.length args <= 32)%nat /\
  forall u, active_frame w md os a priv parent l u -> exists zs,
    SelectMixed.mixed (context x) parent u (view pm (lf_store lf)) (R u) args xs zs.
Proof.
  intros w A md ge args lf pm R Ok Act Dec X Fn (Valid & Plain & Reads & Env) Ready Path Site Args.
  unfold SelectFamilies.fam_dynamic_for,SelectDynamicForm.admits in Ok. rewrite Act,Dec in Ok.
  destruct (nth_error _ _) as [b|]; [|discriminate]. apply andb_true_iff in Ok as [_ Ok].
  destruct (slot _ _) as [aux|]; [|discriminate]. destruct (Abi.call_signature _ _) as [actual|]; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq,Z.leb_le,Z.ltb_lt in Ok.
  destruct Ok as [[[[[[[[[[[[_ Input] _] _] _] _] Low] High] _] _] _] _] _].
  unfold SelectFamilies.dynamic_packet in Input. rewrite !andb_true_iff,Nat.leb_le in Input.
  destruct Input as [[Len Input] _].
  assert (Kinds : SelectIndirectWords.supported args /\ forallb (SelectFamilies.mixed_argument x) args = true).
  { unfold SelectIndirectWords.supported. rewrite Forall_forall,forallb_forall. rewrite forallb_forall in Input.
    split; intros [k z] Hit; specialize (Input _ Hit); destruct k; try discriminate; simpl; auto. }
  destruct Kinds as [Supported Mixed]. split; [now split|]. split; [exact Supported|]. split; [exact Len|].
  pose proof (BufferedLet.typed w md ge c l how (conj Valid (conj Plain (conj Reads Env))) Ready Path) as Typed.
  intros u State. unfold R,pm,lf in *. destruct l as [[g st locals doom pt] cs m fuel].
  destruct Site as (Doom & q & base & At & _).
  cbn [config_of frame_of c_frame fr_at fr_doomed lc_frame lf_at lf_doomed lf_fn] in Fn,Doom,At. subst g doom pt.
  destruct (RootCallRow.packet_at_call w md os a x c priv parent st locals cs
    (mkBlock (site_label s) [] [] (site_jump s)) [] (RawCall (site_result s) (Tmp q) args) (site_rest s) m fuel u args
    X Typed State Mixed ltac:(intros z InZ; now right) ltac:(intros; assumption)) as (ys & zs & Given).
  pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as Values.
  exists zs. replace xs with ys; [exact Given|]. assert (Some ys = Some xs) by exact (eq_trans (eq_sym Values) Args). congruence.
Qed.
Definition inputs i D os a x ord eb pos op idx out p sig size cells need results s c priv l parent xs how
    (Need:Indirect.requires_roots raw locate V providers extra marks abort ptr) (On:ptr i os x = true) :=
  dynamic i D os a x ord eb pos op idx out p sig size cells need results s c priv l parent xs how
    (CallerInputs.family raw locate V providers marks abort ptr i os x Need On).
End Image.

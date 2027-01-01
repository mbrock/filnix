(** A caller must distinguish a rejected pointer from a function in this file, another file or the library.
    An opaque function has a header, but the caller has no rule for invoking or rejecting it. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Values Memory Semantics.
From Backend Require Import SelectRuntime SelectCrossEdge ImageViews SelectDriver Amd64Step Amd64Word
  Amd64Machine.
From Backend Require DirectManifest NextChoice Sites Inventory ImageRegistry ImageEnvironment
  SelectRejected Indirect SelectDynamicForm SelectImportLane OutsideRow OpenIR Hit ImageRows GenericMiss.
Local Open Scope Z_scope.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable marks : id -> bool.
Variable T : ImageEnvironment.table.
Variable i : id.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let ge := env (files i).
Let names := map ImageEnvironment.key (ImageEnvironment.functions T).
(** The retained lower identifies the object even when the caller has
    changed the pointer's address. Only this lower needs a negative test. *)
Lemma operand D K m ro u lw cap :
  home_lower (active_world V i D) K m ro u lw cap ->
  ~ outside_function (shared_world V) lw -> forall b, cap <> OpaqueFn b.
Proof.
  intros Root Clear b Eq. subst cap.
  destruct Root as [[[_ [E|(d & E & _)]]|(d & obj & _ & _ & _ & E & _)]|
    [(n & E & _)|[(d & E & <- & Row & _)|(k & j & E & _)]]]; try discriminate;
    try solve [destruct (ro d); discriminate].
  exact (Clear Row).
Qed.
Lemma classify os x D K m ro u lw cap addr :
  Indirect.registry raw V providers T ->
  (forall n, function_lower (shared_world V) n = ImageEnvironment.lower T n) ->
  Sites.full raw V providers locate marks T i os x = true ->
  home_lower (active_world V i D) K m ro u lw cap ->
  (cap = OpaqueFn lw /\ outside_function (active_world V i D) lw /\ SelectFootprint.function_header u lw) \/
  (function_check_res ge (mkPtr addr cap) = Some (RTrap NotAFunction) /\
    (forall n, cap = Fn n -> function_pointer ge n = Some (mkPtr lw (Fn n)))) \/
  exists n, cap = Fn n /\ addr = lw /\ In n names /\ function_lower (active_world V i D) n = Some lw /\
    function_pointer ge n = Some (mkPtr lw (Fn n)) /\ function_check_res ge (mkPtr addr cap) = Some ok /\
    ((owner n = Some i /\ exists f, find_fn ge n = Some (Semantics.Defined f)) \/
     (exists j f, i <> j /\ owner n = Some j /\ find_fn ge n = None /\ L ge n = Some (env (files j),f)) \/
     (Inventory.outside T n lw /\ owner n = None /\ find_fn ge n = None /\ L ge n = None)).
Proof.
  intros [Coherent Env] Lower Checked Root. destruct cap as [|b|b|n|ext|kind token|opaque];
    try (right; left; split; [reflexivity|intros; discriminate]).
  2,3: destruct Root as [[[Native _]|(b & obj & _ & _ & _ & Eq & _)]|[(n0 & Eq & _)|[(d & Eq & <- & Row & Header)|(k0 & i0 & Eq & _)]]]; try discriminate;
    try solve [inversion Native as [|key]; subst; destruct (ro key); discriminate | destruct (ro b); discriminate].
  2: { left. auto. }
  right.
  pose proof (SelectRejected.pinned_function _ _ _ _ _ _ _ Root) as Pin.
  assert (Ptr : function_pointer ge n = Some (mkPtr lw (Fn n))).
  { unfold ge,files,owner. rewrite Env,(ImageRegistry.bridge _ _ _ _ Coherent),<- Lower.
    change (function_lower (shared_world V) n = Some lw) in Pin. now rewrite Pin. }
  destruct (Z.eqb_spec lw addr) as [<-|Diff].
  - assert (Good : function_check_res ge (mkPtr lw (Fn n)) = Some ok).
    { unfold function_check_res. cbn [ptr_cap]. rewrite Ptr. cbn [ptr_addr]. now rewrite Z.eqb_refl. }
    destruct (Sites.covered raw V providers locate marks T names i os x Coherent (Env i) Checked lw _ Good)
      as [(name & Eq & InNames & _ & _ & Split)|[Bad _]]; [|discriminate]. injection Eq as <-.
    right. exists n. repeat first [assumption|reflexivity|split].
  - left. split; [|intros t [= <-]; exact Ptr]. unfold function_check_res. cbn [ptr_cap]. rewrite Ptr.
    cbn [ptr_addr]. now rewrite (proj2 (Z.eqb_neq _ _) Diff).
Qed.
Lemma outside {extra} abort x ord eb off op idx out p tag args size cells need results n b D :
  let w := active_world V i D in let sig := OutsideRow.object_tag w n in
  let d := SelectImportLane.binding_of (context x) out in
  Indirect.outside (extra:=extra) raw locate V providers T abort i x ->
  SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,out,p,tag,args,size,cells,need,results) ->
  Inventory.outside T n b ->
  exists g generic key, OutsideRow.row (OpenIR.E_roots extra) files locate i w abort n b g generic key OutsideRow.Adapter sig d args /\
    b+24 <= size_modulus S64 /\ forall u m, represents_memory w u m ->
      accessible S64 (b+16) u = true /\ word_at u (b+16) <> tag /\
      accessible S64 (b+8) u = true /\ word_at u (b+8) = generic.
Proof.
  intros w sig d Service Act Dec Outside. unfold Indirect.outside in Service. rewrite Act,Dec in Service.
  destruct (Service n b Outside) as (g & arm & generic & key & _ & Route & Row).
  change (OutsideRow.route tag sig = Some arm) in Route. unfold OutsideRow.route in Route.
  destruct (tag =? sig) eqn:Eq; [discriminate|]. destruct arm. apply Z.eqb_neq in Eq.
  exists g,generic,key. split; [exact (Row D)|].
  pose proof (Row D) as (_ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & Header).
  split; [exact Bound|]. intros u m Rep.
  destruct (fast_object (active_world V i D) n) as [[actual addr]|] eqn:Fast.
  - destruct Header as (Same & _ & _ & _ & _ & Read).
    destruct (Read u m Rep) as (_ & _ & Access & Word & Check & Tag).
    split; [exact Check|]. split; [rewrite Tag; exact (not_eq_sym Eq)|auto].
  - destruct Header as (Same & (_ & Read) & _).
    destruct (Read u m Rep) as (Check & Tag & Rest). split; [exact Check|]. split; [rewrite Tag,<- Same; exact (not_eq_sym Eq)|exact Rest].
Qed.
Lemma agreement : Hit.agreement files owner V i L.
Proof.
  intros n j f tag entry Owner Miss Find Fast.
  change (find_fn (env (raw i)) n = None) in Miss.
  change (find_fn (env (raw j)) n = Some (Semantics.Defined f)) in Find.
  assert (Route : NextChoice.links raw owner (env (raw i)) n = Some (env (raw j),f)).
  { unfold NextChoice.links. now rewrite Miss,Owner,Find. }
  split; [|exact Route]. change (table (files i) n) with (NextChoice.imports raw owner V i n).
  unfold NextChoice.imports. now rewrite Route,Fast.
Qed.
Lemma complete : (forall n, function_lower (shared_world V) n = ImageEnvironment.lower T n) -> Hit.complete V i names.
Proof.
  intros Lower n b Pin. change (function_lower (shared_world V) n = Some b) in Pin. rewrite Lower in Pin.
  unfold ImageEnvironment.lower in Pin. destruct (ImageEnvironment.named _ _) as [r|] eqn:Row; [|discriminate].
  destruct (ImageRows.named_spec _ _ _ Row) as (_ & Member & Key). apply in_map_iff. now exists r.
Qed.
Lemma excludes os x n t entry u j q :
  (forall a, function_lower (shared_world V) a = ImageEnvironment.lower T a) ->
  Sites.full raw V providers locate marks T i os x = true ->
  function_lower (at_file V i) n = Some (get_reg S64 RSI u) ->
  fast_object (at_file V i) n = Some (t,entry) ->
  GenericMiss.no_named_generic_row files V i u j q.
Proof.
  intros Low Check Pin Fast other b _ Other NoneFound _ _.
  change (function_lower (shared_world V) n = Some (get_reg S64 RSI u)) in Pin.
  change (function_lower (shared_world V) other = Some (get_reg S64 RSI u)) in Other.
  rewrite Low in Pin,Other. unfold ImageEnvironment.lower in Pin,Other.
  destruct (ImageEnvironment.named _ n) as [r|] eqn:R; [|discriminate].
  destruct (ImageEnvironment.named _ other) as [s|] eqn:S; [|discriminate].
  destruct (ImageRows.named_spec _ _ _ R) as (_ & Member & Key).
  destruct (ImageRows.named_spec _ _ _ S) as (_ & Member' & Key').
  apply andb_true_iff in Check as [_ Rows]. apply forallb_forall with (x:=r) in Rows; [|exact Member].
  unfold Sites.distinct in Rows. apply forallb_forall with (x:=s) in Rows; [|exact Member'].
  injection Pin as Pin. injection Other as Other. rewrite Pin,Other,Z.eqb_refl in Rows.
  cbn [negb orb] in Rows. apply term_eqb_eq in Rows. congruence.
Qed.
End Image.

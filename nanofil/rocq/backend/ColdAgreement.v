(** Two callers can reach a table through different [[getter]] calls.
    If they reach the same payload address, the header just before it
    identifies one declaration. Both calls therefore use the same file
    to resolve every pointer in that declaration. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Layout Amd64Flow Amd64File Amd64ProcedureLoop Amd64Compiled Amd64AuditCompiler
  Amd64Labels Gimso SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectWindows.
From Backend Require Abi Regs EmitData ColdGetter ColdProvider ColdScan DirectProvider
  DirectManifest NextChoice Frozen ImageEnvironment ImageBuild Ownership Placement OrdinaryBound.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Locating the header

    The first word of the header gives the address just past the
    payload. Its expression mentions the object's own label, so the
    address map must select the line immediately after that label. *)
Local Definition object n := data_object_symbol (name_text n).
Local Definition export n its := IData n (LRo (TAtom "export")) 8 its.

Local Lemma header md os i n its :
  force_pieces (Regs.module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  nth_error md i = Some (export n its) ->
  exists p, label_pc (output_lines os) (object n) = Some p /\ entry_label (output_lines os) (object n) = true /\
    p < List.length (output_lines os) /\ file_offset os i <= p < file_offset os (S i).
Proof.
  intros Built Unique At.
  assert (Piece : nth_error (Regs.module_code_allocated md) i =
    Some (Regs.item_piece_allocated (Abi.module_symbols md) (export n its))).
  { unfold Regs.module_code_allocated. rewrite nth_error_app1, nth_error_map.
    - now rewrite At.
    - rewrite length_map. apply nth_error_Some. congruence. }
  destruct (Amd64Compiled.piece_at _ _ _ _ Built Piece) as (lines & Eq & Here).
  change (Some [EmitData.data_object n (LRo (TAtom "export")) 8 its] = Some lines) in Eq.
  injection Eq as <-. unfold EmitData.data_object in Here.
  destruct (EmitData.payload_items its 0 []) as [[payload size] rs].
  change (Z.gtb (Z.max 8 sixteen - sixteen) 0) with false in Here.
  cbn [EmitData.linkage_flags app] in Here.
  match type of Here with
  | nth_error _ _ = Some [?a :: ?b :: ?c :: ?l :: ?word :: ?rest] =>
    set (prefix := [a;b;c]); set (first := word) in Here; set (tail := rest) in Here
  end.
  change (nth_error os i = Some [prefix ++ Label (LSym (object n)) :: first :: tail]) in Here.
  destruct (nth_error_split _ _ Here) as (xs & ys & E & Len).
  set (pre := output_lines xs ++ prefix).
  assert (File : output_lines os = pre ++ Label (LSym (object n)) :: first :: (tail ++ output_lines ys)).
  { unfold pre,output_lines. rewrite E,!concat_app. cbn [List.concat]. rewrite !concat_app.
    cbn [List.concat]. now rewrite app_nil_r,<- !app_assoc. }
  exists (S (List.length pre)). split; [exact (label_pc_at _ _ _ _ Unique File)|]. split.
  - apply entry_in with (l:=first); [rewrite File; apply in_or_app; right; right; now left|now left].
  - split; [rewrite File,length_app; cbn [List.length]; lia|].
    unfold file_offset,pre,output_lines. rewrite E,<- Len,!firstn_app,firstn_all.
    rewrite (@firstn_all2 _ (S (List.length xs)) xs) by lia.
    rewrite Nat.sub_diag,Nat.sub_succ_l by lia. rewrite Nat.sub_diag. cbn [firstn].
    rewrite app_nil_r,!concat_app. cbn [List.concat]. rewrite !concat_app. cbn [List.concat].
    rewrite !length_app. cbn [List.length]. lia.
Qed.

Section Scan.
Context {count : nat} (raw : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (units : Fin.t count -> nat) (relocate : Fin.t count -> string -> option Z).
Hypothesis compiled : forall j, compiles_to_amd64 (program (raw j)) (code (raw j)).
Hypothesis placement : placed raw locate units relocate.

(** The linker can select another file's copy of a weak [[thunk]].
    A header lies inside an ordinary data item, before the first thunk,
    so lookup must select the very file and line that define it. *)
Local Lemma position j n its b os k :
  force_pieces (Regs.module_code_allocated (program (raw j))) = Some os ->
  nth_error (program (raw j)) k = Some (export n its) ->
  symbol_address (rt (raw j)) (object n) = Some b ->
  exists p, locate b = Some (j,p) /\ file_offset os k <= p < file_offset os (S k).
Proof.
  intros Built At Addr. destruct (compiled j) as (out & Emit & Code & Unique).
  rewrite Built in Emit. injection Emit as <-. rewrite Code in Unique.
  destruct (header _ _ _ _ _ Built Unique At) as (p & Label & Entry & Bound & Range).
  rewrite <- Code in Label,Entry,Bound.
  rewrite (Amd64File.linked _ _ (addr (raw j)) _ _ Label) in Addr. injection Addr as <-.
  exists p. split; [|exact Range].
  destruct (proj2 placement _ j p (enters_at _ _ _ _ _ Label Bound Entry))
    as [Here|(other & q & _ & name & a & c & body & d & _ & _ & _ & Weak & _ & Offset & _)]; [exact Here|].
  destruct Weak as (t & pre & post & r & Name & _ & _ & _ & _ & _ & Start & _).
  rewrite Code,Name in Start. pose proof (OrdinaryBound.before_thunks _ _ _ _ _ Built Start).
  assert (K : k < List.length (program (raw j))) by (apply nth_error_Some; congruence).
  pose proof (file_mono os _ _ K). lia.
Qed.

Context (V : @views count) (providers : list (name * Fin.t count)) (T : ImageEnvironment.table)
  (data : list Frozen.object) (hs : list Frozen.handle) (s : Frozen.store)
  (frames : list Frozen.frame) (gs : list Frozen.global).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let table := ColdGetter.check files locate relocate V T data hs s frames gs.
Let requests := ColdScan.requests raw locate relocate V providers T data hs s frames gs.

Local Lemma header_address j i n q g a its : table i n = Some (j,q,g,a,its) ->
  symbol_address (rt (raw j)) (object n) = Some (payload_base g - 16)%Z.
Proof.
  unfold table,ColdGetter.check. destruct (relocate _ _) as [x|]; [|discriminate].
  destruct (imported_data _ _) as [[h []]|]; try discriminate.
  destruct (locate x) as [[k r]|]; [|discriminate]. destruct (Fin.eq_dec i k); [discriminate|].
  destruct (_ && _); [|discriminate]. unfold ColdGetter.row. cbv zeta.
  destruct (label_pc _ _); [|discriminate].
  destruct (ColdProvider.replay _ _ _ _ _ _ _ _ _ _) as [[[[md f] t] ys]|]; [|discriminate].
  destruct (_ && _) eqn:Checks; [|discriminate]. intros [= <- <- <- <- <-].
  rewrite !andb_true_iff in Checks.
  assert (Header : DirectProvider.located_at (symbol_address (rt (files k)) (data_object_symbol (name_text n)))
    (payload_base h-16) = true) by tauto.
  change (DirectProvider.located_at (symbol_address (rt (raw k)) (object n)) (payload_base h-16) = true) in Header.
  unfold DirectProvider.located_at in Header.
  destruct (symbol_address (rt (raw k)) (object n)) in Header |- *; [|discriminate].
  apply Z.eqb_eq in Header. now subst.
Qed.

(** ## Comparing requests before the scan

    A call through an alias need not tell us which file owns a table.
    We use the declaration that the provider check actually found.
    The intervals of two different items in its listing cannot overlap. *)
Theorem same_table i n j q g a its i' n' j' q' g' a' its' :
  table i n = Some (j,q,g,a,its) -> table i' n' = Some (j',q',g',a',its') ->
  payload_base g = payload_base g' -> j = j' /\ n = n' /\ its = its'.
Proof.
  intros X Y Same.
  destruct (ColdScan.declared raw locate relocate V providers T data hs s frames gs _ _ _ _ _ _ _ X) as [A _].
  destruct (ColdScan.declared raw locate relocate V providers T data hs s frames gs _ _ _ _ _ _ _ Y) as [B _].
  apply In_nth_error in A as [k A]. apply In_nth_error in B as [l B].
  destruct (compiled j) as (os & Built & _). destruct (compiled j') as (os' & Built' & _).
  destruct (position j n its _ os k Built A (header_address _ _ _ _ _ _ _ X)) as (p & Left & L).
  destruct (position j' n' its' _ os' l Built' B (header_address _ _ _ _ _ _ _ Y)) as (r & Right & R).
  rewrite Same,Right in Left. injection Left as -> ->. rewrite Built in Built'. injection Built' as <-.
  destruct (Nat.lt_trichotomy k l) as [Lt|[->|Gt]].
  - pose proof (file_mono os _ _ Lt). lia.
  - rewrite B in A. injection A as -> ->. auto.
  - pose proof (file_mono os _ _ Gt). lia.
Qed.

Local Lemma requested x : In x requests -> exists i n j q g a its,
  table i n = Some (j,q,g,a,its) /\ x = ColdScan.described raw V providers T j g its.
Proof.
  unfold requests,ColdScan.requests. intro Hit. apply in_flat_map in Hit as (i & _ & Hit).
  apply in_flat_map in Hit as (n & _ & Hit). destruct (ColdScan.calls _ _ _ i n); [|contradiction].
  unfold ColdScan.request in Hit. fold files table in Hit.
  destruct (table i n) as [[[[[j q] g] a] its]|] eqn:Test; [|contradiction].
  destruct Hit as [<-|[]]. exists i,n,j,q,g,a,its. now split.
Qed.

Theorem agreement x y : In x requests -> In y requests -> fst x = fst y -> snd x = snd y.
Proof.
  intros X Y. destruct (requested _ X) as (i & n & j & q & g & a & its & A & ->).
  destruct (requested _ Y) as (k & m & l & r & h & b & ys & B & ->). intro Same.
  destruct (same_table _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B Same) as (-> & _ & ->). reflexivity.
Qed.
End Scan.

(** The loader has enough information as soon as it checks emission
    and placement. It needs no further condition on weak overrides,
    runtime helpers or the contents of the snapshot. *)
Theorem from_build T base src lines points count
    (ok : ImageBuild.check T base src lines points count = true) choose runtime imports
    units reloc pairs V providers data hs s frames gs :
  Placement.check T base src lines points count units reloc pairs = true ->
  let raw := ImageBuild.files T base src lines points count ok choose runtime imports in
  exists rows, ColdScan.inventory raw (Ownership.locate count points base)
    (fun i => reloc (Ownership.number count i)) V providers T data hs s frames gs = Some rows.
Proof.
  intros Placed raw. apply ColdScan.compatible.
  apply (agreement raw _ (fun i => units (Ownership.number count i))).
  - intro i. pose proof (ImageBuild.row_ok _ _ _ _ _ _ ok i) as H.
    unfold ImageBuild.check_file in H. rewrite !andb_true_iff in H.
    destruct H as [[[Replay _] _] _]. exact (proj2 (proj2 (ImageBuild.compiled _ _ Replay))).
  - exact (Placement.placement _ _ _ _ _ _ _ _ _ ok choose runtime imports Placed).
Qed.

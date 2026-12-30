(** Hello calls the [[getter]] for free and the archive implementation of
    atexit at offsets we can check against every compiled file.
    For a required free implementation or an external indirect call not
    covered by the checked offsets, the runtime supplies an entry address
    distinct from every line of every compiled file. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import ExternalMachine.
From Backend Require Import Layout Amd64Word Amd64Machine Amd64Flow Amd64File
  SelectRuntime SelectCrossEdge SelectCrossLinks FunctionImage.
From Backend Require ImageLines ImageEnvironment ImageViews ImageOrigin SelectFree
  SelectLibrary PacketRoot.
Local Open Scope Z_scope.

Section Separation.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : ImageEnvironment.layout.
Variable rows : id -> ImageLines.rows.
Variable checked : list positive.

(** We supply the offsets checked against every listing. An entry at
    any other address needs a separate guarantee from the runtime. *)
Definition unpinned x := forall a, In a checked -> x <> ImageEnvironment.bias L + Z.pos a.
Definition residual x := unpinned x -> forall j,
  ImageLines.lookup (rows j) (x - ImageEnvironment.bias L) = None.

(** The free contract needs the implementation symbol even when we have
    no call state. The instance separately proves that the symbol exists. *)
Definition free_entry i := let A := files i in SelectFree.required (program A) ->
  forall x, symbol_address (rt A) SelectFree.implementation = Some x -> residual x.

(** The two fast paths read the first word of the function object. The
    generic paths read its second word and require an external getter.
    Neither path can answer for a function defined by a compiled file. *)
Definition library_entries i := forall D origin,
  let A := files i in let w := ImageViews.active_world V i D in
  FunctionImage.entry files locate relocate w i origin ->
  forall site b xs m p u F thread D',
  (forall j, ~ defines (files j) site) ->
  (((SelectCrossEdge.ask w A origin site b xs m p u F thread D' \/
     (PacketRoot.adapter origin = true /\ ImageOrigin.ask w A origin site b xs m p u F thread D')) ->
    residual (word_at u (get_reg S64 RSI u))) /\
   ((SelectLibrary.generic_ask w (program A) (addr A) (table A) origin site b xs m p u F thread D' \/
     (PacketRoot.adapter origin = true /\
      ImageOrigin.generic_ask w (program A) (addr A) (table A) origin site b xs m p u F thread D')) ->
    (forall x, symbol_address (rt A) (getter_symbol (name_text (site_name site))) = Some x ->
      locate x = None) -> residual (SelectLibrary.target u))).

(** The proof for Hello must place the actual listings and check every
    offset against each file's table. It must also match the direct calls
    to the destinations that the linker chose for them. *)
Variable units : id -> nat.
Hypothesis Placed : placed files locate units relocate.
Hypothesis Lines : forall j x, line_at (addr (files j)) x =
  ImageLines.lookup (rows j) (x - ImageEnvironment.bias L).
Hypothesis Checked : forall j a, In a checked -> ImageLines.lookup (rows j) (Z.pos a) = None.

(** If the image contained the entry, its file would have a line there.
    The offset check rules this out for known targets. The runtime
    guarantee rules it out for the rest. *)
Lemma library_miss x : residual x -> locate x = None.
Proof.
  intros Rest. destruct (locate x) as [[j q]|] eqn:Hit; [|reflexivity].
  pose proof (proj1 Placed _ _ _ Hit) as Here. rewrite Lines in Here.
  assert (Unpinned : unpinned x).
  { intros a InList ->.
    replace (ImageEnvironment.bias L + Z.pos a - ImageEnvironment.bias L) with (Z.pos a) in Here by lia.
    rewrite (Checked j a InList) in Here. discriminate. }
  rewrite (Rest Unpinned j) in Here. discriminate.
Qed.
End Separation.

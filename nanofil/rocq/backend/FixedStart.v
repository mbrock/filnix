(** The public [[fast-generic-convention|adapter]] can call the private
    body once it has installed the packet. The body receives the same
    heap and arguments. Its physical caller is the adapter, so a normal
    return must run the adapter's epilogue. *)
From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64File Amd64AuditCompiler Amd64AuditWorld Amd64AuditInterface Amd64ProcedureLoop
  Amd64StaticUsesLines Amd64Compiled Gimso SelectRep SelectTerms SelectRuntime SelectStack SelectDriver
  SelectCrossEdge FunctionImage BufferedOrigin Amd64Labels.
From Backend Require BufferEntry FixedTransfer FixedInstalled FixedLanding FixedWindow FixedInside FixedOlder
  FixedPrivate FixedResume FixedAnchor FixedSender SelectScope SelectMapBounds SelectRoots SelectReturn
  SelectGenericRead SelectGenericEntry SelectGenericLines BufferBody FixedActivation.
Local Open Scope Z_scope.

(** The prologue must keep the same retained set that justified the
    packet reads. A second proof that the public call is ready could
    choose a different set and lose the caller's registration. *)
Definition strong_type := forall w md os rt (a : addresses rt (output_lines os)) ge table family c how,
  let A := File md (output_lines os) rt a ge table in
  let s := call_machine c in let f := call_function c in let ps := fn_params f in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  built A -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  all_in_family family md = true -> honest w rt ->
  FixedActivation.target w A c -> BufferedOrigin.fixed_ready w md c how ->
  exists site xs words K ro tag need ws res q,
    BufferEntry.cells w (with_arguments c xs) K ro site (call_arguments c) words /\
    (match how with ordinary => True | packet ys raw => ys = call_arguments c /\ raw = xs end) /\
    Abi.public_object f = Some (FastAndGeneric tag need ws res) /\
    label_pc (output_lines os) (call_label c) = Some q /\
    let resume := (q + List.length (SelectGenericLines.prologue (call_label c) need ws pop))%nat in
    forall h zs t,
      SelectGenericRead.receipt (home_lower w K (call_memory c) ro s) ps (call_arguments c) zs t ->
      SelectGenericRead.installed (SelectGenericEntry.ready_bank c s need h) t pop ->
      let u := push_address t (address_of a resume) in
      let b := mkFunctionCall (impl_symbol tag (name_text (fn_name f))) f (call_arguments c) (call_memory c) u in
      SelectRuntime.ready w md b /\ FixedAnchor.anchor w md os a how c b u /\
      mapped u = mapped s /\ private_change s s u /\ public_packet w b K ro /\
      private_heap s K (call_memory c) ro (arrays_of s) s /\ caller_roots w K s (call_memory c) /\
      cache_state w K (call_memory c) ro s /\ shadow_rules w s K (call_memory c) (arrays_of s) s /\
      protected_apart w s K (call_memory c) (arrays_of s) s /\ BufferBody.registration (registered_frame w) w c K ro.

Theorem strong : strong_type.
Proof.
  intros w md os rt a ge table family c how A s f ps pop (Valid & _) Built Unique All _
    (_ & q & At & (_ & Fast) & pl & Plan & rc & Ctx & _) Ready.
  change (validated md) in Valid. change (label_pc (output_lines os) (call_label c) = Some q) in At.
  change (Abi.lower_function (Abi.module_symbols md) f = Some pl) in Plan.
  change (allocated_context (Abi.module_symbols md) f pl = Some rc) in Ctx.
  pose proof Ready as (_ & site & xs & (Member & Fixed & Public & Body & Stable & _ & _ & _ & _ &
    words & K & ro & fr & Cells & _ & _ & Private & _ & Roots & Cache & Rules & Apart & Reg) & Tie).
  fold f in Member,Fixed,Public. fold s in Private,Roots,Cache,Rules,Apart.
  destruct (Fast Fixed) as (tag & need & ws & res & target & Object & _).
  exists site,xs,words,K,ro,tag,need,ws,res,q. split; [exact Cells|]. split; [exact Tie|].
  split; [exact Object|]. split; [exact At|]. intros resume h zs t Read Installed u b.
  pose proof Cells as (Check & _ & _ & _ & _ & _ & Canon).
  cbn [with_arguments call_function] in Check,Canon. fold f in Check,Canon.
  unfold BufferEntry.check in Check. repeat rewrite andb_true_iff in Check. destruct Check as [[_ Kind] _].
  assert (Plain : setjmp_func f = false).
  { destruct (In_nth_error _ _ Member) as [i Index]. rewrite <- SelectScope.all_functions in All.
    destruct (SelectScope.selected_piece _ _ _ _ _ All Index eq_refl) as (lines & Piece & _).
    cbn [items_of] in Piece. now destruct (setjmp_func f). }
  destruct (FixedLanding.interface_at _ _ _ _ _ _ _ _ Plan Ctx Plain Kind Object) as (Interface & Label & Depth).
  destruct (FixedInstalled.installed w md c how need h t (address_of a resume) (call_label b) K ro zs pl rc
    Valid Ready Plan Ctx Read Installed) as (SP & TLS & Lim & Low & Extent & _ & Meta & Packet).
  fold s u f pop in SP,TLS,Lim,Low,Extent,Meta.
  change (public_packet w b K ro) in Packet.
  destruct (FixedWindow.window w md c how need h t (address_of a resume) Ready Installed SP Low)
    as (Map & Below & Align & Outside & Top & PC & Save & Thread & Keep & Return).
  fold s u in Map,Below,Align,Outside,Top,PC,Save,Thread,Keep,Return.
  assert (Above : forall x, stack s <= x -> bytes u x = bytes s x) by (intros; apply Outside; auto).
  assert (Change : private_change s s u) by (intros x X; split; [apply Outside; lia|now rewrite Map]).
  assert (Borrow : borrowed c b) by (apply (FixedWindow.loan c (call_label b) u SP); lia).
  destruct (FixedInside.heap w md c u K ro Body Stable Private Cache Rules Apart Map Change Meta) as [State Free].
  pose proof (FixedInside.enter w md c b K ro Body eq_refl Low Align Map Borrow Lim TLS Below Top State Free
    (FixedInside.classes f _ _ _ Canon (proj1 Read)) Packet) as Entry.
  split; [|split; [|exact (conj Map (conj Change (conj Packet (conj Private (conj Roots
    (conj Cache (conj Rules (conj Apart Reg))))))))]].
  - refine (FixedPrivate.ready w md c how b K ro _ Valid Ready eq_refl eq_refl Interface (eq_sym Label) _
      Entry Below Map Above Top Change Private Roots Apart Reg).
    rewrite Depth. change (8 <= SelectRep.depth rc + 8 + 16 <= stack u + 16).
    destruct (SelectMapBounds.row_bounds _ _ _ _ Valid Member Plan Ctx) as [Range _].
    destruct (SelectRoots.root_prefix _ _ _ Plan) as (pre & post & _ & Count & _).
    rewrite <- Count,Zlength_correct in Range. lia.
  - destruct (FixedResume.return_pc md os a family f _ tag need ws res q Built Unique All Member Kind Object Public At)
      as (Lookup & Exit & Inside). fold pop resume in Lookup,Exit,Inside.
    assert (Addr : SelectReturn.caller_pc u = address_of a resume).
    { rewrite PC. apply wrap_small,address_word. exact (proj1 (Amd64File.located _ _ a _ _ Lookup)). }
    split.
    + split; [exact Ready|]. split.
      * exists tag,need,ws,res,resume. exact (conj Object (conj eq_refl (conj Addr (conj Lookup (conj Exit Inside))))).
      * split; [exact Save|]. split; [exact Thread|]. split; [exact Keep|]. split; [exact Return|].
        split; [intros x _; exact (f_equal (fun g => g x) Map)|].
        split; [exact (FixedOlder.survives w c u K _ Roots Map Above)|]. split; [exact Meta|].
        exact (FixedResume.linked w c u K _ Roots Top TLS Below Map Meta Above).
    + exact (conj SP (conj Low (conj TLS (conj Lim (conj Top (conj Borrow (fun _ _ => eq_refl))))))).
Qed.

Theorem transfer : FixedTransfer.transfer.
Proof.
  intros w md os rt a ge table family c how A s f ps pop Good Built Unique All Honest Target Ready.
  destruct (strong w md os rt a ge table family c how Good Built Unique All Honest Target Ready)
    as (site & xs & words & K & ro & tag & need & ws & res & q & Cells & Tie & Object & At & Run).
  exists site,xs,words,K,ro,tag,need,ws,res,q. split; [exact Cells|]. split; [exact Tie|].
  split; [exact Object|]. split; [exact At|]. intros resume h zs t Read Installed.
  destruct (Run h zs t Read Installed) as (Entry & Anchor & _). exact (conj Entry Anchor).
Qed.

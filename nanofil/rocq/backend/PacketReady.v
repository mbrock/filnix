(** The child receives its arguments in a buffer. Its stack holds a
    return address but no incoming argument slots. We carry the caller's
    memory and stack bounds across the push. *)
From Stdlib Require Import List Bool ZArith String Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectCrossEdge FunctionImage ImageViews SelectImport ImageExtended SelectCrossEntry.
From Backend Require Joint PacketManifest DirectManifest Ownership NextChoice LibraryOffer PacketRoot BufferedOrigin
  JointValues DirectEntry DirectInventory ViewTransport ImageOrigin OriginAdmission Amd64ByteOpenLookup PacketTransfer
  StackWindow SelectCrossProtect DirectGrants.
From Backend Require FixedActivation PacketStatic.
Local Open Scope Z_scope.

(** The two descriptions of the caller lend the same bytes. *)
Lemma ordinary w md rt code (a : addresses rt code) table c site b xs m p u F thread d :
  BufferedOrigin.fixed_buffer c = false ->
  BufferedOrigin.generic_ask w md a table c BufferedOrigin.ordinary site b xs m p u F thread d ->
  ImageOrigin.generic_ask w md a table c site b xs m p u F thread d.
Proof.
  intros Plain Ask. assert (Same : BufferedOrigin.lent c = ImageOrigin.lent c).
  { unfold BufferedOrigin.lent,BufferedOrigin.buffered,ImageOrigin.lent.
    destruct (PacketRoot.adapter c) eqn:E.
    - cbn [orb]. unfold SelectRep.lent,PacketRoot.lent,PacketRoot.stack_end. rewrite E. reflexivity.
    - pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [(_ & Ready & _) _] & _).
      cbn [BufferedOrigin.source] in Ready. rewrite Plain,E in Ready.
      rewrite (ready_agreement _ _ _ Ready),E. reflexivity. }
  unfold BufferedOrigin.generic_ask,BufferedOrigin.generic,BufferedOrigin.provenance in Ask.
  unfold BufferedOrigin.source in Ask. rewrite Plain,Same in Ask. exact Ask.
Qed.

From Backend Require JointFamilies.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable mark : id -> bool.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Hypothesis Pass : JointFamilies.checked_calls arms raw locate units relocate V providers library provide mark.
Hypothesis Scan : PacketManifest.providers_ok raw units V providers locate relocate = true.
Hypothesis Built : forall i, built (files i).
Hypothesis Load : Joint.PacketLoad raw V providers locate relocate.
Hypothesis Laws : forall i, view_laws files V i.
Hypothesis Check : forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true.

(** The loader supplies the adapter link. The inventory and the
    caller's account supply the live data that the adapter can read. *)
Lemma receive i j D c site b xs m p u F thread d q r :
  let A := files i in let B := files j in let w := active_world V i D in let t := active_world V j d in
  let child := invoke b xs m u (address_of (addr A) (S p)) in
  BufferedOrigin.fixed_buffer c = false -> honest w (rt A) -> DirectInventory.anchor w first c -> DirectGrants.frame first (call_machine c) ->
  PacketRoot.stack_space w c ->
  BufferedOrigin.generic_ask w (program A) (addr A) (table A) c BufferedOrigin.ordinary site b xs m p u F thread d ->
  getter_route files locate i j r (site_name site) -> defines_packet B site -> generic_route L A B site b q ->
  entry_account files V L first j child BufferedOrigin.ordinary ->
  FixedActivation.entry t B child BufferedOrigin.ordinary /\ DirectInventory.anchor t first child /\
  DirectGrants.frame first (call_machine child) /\ PacketRoot.stack_space t (BufferedOrigin.lender child) /\
  StackWindow.within (BufferedOrigin.lender first) (BufferedOrigin.lender child) /\ FunctionImage.adapter_link t B (call_function child).
Proof.
  intros A B w t child Plain Honest [Limit Keep] Frame Space Ask Get Def Route [[Room Globals] _].
  pose proof (ordinary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain Ask) as Send.
  pose proof Send as (_ & Miss & Member & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [(_ & Ready & Base & _ & Less & _) _] & Enter & _).
  destruct (PacketStatic.recover raw locate units relocate V providers library provide mark Pass Scan Built Load
    i j r site b q Miss Member Get Route) as (sig & _ & _ & Shape & _ & Adapter).
  unfold NextChoice.shape,NextChoice.allowed in Shape. rewrite !andb_true_iff in Shape.
  destruct Shape as [[[[[[_ _] Pre] Cap] _] _] _].
  pose proof Route as (_ & _ & Find & Symbol & _). pose proof Def as (g & InG & N & Var & _).
  pose proof (Built j) as (Valid & _ & _ & Env).
  pose proof (Amd64ByteOpenLookup.valid_member_direct _ _ Valid InG) as Direct.
  unfold find_fn in Find. unfold B in Find. rewrite (proj1 (environment_base _ _ _ Env)),<- N,Direct in Find. injection Find as ->.
  assert (Ad : PacketRoot.adapter child = true).
  { unfold PacketRoot.adapter. cbn [child invoke call_function call_label]. now rewrite Var,N,Symbol,String.eqb_refl. }
  fold child in Enter,Less. pose proof Enter as (_ & Low & Align & _ & Lim & TLS & _ & State & _).
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta. rewrite Base in Meta,Lim,TLS.
  assert (Transfer : forall a, metadata t a -> metadata w a) by exact (ViewTransport.meta V D j i).
  pose proof (proj1 (forallb_forall _ _) Check j (Ownership.full _ j)) as Inventory.
  pose proof (proj1 (proj1 (andb_true_iff _ _) Inventory)) as Test.
  change (DirectInventory.check t (program B) (call_machine first) = true) in Test.
  assert (Static : generic_static t B c child).
  { split.
    - apply (DirectInventory.static t (program B) first c Test); [split; [exact Limit|intros a H; apply Keep,Transfer,H]|].
      intros o info Listed. unfold ImageOrigin.source in Ready. destruct (PacketRoot.adapter c).
      + destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
          (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & a & p0 & rc & K & ro & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Origins & _).
        apply (proj1 (proj2 Origins)). exact (ViewTransport.origin V D j i _ _ Listed).
      + apply (proj1 (proj2 (initial_origins _ _ _ Ready))). exact (ViewTransport.origin V D j i _ _ Listed).
    - split; [exact (DirectInventory.own t (program B) first Test)|]. split.
      + exact (JointValues.imported_value raw locate units relocate V providers library provide mark first j d child (proj1 Pass) Inventory InG Var Globals).
      + split; [exact (Adapter d)|]. split; [exact (requirements files V j d child (Laws j) InG Room)|].
        split; [exact (DirectInventory.fast t (program B) first Test)|exact (DirectInventory.imports t (program B) first Test)]. }
  split.
  - unfold FixedActivation.entry,BufferedOrigin.source,BufferedOrigin.fixed_buffer. rewrite Ad,Bool.andb_false_r.
    split; [|discriminate]. exact (OriginAdmission.ready V D i j A B c site b xs m p u F thread d L q
      Honest Static (Built j) Def Route N (proj1 (NextChoice.prefix_sound _ _ Pre)) Cap Send).
  - split.
    + split; [now rewrite Lim|]. intros a H. specialize (Keep a (Transfer a H)). specialize (Meta a (Transfer a H)).
      destruct Keep,Meta. split; congruence.
    + split; [exact (DirectGrants.down _ _ _ Frame Lim TLS Low Less Align)|]. split.
      * apply (proj2 (StackWindow.physical_space t child ltac:(unfold BufferedOrigin.fixed_buffer; now rewrite Ad,Bool.andb_false_r))).
        intros v m0 Rep K ro arr Heap Auth x Range. apply (Space v m0 Rep K ro arr Heap Auth x).
        unfold PacketRoot.stack_end in *. rewrite Ad in Range. destruct (PacketRoot.adapter c); lia.
      * split; [|exact (Adapter d)]. unfold BufferedOrigin.lender,BufferedOrigin.buffered. rewrite Ad.
        intros v _ x Range. change (stack (call_machine child)+8 <= x < stack (call_machine child)+8+8*0) in Range. lia.
Qed.
End Image.

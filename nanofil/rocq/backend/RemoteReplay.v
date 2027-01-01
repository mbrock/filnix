(** The private body receives the converted arguments and a pointer
    to the original [[snapshot]]. We keep the public packet frame
    throughout the run so that the two executions agree on the values
    that remain live at a return. *)
From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Machine Walk Single Persistence
  Identity Evidence ExternalMachine.
From Backend Require Import Located LocatedAllocation LocatedLive LocatedNeed Gimso SelectDriver
  SelectLiveness OpenIR OpenLocated SelectVariadicStep SelectSnapshotPacket SelectHomes SelectTerms SelectRep.
From Backend Require SelectInv OpenReplay ConvertedPath MissEntry BufferBody PacketRun SelectNamedTarget
  SelectLocalStart ProviderReceipt PacketFacts.
Import ListNotations.
Local Open Scope Z_scope.

(** Both paths start with the same fuel and the same public [[frame]].
    Checked modules also retain the evidence for earlier checks. *)
Definition replay E md ge c ys l :=
  objects_fit (m_regions (lc_mem l)) /\ freed_empty (m_regions (lc_mem l)) /\
  exists fuel fr st, let lo := layout_of md in let f := call_function c in let m := call_memory c in
    fuel < 0 /\ packet_frame f (ys,call_arguments c) = Some fr /\
    loaded (lo_place lo f) (fr_env fr) st /\ open_lreachable E ge lo (mkLConfig (placed fr st) [] m fuel) l /\
    (checked_module md -> exists state, open_reachable E ge (mkConfig fr [] m fuel) state /\
      invariant needed lo md state l /\ OpenReplay.justified ge md state).

Lemma path E md ge c ys l : replay E md ge c ys l -> ConvertedPath.path E md ge c ys (call_arguments c) l.
Proof.
  intros (_ & _ & fuel & fr & st & Neg & Frame & Load & Run & _).
  exists fuel,fr,st. exact (conj Neg (conj Frame (conj Load Run))).
Qed.

(** An imported call may change memory. It must preserve the identities
    of existing objects and establish the bounds of the next memory. *)
Lemma advance E md ge c ys l next : SelectInv.program_ok md ge -> In (IFunc (call_function c)) md ->
  replay E md ge c ys l -> open_lstep E ge (layout_of md) l next -> persists (lc_mem l) (lc_mem next) ->
  objects_fit (m_regions (lc_mem next)) -> freed_empty (m_regions (lc_mem next)) -> replay E md ge c ys next.
Proof.
  intros (V & Plain & Reads & [G _]) Member (Before & _ & fuel & fr & st & Neg & Frame & Load & Run & Prior) Step Keep Fit Empty.
  split; [exact Fit|]. split; [exact Empty|]. exists fuel,fr,st.
  split; [exact Neg|]. split; [exact Frame|]. split; [exact Load|]. split; [eapply rt_trans; [exact Run|now apply rt_step]|].
  intro Valid. destruct (Prior Valid) as (state & Reach & Link & Facts). subst md.
  destruct (open_simulate _ _ _ _ _ V Plain Reads
    (PacketRun.packet_history _ _ _ _ _ _ _ _ _ V Plain eq_refl Member Frame Reach) Link Step) as (d & Move & New).
  exists d. split; [eapply rt_trans; [exact Reach|now apply rt_step]|]. split; [exact New|].
  assert (A : c_mem state = lc_mem l) by (inversion Link; reflexivity).
  assert (B : c_mem d = lc_mem next) by (inversion New; reflexivity).
  eapply (OpenReplay.justified_step _ _ _ _ _ Valid eq_refl Move); rewrite ?A,?B; assumption.
Qed.

(** The instructions before a return leave the region table intact. *)
Lemma local E md ge c ys results l next : SelectInv.program_ok md ge -> In (IFunc (call_function c)) md ->
  replay E md ge c ys l -> local_path ge (layout_of md) results l next -> replay E md ge c ys next.
Proof.
  intros Program Member Replay Steps. revert Replay.
  induction Steps as [x y (Step & _ & Same & _)|x|x y z _ A _ B]; auto.
  intro Old. refine (advance _ _ _ _ _ _ _ Program Member Old (located_core _ _ _ _ _ Step) (persists_same _ _ Same) _ _);
    rewrite Same; apply Old.
Qed.

(** The copied arguments start a fresh object only for a nonempty
    packet. The original words still determine its size when a named
    argument changes width. *)
Lemma promote E w md ge c K ro site ys words rc first bs fuel init base :
  let g := call_function c in let xs := call_arguments c in let m := call_memory c in
  let l := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None
    (Enter (b_label first) None)) [] (promoted m xs base) fuel in
  SelectInv.program_ok md ge -> MissEntry.entry w md c K ro site ys words rc ->
  variadic_func g = true -> fn_blocks g = first::bs -> fuel < 0 ->
  (xs <> [] -> fresh m (packet_request xs) base) ->
  (xs <> [] -> base + req_extent (packet_request xs) <= 2^48) ->
  Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params (private_body g)) (ys ++ [hidden m xs base]) ->
  loaded (lo_place (layout_of md) g) (bindings (private_body g) (ys ++ [hidden m xs base])) init ->
  replay E md ge c ys l.
Proof.
  intros g xs m l Program ((M & _ & _ & Body & _) & (_ & _ & _ & _ & Data & _) & _ & _ & _ & _ & Sep & _)
    Var Blocks Neg Fresh End Types Load.
  pose proof (proj2 (PacketFacts.described _ _ _ _ _ _ Data)) as Inputs. fold xs in Inputs.
  assert (Words : forallb snapshot_word xs = true).
  { clear -Inputs. induction Inputs as [|k x ks zs [_ Good] _ IH]; [reflexivity|]. destruct x; simpl; tauto. }
  assert (Len : length ys = length (fn_params g)).
  { apply Forall2_length in Types. unfold private_body in Types. cbn [fn_params] in Types.
    unfold Abi.body_params in Types. rewrite Var,!length_app in Types. cbn in Types. lia. }
  rewrite converted_bindings in Load by assumption.
  set (fixed := bindings g ys) in *.
  assert (Absent : lookup va_snapshot fixed = None) by (apply (proj1 (SelectNamedTarget.separate_spec g Sep))).
  set (fr := Semantics.mkFrame g fixed (SelectLocalStart.pending g) None (Snapshot xs (b_label first))).
  assert (Frame : packet_frame g (ys,xs) = Some fr).
  { unfold packet_frame. rewrite Blocks,Var,<- Len,Nat.ltb_irrefl,firstn_all. reflexivity. }
  set (pre := mkLConfig (placed fr init) [] m fuel).
  assert (Loaded : loaded (lo_place (layout_of md) g) fixed init).
  { intros n k x Temp Read. apply (Load n k x Temp). rewrite Single.lookup_put_ne; [exact Read|congruence]. }
  destruct (BufferBody.regions _ _ _ Body) as [Fit Empty]. fold m in Fit,Empty.
  assert (Start : replay E md ge c ys pre).
  { destruct Program as (V & Plain & Reads & Env). split; [exact Fit|]. split; [exact Empty|].
    exists fuel,fr,init. split; [exact Neg|]. split; [exact Frame|]. split; [exact Loaded|]. split; [apply rt_refl|].
    intro Valid. exists (mkConfig fr [] m fuel). split; [apply rt_refl|]. split.
    - exact (LocatedLive.initial needed _ _ g (ys,xs) fr init [] [] m fuel (needed_layout md V Plain Reads) V M Frame Loaded (empty_stack _ _)).
    - split.
      + destruct (call_frame_entry g (ys,xs) _ Frame) as (Fn & _ & lbl & Entry & At). fold g in M. rewrite <- Fn in M,Entry.
        destruct (Single.at_entry ge md fr m lbl Valid M Entry At) as [Shape Scope].
        split; [split; [exact Shape|now right]|constructor].
      + split; [split; [exact (InterpPersistence.I.call_frame_ok _ _ _ _ (ys,xs) _ Valid M Frame)|constructor]|].
        intro Bad. exfalso. apply Bad. reflexivity. }
  assert (Step : lstep ge (layout_of md) pre l) by
    exact (ProviderReceipt.copy_packet md ge [] m fuel g xs first init base fixed Load Words Fresh).
  refine (advance _ _ _ _ _ _ _ Program M Start (located_core _ _ _ _ _ Step) _ _ _).
  all: change (lc_mem l) with (promoted m xs base); change (lc_mem pre) with m;
    destruct xs as [|x xs]; [first [apply persists_refl|exact Fit|exact Empty]|];
    cbn [promoted]; try rewrite snapshot_values_regions.
  1: exact (persists_trans _ _ _ (allocated_persists m (packet_request (x::xs)) base) (persists_same _ _ (snapshot_values_regions _ _ _))).
  all: assert (Size : 0 <= req_extent (packet_request (x::xs))) by
    (cbn [packet_request heap_req req_extent]; apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia).
  all: specialize (End ltac:(discriminate)); destruct (grant_bounds _ _ _ (conj Fit Empty)
    (Fresh ltac:(discriminate)) ltac:(lia) End); assumption.
Qed.

(** The caller sends a 64-bit argument to a named 32-bit helper. The
    helper returns nine without changing memory. Startup can supply its
    contract even though the image checker still refuses the call. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Regs Amd64Word Amd64Machine Amd64Flow Amd64File Amd64Compiled
  SelectTerms SelectRuntime SelectRep SelectDriver SelectCrossEdge SelectImport SelectContext
  ImageViews Located OpenIR OpenLocated OutsideReplay OutsideEvidenceControl.
From Backend Require OutsideStartControl MixedStart IndirectStartup OutsideSelected
  OutsideEvidence OutsideChoice OutsideService OutsideBridge FunctionImage Amd64Procedure SelectReturn Hit
  ImageBuild ImageRows DirectManifest NextChoice Indirect TwoRows PairDeliver PairFiles
  DeliveryDesign FastPair SelectNine MachineReplay SelectFreeLink ServiceLink LinkedIR ServiceBoundary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition room u := let sp := stack (push_address u 0) in
  (tls u =? 128) && (81904 <=? sp) && (sp <? 131400).
Definition helpers := F.E.Helpers (fun name u => if String.eqb name F.service && room u
  then Some (PairFiles.nine u) else None) (fun _ _ => Some Exhausted).
Definition raw := ImageBuild.files F.linked 0 (src collision) (ls collision) F.points 1 F.built
  (fun _ => F.shared) helpers (fun _ _ => None).
Definition history u m := m_regions m = [] /\ forall x, 4080 <= x < 4120 ->
  bytes u x = bytes (initial true) x /\ mapped u x = true.
Definition V := @constant 1 (F.E.view_of F.linked O
  (World (fun _ _ => False) (fun _ _ _ => True) history (fun _ _ => released)
    (fun _ => (0,0)) (fun _ => None) [] 16 (fun _ => None) (fun _ => False)
    (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0))).
Definition files := NextChoice.image raw (DirectManifest.owner []) V.
Definition ge := env (files i).
Definition g := TwoRows.decl true.
Definition out := CResult (TAtom "r") L.
Definition args := [Arg L (Tmp (TAtom "x"))].
Definition site := mkCallSite (TAtom "entry") out (fn_name close) args [] (JRet (Tmp (TAtom "r"))).
Definition input := set_reg S64 R8 FastPair.wide (initial true).
Definition run n := MachineReplay.replay files where_at (fun _ _ => None) n [] i 5 input.

Example machine_return : match run 39,run 40 with
  | Some ([],_,p,u),Some ([],_,q,v) => p = 44%nat /\ q = 45%nat /\
    get_reg S64 RDX u = FastPair.wide /\ get_reg S64 RDX v = 9 /\
    room u = true /\
    indirect_call_conv g out args [WInt FastPair.wide] = Some (Converted [WInt 7] None)
  | _,_ => False end.
Proof. vm_compute. repeat split. Qed.

Lemma below D x : metadata (active_world V i D) x -> x < 81904.
Proof.
  intros [Free|[(o & info & (k & E) & Range)|[(n & b & Row & R)|(b & Bad & _)]]];
    [change (0 <= x < 16) in Free; lia|contradiction| |contradiction].
  change (F.E.lower F.linked n = Some b) in Row. unfold F.E.lower in Row.
  destruct (F.E.named _ _) as [r|] eqn:H; [|discriminate]. apply ImageRows.named_spec in H as (_ & Member & _).
  change (In r [F.E.Row (fn_name close) None [O] (F.E.Function 4096)]) in Member.
  destruct Member as [<-|[]]. injection Row as <-. unfold function_bytes in R. cbn in R. lia.
Qed.

Lemma effect s xs ys m : Hit.good s g -> LocatedMemory.canonical_memory m ->
  indirect_call_conv g (site_result s) (site_args s) xs = Some (Converted ys None) ->
  E_safe ge s xs m (SelectImport.observed (site_result s) (Ret (WInt 9))) m.
Proof.
  intros Good Canon Conv. refine (OutsideBridge.transport [] ge s (OutsideBridge.declared s g) g xs ys m
    (Ret (WInt 9)) m Good eq_refl Conv _).
  exact (SelectNine.effect_nine ge (OutsideBridge.declared s g) ys m Canon eq_refl).
Qed.

Lemma answer D how c l s xs v : Hit.good s g ->
  OutsideService.service (extra:=[]) files where_at i (active_world V i D) F.shared how c l s xs g 135 9487424 F.service 44 v.
Proof.
  intros Good ys C thread R inner Bind Key Lower Mem Site Args Conv Cont Bound Valid Source Line Wire Enter Reg.
  change (call_helper (rt (files i)) F.service v) with (if room v then Some (PairFiles.nine v) else None).
  destruct (room v) eqn:Room; [|exists Exhausted; exact (conj eq_refl Logic.I)].
  unfold room in Room. rewrite !andb_true_iff,Z.eqb_eq,Z.leb_le,Z.ltb_lt in Room.
  destruct Room as [[Tls Low] High].
  pose proof Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canon & _).
  exists (Ret (WInt 9)),(lc_mem l). split; [|exact (effect s xs ys _ Good Canon Conv)].
  refine (DeliveryDesign.receipt (extra:=[]) (active_world V i D) ge (OutsideBridge.declared s g) ys (lc_mem l) C R
    (Binding F.service g ge) _ v _ _ _ _ (SelectNine.effect_nine ge (OutsideBridge.declared s g) ys _ Canon eq_refl)).
  refine (PairDeliver.deliver _ (below D) (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ h => h)
    _ (Binding F.service g ge) ys (lc_mem l) _ v C thread R eq_refl Tls Cont (conj Low High) Valid Enter Reg).
  intros a b m [Empty Hold] Map Bytes. split; [exact Empty|]. split; [exact Empty|].
  intros x Range. rewrite Bytes by lia. rewrite Map. now apply Hold.
Qed.

Lemma good label rest jump : Hit.good (mkCallSite label out (fn_name close) args rest jump) g.
Proof. constructor; vm_compute; try reflexivity; try discriminate; try easy; auto 8. Qed.

Definition pending := MixedStart.pending OutsideStartControl.image OutsideStartControl.choices
  helpers V F.built IndirectStartup.calls.
Definition requests := IndirectStartup.selected raw V [] pending.
Example supplied : MixedStart.offers OutsideStartControl.image OutsideStartControl.choices
    helpers V F.built IndirectStartup.calls TwoRows.abort F.shared [].
Proof.
  change (OutsideSelected.permissions raw where_at V [] F.linked TwoRows.abort F.shared pending []).
  intros j item Member. change (In (j,item) requests) in Member.
  let calls := eval vm_compute in requests in change (In (j,item) calls) in Member.
  destruct Member as [Eq|[]]. injection Eq as <- <-. fold i.
  assert (Build : force_pieces (Regs.module_code_allocated (program (raw i))) = Some listing) by (vm_compute; reflexivity).
  rewrite Build. do 2 (split; [vm_compute; reflexivity|]). split.
  2: { eapply Indirect.clear_empty with (T:=F.linked); [intros b H; exact H|reflexivity]. }
  change (OutsideEvidence.outside (extra:=[]) raw where_at V [] TwoRows.abort F.shared i 44 F.linked 135 out args).
  intros n addr (r & Find & Name & Value & _) Own.
  apply ImageRows.named_spec in Find as (_ & Member & _).
  change (In r [F.E.Row (fn_name close) None [O] (F.E.Function 4096)]) in Member.
  destruct Member as [<-|[]]. subst n. injection Value as <-.
  unfold OutsideEvidence.row,OutsideChoice.choose. rewrite Own.
  exists g,9487424,F.service. intros D [label result target actual rest jump] Name Res Args.
  cbn [site_name site_result site_args] in Name,Res,Args. subst target result actual.
  split; [unfold OutsideChoice.selected; do 3 (split; [vm_compute; reflexivity|]); apply good|].
  intros. apply answer,good.
Qed.

Example refused : IndirectStartup.valid raw V [] where_at (fun _ => false) F.linked IndirectStartup.calls = false.
Proof. vm_compute. reflexivity. Qed.

(** The allocator keeps the wide argument in RBX and puts the reply in
    R10. The named link consumes no event in either semantics. *)
Definition lo := SelectDriver.layout_of FastPair.src.
Definition links := NextChoice.links files (DirectManifest.owner []).
Definition homes : Located.store := fun h => match h with
  | HReg HR12 => CWord (WInt 4096) | HSlot 40 => CCap (Fn (fn_name close))
  | HReg HRbx => CWord (WInt FastPair.wide)
  | HGhost _ false => CWord (WPtr (mkPtr 4096 (Fn (fn_name close)))) | _ => CWord (WInt 0) end.
Definition updated : Located.store := fun h => match h with HReg HR10 => CWord (WInt 9) | _ => homes h end.
Definition here := mkLConfig (mkLFrame FastPair.send homes [] None
  (Exec (site_label site) [RawCall out (Tmp (TAtom "q")) args] (site_jump site))) [] SelectFreeLink.empty (-2).
Definition cfg := config_of lo here.
Definition after := put (TAtom "r") (WInt 9) (fr_env (c_frame cfg)).
Definition next := resume_external cfg site after SelectFreeLink.empty.
Definition back := mkLConfig (placed (c_frame next) updated) [] SelectFreeLink.empty (-2).

Lemma checked : checked_indirect_site ge cfg site.
Proof. split; [reflexivity|]. exists (TAtom "q"),4096. vm_compute. repeat split. Qed.

Lemma write (E:OpenIR.effect) : E ge site [WInt FastPair.wide] SelectFreeLink.empty (Ret (WInt 9)) SelectFreeLink.empty ->
  open_lstep E ge lo here back.
Proof.
  intro Effect. refine (located_import E ge lo here site [WInt FastPair.wide] (Ret (WInt 9))
    SelectFreeLink.empty after homes homes updated _ (or_intror checked) _ Effect _ _ _).
  - intros h H. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intros h H. reflexivity.
  - split.
    + intros n k Listed. vm_compute in Listed. destruct Listed as [Eq|[Eq|[Eq|[Eq|[]]]]];
        injection Eq as <- <-; intros; vm_compute; reflexivity.
    + intros [r| | ] Keep; try reflexivity. destruct r; try reflexivity.
      exfalso. apply (Keep (TAtom "r") L); vm_compute; tauto.
Qed.

Example resumed svc :
  ServiceLink.edge [] svc (ServiceLink.linked [] svc links) ge [] cfg next /\
  open_step (ServiceBoundary.effect [] svc links) ge cfg next /\
  open_step (LinkedIR.E_link_roots [] links) ge cfg next /\
  open_lstep (ServiceBoundary.effect [] svc links) ge lo here back /\
  open_lstep (LinkedIR.E_link_roots [] links) ge lo here back.
Proof.
  assert (Safe : E_safe ge site [WInt FastPair.wide] SelectFreeLink.empty (Ret (WInt 9)) SelectFreeLink.empty).
  { refine (effect site [WInt FastPair.wide] [WInt 7] SelectFreeLink.empty (good _ _ _) _ _);
      [intro; cbn; lia|vm_compute; reflexivity]. }
  assert (Args : map_option (arg_x ge (fr_env (c_frame cfg))) args = Some [WInt FastPair.wide]) by (vm_compute; reflexivity).
  assert (Link : links ge (site_name site) = None) by (vm_compute; reflexivity).
  assert (Result : returned_env out (Ret (WInt 9)) (fr_env (c_frame cfg)) = Some after) by (vm_compute; reflexivity).
  destruct (OutsideService.resume (extra:=[]) svc links ge cfg site _ _ _ after checked Args Link Safe Result)
    as (Edge & New & Old).
  destruct (OutsideService.named (extra:=[]) svc links ge site _ _ _ _ Link Safe) as (_ & [A _] & [B _]).
  exact (conj Edge (conj New (conj Old (conj (write _ A) (write _ B))))).
Qed.

(** The caller also returns nine. Its final instruction returns to the
    saved address, rather than to another line in the loaded file. *)
Example finished : Semantics.step ge next = Done (Ret (WInt 9)) /\
  Semantics.step ge (config_of lo back) = Done (Ret (WInt 9)) /\
  match run 52 with
  | Some ([],j,p,u) => match nth_error (code (files j)) p with
    | Some line => match FunctionImage.step files where_at (fun _ _ => None) j p (fun _ => false) line u with
      | Some (FunctionImage.done (Procedure (Amd64Procedure.Returned x)),t) =>
        x = SelectReturn.caller_pc input /\ get_reg S64 RDX t = 9 /\ get_reg S64 RAX t = 0
      | _ => False end
    | _ => False end
  | _ => False end.
Proof. vm_compute. repeat split. Qed.

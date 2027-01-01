(** The processor can replace a pointer in a register with the integer
    it loads, or it can save the result in a frame slot. The
    collector still needs a frame slot for the pointer's [[lower]].
    If the load computes an address itself, the allocator must omit
    the temporary that would have held that address. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Machine
  Amd64Asm Amd64Flow Amd64File Amd64FlightAdd Amd64RawLoad Amd64AuditEffect Amd64Guarded
  Amd64AllocatedHome Amd64AuditCompiler Located LocatedAllocation SelectDriver SelectAccessSource
  SelectAccessSetup SelectAccessRun SelectAccessPath SelectALU SelectLayout SelectWindows Emit Amd64Survives SelectHalf.
From Backend Require SelectLet SelectLoadLine SelectSpill SelectOffset.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition kept x n := has_home (function_temps (fn x)) (materialized (fn x) (allocated_blocks (lowered x))) n.
Definition temp x n k := existsb (fun nk => name_eqb n (fst nk) && class_eqb k (snd nk)) (function_temps (fn x)).
Definition has_kind x n r al := existsb (fun k => (ck_size k =? n) && Bool.eqb (ck_write k) (rights_write r) &&
  (ck_align k =? al)) (access_check_kinds (pl_blocks (lowered x))).
Definition no_local := uninterrupted (fun _ => false).

(** An indexed address adds a full word to the pointer. The processor
    can load a constant into a scratch register if it does not fit
    the displacement field. *)
Definition access_offset_ok x (delta : option (SelectOffset.adjustment * value)) := match delta with
  | None | Some (_,Const _) => true
  | Some (_,Tmp name) => temp x name L && kept x name && SelectLet.has_location (context x) name
  | Some (_,Global _) => false end.

(** A folded [[flight]] computes the same address as a separate
    addition or subtraction. Both leave the result in RAX when the
    check consumes it immediately. *)
Definition base_ok rc p (delta : option (SelectOffset.adjustment * value)) := SelectLet.has_location rc p && match delta with
  | None => true
  | Some (sub,y) => match SelectSpill.locate rc (Tmp p),SelectSpill.locate rc y with
    | Some src,Some arg => SelectOffset.offset_ok rc sub
        (FAddress (Tmp p)) (FValue y) None src arg
    | _,_ => false end
  end.

Definition load_ok x p ptr delta n r al d k t :=
  let rc := context x in
  match SelectLoadLine.scalar_load t k, base_ok rc p delta, SelectLet.has_location rc d,
    slot (rc_cx rc) (KLower (KTmp p)), access_offset_ok x delta with
  | Some z, true, true, Some _, true =>
    SelectPanic.link_ok rc && has_kind x n r al && (operand_size z <=? n) &&
    temp x p P && kept x p && temp x d k && kept x d &&
    match delta with Some _ => temp x ptr P && negb (kept x ptr) | None => name_eqb p ptr end
  | _,_,_,_,_ => false end.

(** A folded addition or subtraction reads the address from one
    pointer and the [[lower]] from the donor's frame slot. A direct
    access and a copy need only one pointer. *)
Definition donor_ok x donor := temp x donor P && kept x donor &&
  match slot (rc_cx (context x)) (KLower (KTmp donor)) with Some _ => true | None => false end.

Definition supplies_lower x p donor (delta : option (SelectOffset.adjustment * value)) :=
  match delta with
  | Some ((SelectOffset.Increase | SelectOffset.Decrease),_) => donor_ok x donor = true
  | _ => donor = p end.

Definition load_item x e := match e with
  | EPlain _ (PInst (FFused (HalfCheck _ 0 n r al) (ALoad d k t 0 (AtValue (Tmp p)))))
  | EPlain _ (PInst (FFused (Check 0 n r al) (ALoad d k t 0 (AtValue (Tmp p))))) =>
      load_ok x p p None n r al d k t
  | EFlightFused _ _ ptr Copy [FValue bits] (LowerOf (Tmp p)) ck
      (ALoad d k t 0 (AtValue (Tmp use))) =>
      name_eqb ptr use && load_ok x p ptr (Some (SelectOffset.Unchanged,bits))
        (ck_size ck) (if ck_write ck then Write else Read) (ck_align ck) d k t
  | EFlightFused _ _ ptr Add [FAddress (Tmp p); FValue delta] (LowerOf (Tmp base)) ck
      (ALoad d k t 0 (AtValue (Tmp use))) =>
      donor_ok x base && name_eqb ptr use &&
      load_ok x p ptr (Some (SelectOffset.Increase,delta)) (ck_size ck) (if ck_write ck then Write else Read) (ck_align ck) d k t
  | EFlightFused _ _ ptr Sub [FAddress (Tmp p); FValue delta] (LowerOf (Tmp base)) ck
      (ALoad d k t 0 (AtValue (Tmp use))) =>
      donor_ok x base && name_eqb ptr use &&
      load_ok x p ptr (Some (SelectOffset.Decrease,delta)) (ck_size ck) (if ck_write ck then Write else Read) (ck_align ck) d k t
  | _ => false end.

Definition access_family allow (test : plan_item -> einst -> bool) x := match action x with
  | Instruction ord eb off e => test x e &&
    match nth_error (fn_blocks (fn x)) ord with
    | Some b => original_at allow b eb off e && forallb no_local (emitted x)
    | None => false end
  | _ => false end.

Definition fam_load := access_family true load_item.

Definition prefix p ptr delta := match delta with
  | None => [] | Some z => [access_flight p ptr z] end.
Definition prefix_from p donor ptr delta := match delta with
  | None => [] | Some z => [access_flight_from p donor ptr z] end.

(** The two shapes give the same address setup and payload, once
    we account for the displacement in the folded case. *)
Lemma load_shape x e : load_item x e = true -> exists p donor ptr delta side n r al d k t,
  supplies_lower x p donor delta /\ load_ok x p ptr delta n r al d k t = true /\
  (forall b, reinst_lines (context x) b e = checked_lines_from (context x) p donor delta side n r al (rraw_load (context x) t k d)) /\
  forall xs, selected_chunk xs e -> exists q old, xs = prefix_from p donor ptr delta ++
    [prepared_guard q (Tmp ptr) side n r al old; Let d k (RawLoad t 0) [Tmp q]] /\ Amd64Checks.supported_check n al.
Proof.
  unfold load_item. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: try match goal with ck : check_kind |- _ => destruct ck as [width [] alignment]; cbn [ck_size ck_write ck_align] end.
  all: try (rewrite !andb_true_iff, !name_eqb_true; intros [Names Good];
    lazymatch type of Names with _ /\ _ => destruct Names as [Supply ->] | _ => subst end).
  all: try intro Good.
  all: lazymatch type of Good with load_ok _ ?p ?ptr ?delta ?n ?r ?al ?d ?k ?t = true =>
    let side := match goal with |- context [FFused (HalfCheck ?bd _ _ _ _) _] => constr:(Some bd) | _ => constr:(@None bound) end in
    let donor := match goal with H : donor_ok _ ?v = true |- _ => constr:(v) | _ => constr:(p) end in
    exists p,donor,ptr,delta,side,n,r,al,d,k,t; split; [reflexivity || exact Supply|]; split; [exact Good|]; split;
    [intro label; try reflexivity; unfold checked_lines_from; cbn [reinst_lines rpinst_lines access_place rflight_load]; rewrite ?app_assoc; reflexivity|];
    intros xs Pick; destruct (selected_check xs _ (prefix_from p donor ptr delta) (Tmp ptr) side n r al
      (ALoad d k t 0 (AtValue (Tmp ptr))) Pick eq_refl ltac:(repeat split; try congruence))
      as (q & old & raw & Eq & Access & Size & _); rewrite (load_source _ _ _ _ _ _ Access) in Eq; now exists q,old
  end.
Qed.

Lemma access_site allow test os md x : access_family allow test x = true -> exists ord eb off e,
  action x = Instruction ord eb off e /\ test x e = true /\ resumes os md x = [] /\
  forall b, nth_error (fn_blocks (fn x)) ord = Some b -> original_at allow b eb off e = true.
Proof.
  unfold access_family. destruct (action x); try discriminate. rewrite andb_true_iff. intros [Test Block].
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Block as [All No].
  do 4 eexists. split; [reflexivity|]. split; [exact Test|]. split; [|intros b' E; congruence].
  apply no_resumes. apply Forall_forall. intros l L. apply forallb_forall with (x:=l) in No; [|exact L].
  eapply uninterrupted_outside; [|exact No]. discriminate.
Qed.

(** Location annotations can precede each instruction and can also
    follow the raw access before the next group begins. *)
Lemma interval_from allow xs p donor ptr delta q side n r al old raw :
  let check := prepared_guard q (Tmp ptr) side n r al old in
  forallb (source_check allow) xs = true -> prepared_insts xs = prefix_from p donor ptr delta ++ [check;raw] ->
  (match raw with Let _ A (Check _ _ _ _) _ => False | _ => True end) ->
  exists prior lead gap locs trail, xs = lead ++ prefix_code_from p donor ptr delta gap (original_guard q ptr side n r al prior :: locs ++ raw :: trail) /\
    prepared_insts lead = [] /\ prepared_insts gap = [] /\ prepared_insts locs = [] /\ prepared_insts trail = [] /\
    prior_count side prior /\ (side = None -> prior <> [] -> allow = true).
Proof.
  intros check All Src Raw. destruct delta as [z|]; cbn [prefix_from app] in Src.
  - destruct (original_head _ _ _ _ All Src I) as (lead & ys & -> & L & A1 & S1).
    destruct (renewal_head _ _ _ _ _ _ _ _ _ _ A1 S1) as (prior & gap & zs & -> & G & A2 & S2 & Count & Used).
    destruct (original_head _ _ _ _ A2 S2 Raw) as (locs & trail & -> & H & _ & T).
    exists prior,lead,gap,locs,trail. repeat split; assumption.
  - destruct (renewal_head _ _ _ _ _ _ _ _ _ _ All Src) as (prior & lead & ys & -> & L & A1 & S1 & Count & Used).
    destruct (original_head _ _ _ _ A1 S1 Raw) as (locs & trail & -> & H & _ & T).
    exists prior,lead,[],locs,trail. repeat split; assumption.
Qed.

Lemma access_interval allow xs p ptr delta q side n r al old raw :
  let check := prepared_guard q (Tmp ptr) side n r al old in
  forallb (source_check allow) xs = true -> prepared_insts xs = prefix p ptr delta ++ [check;raw] ->
  (match raw with Let _ A (Check _ _ _ _) _ => False | _ => True end) ->
  exists prior lead gap locs trail, xs = lead ++ prefix_code p ptr delta gap (original_guard q ptr side n r al prior :: locs ++ raw :: trail) /\
    prepared_insts lead = [] /\ prepared_insts gap = [] /\ prepared_insts locs = [] /\ prepared_insts trail = [] /\
    prior_count side prior /\ (side = None -> prior <> [] -> allow = true).
Proof. exact (interval_from allow xs p p ptr delta q side n r al old raw). Qed.

(** The compiler emits a failure path even for a [[check]] whose
    offset and size are known. We accept only checks that pass.
    A pointer access also needs an aligned word and a [[frame]]
    that tells the collector where to find its lower. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Semantics Dominance.
From Backend Require Import Plan Layout Fuse Regs EmitInst Emit Amd64Word Amd64Machine Amd64LocalAccess
  Amd64Compiled Amd64AuditCompiler Amd64AuditEffect Amd64EmitListing SelectExternal SelectDriver SelectALU SelectLayout
  SelectAccessSource SelectLocalAccess SelectLoadForm SelectLoadLine SelectStoreForm SelectLiteral.
From Backend Require SelectLet SelectAllocForm.
Import ListNotations.
Local Open Scope Z_scope.

Definition scalar_ok x n r ac := match ac with
  | ALoad d k t 0 (AtLocal _ _) => match scalar_load t k with
    | Some z => (operand_size z <=? n) && temp x d k && kept x d && SelectLet.has_location (context x) d
    | None => false end
  | AStore w 0 d (AtLocal _ _) => match r,scalar_store_size w,Semantics.width_value_class w with
    | Write,Some z,Some k => (operand_size z <=? n) && store_value x d k
    | _,_,_ => false end
  | _ => false end.

Definition pointer_home x d := let rc := context x in
  match slot (rc_cx rc) (KLower (KTmp d)) with
  | Some dest => temp x d P && kept x d && negb (temp_is_w rc d) && SelectAllocForm.address_ok rc d dest
  | None => false end.

Definition access_ok x n r al ac := match ac with
  | ALoadPointer d 0 [AuxRead;AddressRead] (AtLocal _ _) =>
    match r with Read => (n =? 8) && (al =? 8) && rc_framed (context x) && pointer_home x d | _ => false end
  | AStorePointer 0 v (AtLocal _ _) [LowerWrite;AddressWrite] =>
    match r with Write => (n =? 8) && (al =? 8) && rc_framed (context x) &&
      match v with Tmp d => pointer_home x d | Const 0 => true | _ => false end | _ => false end
  | _ => scalar_ok x n r ac end.

Definition local_ok x id off n r al :=
  match nm_find id (cx_locals (rc_cx (context x))) with
  | None => false
  | Some obj => Validate.valid_op (CheckLocal id off n r al) && local_pass off (ls_size obj) n al &&
    (ls_size obj - n <? 2^63) && local_encodable obj off &&
    existsb (fun p => name_eqb id (fst p)) (local_objects (fn x))
  end.

Definition fam_local_access x := match action x with
  | Instruction ord eb k (EPlain _ (PInst (FFused (CheckLocal id off n r al) ac)) as e) =>
    access_ok x n r al ac && local_ok x id off n r al &&
    match nth_error (fn_blocks (fn x)) ord with
    | Some b => original_at false b eb k e && forallb (uninterrupted runtime_name) (emitted x)
    | None => false end
  | _ => false end.

Lemma local_site os md x : force_pieces (module_code_allocated md) = Some os -> fam_local_access x = true ->
  exists ord eb k idx id off n r al ac obj size,
  let e := EPlain idx (PInst (FFused (CheckLocal id off n r al) ac)) in
  action x = Instruction ord eb k e /\ access_ok x n r al ac = true /\ resumes os md x = [] /\
  (forall b, nth_error (fn_blocks (fn x)) ord = Some b -> original_at false b eb k e = true) /\
  In (id,size) (local_objects (fn x)) /\ nm_find id (cx_locals (rc_cx (context x))) = Some obj /\
  local_parameters off n al /\ local_pass off (ls_size obj) n al = true /\
  ls_size obj - n < 2^63 /\ local_encodable obj off = true.
Proof.
  intro Built. unfold fam_local_access. repeat match goal with
  | |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  rewrite !andb_true_iff. intros [[Scalar Good] Block]. unfold local_ok in Good.
  destruct (nm_find _ _) as [obj|] eqn:Found; [|discriminate].
  rewrite !andb_true_iff,Z.ltb_lt,existsb_exists in Good.
  destruct Good as [[[[Valid Pass] Limit] Fits] [[y size] [Member Eq]]].
  cbn [fst] in Eq. apply name_eqb_true in Eq. subst y.
  destruct (nth_error _ _) as [blk|] eqn:B; [|discriminate]. apply andb_true_iff in Block as [Original No].
  do 10 eexists. exists obj,size. split; [reflexivity|]. split; [exact Scalar|]. split.
  - apply no_resumes. apply Forall_forall. intros line At. apply forallb_forall with (x:=line) in No; [|exact At].
    exact (uninterrupted_outside _ _ _ (fun name => runtime_external _ _ name Built) No).
  - split; [intros b E; congruence|]. split; [exact Member|]. split; [exact Found|].
    split; [exact (local_parameters_valid _ _ _ _ _ Valid)|now auto].
Qed.

Lemma local_interval xs idx x id off n r al ac :
  access_ok x n r al ac = true -> forallb (source_check false) xs = true ->
  selected_chunk (prepared_insts xs) (EPlain idx (PInst (FFused (CheckLocal id off n r al) ac))) ->
  exists q raw lead gap trail, xs = lead ++ Let q A (CheckLocal id off n r al) [] :: gap ++ raw :: trail /\
    local_raw_source q ac raw /\ prepared_insts lead = [] /\ prepared_insts gap = [] /\ prepared_insts trail = [].
Proof.
  intros Scalar All Chunk. destruct (local_pair _ _ _ _ _ _ _ _ Chunk) as (q & raw & Src & Shape & _).
  destruct (original_head _ _ _ _ All Src I) as (lead & ys & -> & L & A1 & S1).
  assert (Ordinary : match raw with Let _ A (Check _ _ _ _) _ => False | _ => True end).
  { destruct ac; try discriminate; cbn [local_raw_source] in Shape; rewrite Shape; try exact I. destruct k; exact I. }
  destruct (original_head _ _ _ _ A1 S1 Ordinary) as (gap & trail & -> & G & _ & T).
  exists q,raw,lead,gap,trail. now auto 7.
Qed.

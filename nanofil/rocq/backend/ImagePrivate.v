(** Two files can each define a local function called writer. A pointer
    to either function must keep its identity when another file reads it.
    The image checker adds the owner's file number to the IR name before
    it builds the shared table of function addresses. Private data already
    has a separate cache in each view and needs no new name.

    We trust the assembler to give the same bytes and addresses when we
    consistently rename file-local labels. Rocq does not model assembly.
    We check the change on the original listing, including every reference
    to a label. A name stored as bytes must stay identical. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Amd64Compiled Amd64AuditCompiler.
From Backend Require ImageEnvironment Amd64Labels ImageFold Emit EmitData Regs Nfb.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition original n := match n with
  | TAtom s => match Emit.decode_private s with Some _ => false | None => true end
  | _ => false end.
Fixpoint unmarked t := match t with
  | TAtom _ => original t
  | TApp s args => original (TAtom s) && forallb unmarked args
  | TList xs => forallb unmarked xs
  | _ => true end.
Definition input v := match v with Global n => original n | _ => true end.
Definition instruction ins := match ins with
  | Let _ _ _ vs => forallb input vs
  | Flight _ _ args lw => forallb (fun a => match a with FValue v | FAddress v => input v end) args &&
      match lw with LowerNone => true | LowerOf v => input v end
  | RawStore _ _ v a | RawStorePointer _ v a _ => input v && input a
  | Call _ v args | RawCall _ v args => input v && forallb (fun a => match a with Arg _ x => input x end) args
  | AsmFixed _ ins _ => forallb (fun p => input (snd p)) ins
  | LocalAlloc _ _ | Loc _ _ | Touch _ | Fence => true end.
Definition block_ok b :=
  forallb (fun ph => match ph with Phi _ _ ps => forallb (fun p => input (snd p)) ps end) (b_phis b) &&
  forallb instruction (b_insts b) && match b_jump b with
  | JBranch v _ _ | JRet v => input v | JRets vs => forallb input vs | _ => true end.

(** A runtime operation such as free must keep its meaning. We reject
    a local definition that would give such a name a private key. *)
Definition reserved n := is_free_name n || existsb (fun s => name_eqb n (TAtom s))
  ["memmove"; "memcpy"; "setjmp"; "longjmp"] || String.prefix "filc_" (name_text n) ||
  String.prefix "pizlonated" (name_text n).
Definition private f := name_eqb (fn_linkage f) (TAtom "local").
Definition source_ok it := match it with
  | IFunc f => original (fn_name f) && negb (private f && reserved (fn_name f)) &&
      forallb block_ok (fn_blocks f)
  | IData n _ _ ds => original n && forallb (fun d => match d with
      | Sym k _ => original k | ItemOther _ => false | _ => true end) ds
  | IAlias n _ target => original n && original target
  | IOutside _ _ => false end.
Definition exported it := match it with
  | IFunc f => name_eqb (fn_linkage f) (TAtom "export")
  | IAlias _ lk _ => name_eqb lk (TAtom "export")
  | IData _ lk _ _ => match EmitData.linkage_flags lk with
      | Some (tag,_) => name_eqb tag (TAtom "export") | None => false end
  | _ => false end.
Record renaming := Names { owner : nat; locals : list name }.
Definition plan i md := Names i (flat_map (fun it => match it with
  | IFunc f => if private f then [fn_name f] else [] | _ => [] end) md).
Definition rename r n := if existsb (name_eqb n) (locals r)
  then TAtom (Emit.private_key (Z.of_nat (owner r)) (name_text n)) else n.
Definition recovers r n := match Emit.decode_private (name_text (rename r n)) with
  | Some (i,s) => Z.eqb i (Z.of_nat (owner r)) && name_eqb n (TAtom s)
  | None => false end.
Definition prepare (sources : list Syntax.module) :=
  let rs := map (fun p => plan (fst p) (snd p)) (combine (seq 0 (List.length sources)) sources) in
  let items := List.concat sources in
  if forallb (fun it => unmarked (Nfb.enc_item it) && source_ok it) items &&
     forallb Validate.unique_names sources &&
     Validate.unique_names (filter exported items) &&
     forallb (fun r => forallb (recovers r) (locals r)) rs &&
     ImageEnvironment.unique (flat_map (fun r => map (fun n => name_text (rename r n)) (locals r)) rs)
  then Some rs else None.

(** The loader can omit functions whose address nobody takes. If it
    supplies a row for a local function, only the owner may name it. *)
Definition row_ok rs row := let n := ImageEnvironment.key row in original n &&
  match ImageEnvironment.provider row with
  | None => true
  | Some i => match nth_error rs i with
    | None => false
    | Some r => if existsb (name_eqb n) (locals r) then
        match ImageEnvironment.value row, ImageEnvironment.readers row with
        | ImageEnvironment.Function _, [] => true | _,_ => false end else true end end.
Definition providers_ok rs := forallb (row_ok rs).

(** Every changed name comes from a local definition. Neither a use
    of an imported symbol nor a declaration in another file can add
    a name to this file's map. *)
Lemma local_definition i md n : rename (plan i md) n <> n ->
  exists f, In (IFunc f) md /\ private f = true /\ fn_name f = n.
Proof.
  unfold rename. destruct (existsb _ _) eqn:Hit; [|contradiction]. intros _.
  apply existsb_exists in Hit as (k & InMap & Same). apply term_eqb_eq in Same. subst k.
  cbn [plan locals] in InMap. apply in_flat_map in InMap as (it & Here & Local).
  destruct it as [f| | |]; try contradiction. destruct (private f) eqn:P; [|contradiction].
  destruct Local as [Name|[]]. exists f. auto.
Qed.

Lemma separate r s n k : recovers r n = true -> recovers s k = true ->
  rename r n = rename s k -> owner r = owner s /\ n = k.
Proof.
  unfold recovers. intros R S Eq. rewrite Eq in R.
  destruct (Emit.decode_private _) as [[i t]|]; [|discriminate].
  rewrite andb_true_iff,Z.eqb_eq in R,S. destruct R as [A N]. destruct S as [B K].
  apply term_eqb_eq in N,K. split; [apply Nat2Z.inj|]; congruence.
Qed.

Lemma no_readers rs rows row i r : providers_ok rs rows = true -> In row rows ->
  ImageEnvironment.provider row = Some i -> nth_error rs i = Some r ->
  rename r (ImageEnvironment.key row) <> ImageEnvironment.key row ->
  ImageEnvironment.readers row = [].
Proof.
  unfold providers_ok. rewrite forallb_forall. intros All InRow Provider Index Changed.
  specialize (All _ InRow). unfold row_ok in All. rewrite Provider,Index in All.
  unfold rename in Changed. destruct (existsb _ _) eqn:E in Changed; [|contradiction].
  rewrite E in All. apply andb_true_iff in All as [_ Test].
  destruct (ImageEnvironment.value row), (ImageEnvironment.readers row); congruence.
Qed.

Section File.
Variable r : renaming.
Definition operand_value v := match v with Global n => Global (rename r n) | _ => v end.
Definition argument a := match a with Arg k v => Arg k (operand_value v) end.
Definition body ins := match ins with
  | Let d k op vs => Let d k op (map operand_value vs)
  | Flight d op args lw => Flight d op (map (fun a => match a with
      | FValue v => FValue (operand_value v) | FAddress v => FAddress (operand_value v) end) args)
      (match lw with LowerNone => LowerNone | LowerOf v => LowerOf (operand_value v) end)
  | RawStore w off v a => RawStore w off (operand_value v) (operand_value a)
  | RawStorePointer off v a es => RawStorePointer off (operand_value v) (operand_value a) es
  | Call d v args => Call d (operand_value v) (map argument args)
  | RawCall d v args => RawCall d (operand_value v) (map argument args)
  | AsmFixed op ins outs => AsmFixed op (map (fun p => (fst p,operand_value (snd p))) ins) outs
  | _ => ins end.
Definition qualify_block b := mkBlock (b_label b)
  (map (fun ph => match ph with
    | Phi d k ps => Phi d k (map (fun p => (fst p,operand_value (snd p))) ps) end) (b_phis b))
  (map body (b_insts b)) (match b_jump b with
    | JBranch v a c => JBranch (operand_value v) a c | JRet v => JRet (operand_value v)
    | JRets vs => JRets (map operand_value vs) | j => j end).
Definition qualify_item it := match it with
  | IFunc f => IFunc (mkFunc (rename r (fn_name f)) (fn_linkage f) (fn_ret f)
      (fn_params f) (map qualify_block (fn_blocks f)))
  | IData n lk a ds => IData n lk a (map (fun d => match d with
      | Sym s off => Sym (rename r s) off | _ => d end) ds)
  | IAlias n lk target => IAlias n lk (rename r target)
  | _ => it end.
Definition qualify := map qualify_item.
End File.

(** The two emissions propose a correspondence between labels at the
    same line number. Only label definitions enter the map. A reference
    to an undefined symbol therefore keeps its spelling. *)
Fixpoint labels (xs ys : list line) (acc : nmap string) := match xs,ys with
  | Label (LSym x) :: us, Label (LSym y) :: vs =>
      labels us vs (if String.eqb x y then acc else nm_add (TAtom x) y acc)
  | _ :: us, _ :: vs => labels us vs acc
  | _,_ => acc end.

Section Listing.
Variable names : nmap string.
Definition literal l := match l with
  | LSym s => match nm_find (TAtom s) names with Some t => LSym t | None => l end
  | _ => l end.
Fixpoint expression e := match e with
  | ELit l => ELit (literal l) | EAdd a b => EAdd (expression a) (expression b) end.
Fixpoint operand o := match o with
  | OImm e => OImm (expression e) | ORip e => ORip (expression e) | OSym e => OSym (expression e)
  | OMem d b => OMem (literal d) b | OMemIndex d b i => OMemIndex (literal d) b i
  | OMemScale d b i s => OMemScale (literal d) b i s
  | OGotpcrel l => OGotpcrel (literal l) | OPlt l => OPlt (literal l) | OGottpoff l => OGottpoff (literal l)
  | OFs x => OFs (operand x) | OInd x => OInd (operand x) | OReg _ => o end.
Definition rewrite_line l := match l with
  | Label s => Label (literal s)
  | Ins op suf args => Ins op suf (map operand args)
  | Dir (DType s t) => Dir (DType (literal s) t)
  | Dir (DSize s) => Dir (DSize (literal s))
  | Dir (DSizeOf s n) => Dir (DSizeOf (literal s) n)
  | Dir (DSet s e) => Dir (DSet s (expression e))
  | Dir (DQuad e) => Dir (DQuad (expression e))
  | _ => l end.
Definition stays_local l := match l with
  | Dir (DGlobl (LSym s)) | Dir (DWeak (LSym s)) | Dir (DHidden (LSym s))
  | Dir (DSet (LSym s) _) => negb (nm_mem (TAtom s) names)
  | _ => true end.
End Listing.

Definition emitted md ls := match force_pieces (Regs.module_code_allocated md) with
  | Some os => ImageFold.equal ls (output_lines os) && Amd64Labels.unique_labels ls
  | None => false end.

(** We check both directions. If a new label captured an external
    reference, the reverse substitution would change that reference.
    [ImageBuild.check] still validates the qualified IR and replays it. *)
Definition relabel r md ls :=
  match force_pieces (Regs.module_code_allocated (qualify r md)) with
  | None => None
  | Some os => let target := output_lines os in
      let forward := labels ls target nm_empty in
      let backward := labels target ls nm_empty in
      let result := map (rewrite_line forward) ls in
      if emitted md ls && forallb (stays_local forward) ls &&
         forallb (stays_local backward) target && ImageFold.equal result target &&
         ImageFold.equal (map (rewrite_line backward) target) ls
      then Some result else None end.

Theorem reversible r md ls result : relabel r md ls = Some result ->
  emitted md ls = true /\
  exists forward backward, forallb (stays_local forward) ls = true /\
    forallb (stays_local backward) result = true /\
    result = map (rewrite_line forward) ls /\ ls = map (rewrite_line backward) result.
Proof.
  unfold relabel. destruct (force_pieces _) as [os|]; [|discriminate].
  destruct (_ && _)%bool eqn:E; [|discriminate]. intros [= <-].
  rewrite !andb_true_iff in E. destruct E as [[[[Ok Local] Back] Same] Rev].
  apply ImageFold.eq_lines in Same, Rev. split; [exact Ok|].
  exists (labels ls (output_lines os) nm_empty), (labels (output_lines os) ls nm_empty).
  split; [exact Local|]. rewrite Same. repeat split; auto.
Qed.

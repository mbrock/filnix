(** A function pointer can reach a private function in another file.
    We check every function object in the image whose signature and
    address could send this call to another file. The run then tells
    us which of those objects the caller used. *)
From Stdlib Require Import List ZArith Bool Lia String.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
 Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectContext
 SelectFramedSafety SelectImport SelectCrossEdge FunctionImage ImageViews.
From Backend Require LinkedIR DirectManifest SelectPacket SelectIndirectWords LinkedPacket ImageEnvironment SelectReservation.
Import ListNotations.
Local Open Scope Z_scope.

(** The caller can read an integer result at either width. *)
Definition fits (a b:ret_type) := if DirectManifest.ret_dec a b then true else
 match a,b with RClass W,RClass L | RClass L,RClass W => true | _,_ => false end.

(** Exact mode also requires the declared argument and result classes
    to agree. The outgoing packet must leave room for the return address. *)
Definition shape (exact:bool) n d args f := let r := fn_ret f in
 name_eqb (fn_name f) n && negb (is_free_name n) &&
 (if exact then DirectManifest.abi f d args else true) &&
 match r with RVoid | RClass (W|L|P|Single|Double) => true | _ => false end &&
 fits r (Abi.result_ret d) &&
 match d with CTuple _ => false | _ => true end &&
 (List.length args <=? 32)%nat && (SelectReservation.reservation (Abi.fast_args args) <=? stack_slack - 16) &&
 forallb (fun a => match SelectPacket.arg_class a with W|L|P|Double => true | _ => false end) args.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable owner : name -> option id.
Variable V : @views count.
Variable locate : Z -> option (id * nat).
Variable i : id.
Let A := files i.

(** A matching entry in another file must belong to the registered
    provider and start at the label for this signature. *)
Definition row exact d args tag n := match fast_object (at_file V i) n with
 | Some (t,x) => if t =? tag then match locate x with
   | Some (j,q) => if Fin.eq_dec i j then true else
     match owner n,find_fn (env A) n,find_fn (env (files j)) n with
     | Some z,None,Some (Semantics.Defined f) =>
       (if Fin.eq_dec z j then true else false) && shape exact n d args f &&
       (match Abi.public_object f with Some (Plan.FastAndGeneric a _ _ _) => a =? tag | _ => false end) &&
       (x =? address_of (addr (files j)) q) &&
       match label_pc (code (files j)) (impl_symbol tag (name_text n)) with
       | Some r => Nat.eqb r q | _ => false end
     | _,_,_ => false end
   | None => true end else true
 | None => true end.

(** The site fixes the signature before the caller reads the pointer. *)
Definition check exact names d args := match Abi.call_signature d args with
 | Some t => forallb (row exact d args t) names | None => false end.

(** Every name that can supply a function address must appear in the list. *)
Definition complete names := forall n b, function_lower (at_file V i) n = Some b -> In n names.

(** The loader's inventory includes private names that the caller cannot spell. *)
Lemma inventory T (E:function_lower (at_file V i) = ImageEnvironment.lower T) :
 complete (map ImageEnvironment.key (ImageEnvironment.functions T)).
Proof.
 intros n b. rewrite E. unfold ImageEnvironment.lower,ImageEnvironment.named.
 destruct (filter _ _) as [|r [|r' rs]] eqn:F;try discriminate. intros _.
 assert (In r (filter (fun r => name_eqb n (ImageEnvironment.key r)) (ImageEnvironment.functions T))) by (rewrite F;now left).
 apply filter_In in H as [H Eq]. apply term_eqb_eq in Eq. rewrite Eq. now apply in_map.
Qed.
(** The selected function can read the caller's words and return a
    result that the caller knows how to interpret. *)
Record good s f : Prop := {
 matched : LinkedPacket.matched s f = true;
 named : fn_name f = site_name s;
 not_free : is_free_name (site_name s) = false;
 scalar : forall ds, site_result s <> CTuple ds;
 room : SelectReservation.reservation (Abi.fast_args (site_args s)) <= stack_slack - 16;
 supported : SelectIndirectWords.supported (site_args s);
 returns : In (fn_ret f) [RVoid;RClass W;RClass L;RClass P;RClass Single;RClass Double];
 compatible : compatible_result (fn_ret f) (Abi.result_ret (site_result s));
 words : same_words (map fst (fn_params f)) (map SelectPacket.arg_class (site_args s)) = true
}.

(** Equal tags give the argument words even when the library declaration
    and the caller assign different widths to an integer. *)
Lemma of_shape exact s f : LinkedPacket.matched s f = true ->
 shape exact (site_name s) (site_result s) (site_args s) f = true -> good s f.
Proof.
 intros Hit Shape. unfold shape in Shape. rewrite !andb_true_iff,negb_true_iff in Shape.
 destruct Shape as [[[[[[[[Name Free] _] Allowed] Result] Tuple] _] Pop] Args]. apply term_eqb_eq in Name.
 constructor; [exact Hit|exact Name|exact Free| | | | | |].
 - intros ds E. rewrite E in Tuple. discriminate.
 - now apply Z.leb_le.
 - apply Forall_forall. rewrite forallb_forall in Args. intros a M. specialize (Args _ M).
   clear -Args. destruct (SelectPacket.arg_class a);simpl in *;intuition discriminate.
 - destruct (fn_ret f) as [[]| | |];simpl in Allowed;try discriminate;simpl;auto 8.
 - unfold fits in Result. destruct (DirectManifest.ret_dec _ _) as [E|];[now left|].
   destruct (fn_ret f) as [[]| | |],(Abi.result_ret (site_result s)) as [[]| | |];try discriminate;unfold compatible_result,SelectResult.compatible_result;auto.
 - apply (proj1 (LinkedPacket.tags s f Hit ltac:(destruct (site_result s);simpl;lia || discriminate) ltac:(destruct (fn_ret f) as [[]| | |];simpl;lia || discriminate))).
Qed.

(** The machine's import table and the IR linker must agree on each
    fast entry that the caller imports from its owner. *)
Definition agreement (L : LinkedIR.links) := forall n j f tag x,
 owner n = Some j -> find_fn (env A) n = None ->
 find_fn (env (files j)) n = Some (Semantics.Defined f) -> fast_object (at_file V i) n = Some (tag,x) ->
 table A n = Some (Binding (impl_symbol tag (name_text n)) f (env (files j))) /\
 L (env A) n = Some (env (files j),f).

Variable L : LinkedIR.links.

(** The entry address read at run time selects a checked row and
    identifies the callee in both descriptions of the image. *)
Lemma sound exact names s tag x j q : let n := site_name s in
 agreement L -> check exact names (site_result s) (site_args s) = true -> In n names ->
 Abi.call_signature (site_result s) (site_args s) = Some tag ->
 fast_object (at_file V i) n = Some (tag,x) -> locate x = Some (j,q) -> i <> j ->
 exists b, table A n = Some b /\ find_fn (env (files j)) n = Some (Semantics.Defined (callee b)) /\
 direct_route L A (files j) s b q /\ symbol_name b = impl_symbol tag (name_text n) /\
 x = address_of (addr (files j)) q /\ good s (callee b).
Proof.
 intros n Agree Check Member Sig Obj At Ne. unfold check in Check. rewrite Sig in Check.
 rewrite forallb_forall in Check. specialize (Check n Member). unfold row in Check.
 rewrite Obj,Z.eqb_refl,At in Check. destruct (Fin.eq_dec i j);[contradiction|].
 destruct (owner n) as [z|] eqn:O;try discriminate.
 destruct (find_fn (env A) n) eqn:Absent;try discriminate.
 destruct (find_fn (env (files j)) n) as [[f|]|] eqn:Found;try discriminate.
 destruct (Fin.eq_dec z j) as [->|];[|discriminate].
 destruct (Abi.public_object f) as [[a c d e|c d e]|] eqn:Public;try (rewrite andb_false_r in Check;discriminate).
 destruct (label_pc _ _) as [r|] eqn:Label;[|rewrite andb_false_r in Check;discriminate].
 rewrite !andb_true_iff,!Z.eqb_eq,Nat.eqb_eq in Check.
 destruct Check as [[[[_ Shape] ->] Addr] LabelEq]. subst r.
 exists (Binding (impl_symbol tag (name_text n)) f (env (files j))).
 destruct (Agree n j f tag x O Absent Found Obj) as [Table Link].
 split;[exact Table|].
 split;[reflexivity|]. split;[exact (conj Link (conj eq_refl Label))|]. split;[reflexivity|]. split;[exact Addr|].
 change (good s f). apply (of_shape exact); [|exact Shape].
 unfold LinkedPacket.matched. rewrite Sig,Public. apply Z.eqb_refl.
Qed.
End Image.

(** A successful signature test sends the processor to the address in
    the first word of the function object. We assume the loader sets
    the signature to zero when that word points into another file of
    the image but the object has no registered fast entry. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
 Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectContext
 SelectFramedSafety SelectImport SelectCrossEdge FunctionImage ImageViews.
From Backend Require SelectIndirectCall SelectRejected Hit LinkedIR.
Local Open Scope Z_scope.
Section Machine.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable rel : id -> string -> option Z.
Variable i : id.
Let A := files i.

(** The call pushes its own return address and enters the file that
    contains the address read through RSI. *)
Lemma crossing p u h j q v :
 step files locate rel i p h fast_line u = Some (next j q (Some (into i p u j q)),v) ->
 foreign files locate rel i fast_line u = Some (j,q) /\ (S p < List.length (code A))%nat /\
 v = push_address u (address_of (addr A) (S p)) /\ i <> j /\ locate (word_at u (get_reg S64 RSI u)) = Some (j,q).
Proof.
 unfold step. destruct (foreign _ _ _ _ _ _) as [[z r]|] eqn:Route.
 - unfold enter_local. destruct (_ && _)%bool eqn:Open;[|discriminate].
   injection 1; intros;subst. split;[reflexivity|]. split;[apply Bool.andb_true_iff in Open;now apply Nat.ltb_lt,Open|]. split;[reflexivity|].
   unfold foreign,destination,FunctionImage.lookup in Route.
   assert (Decode : file_decode (code (files i)) fast_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
   assert (E : effective_address (mkAddress RSI 0) u = get_reg S64 RSI u).
   { change (wrap S64 (get_reg S64 RSI u + 0) = get_reg S64 RSI u). rewrite Z.add_0_r. apply wrap_small,get_reg_range. }
   rewrite Decode in Route. cbn beta iota zeta in Route. rewrite E in Route.
   destruct (accessible _ _ _);try discriminate. destruct (line_at _ _);[destruct (Fin.eq_dec i i);congruence|].
   destruct (locate _) as [[z r]|] eqn:At;try discriminate. destruct (Fin.eq_dec i z);[discriminate|]. injection Route;intros;subst;auto.
 - repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;discriminate.
Qed.

(** The loader need not constrain entries outside the image or in the caller's file. *)
Definition image_zero w := forall n base, function_lower w n = Some base -> fast_object w n = None ->
 forall v m j q, represents_memory w v m -> locate (word_at v base) = Some (j,q) -> i <> j ->
 word_at v (base+function_object_signature) = 0.

(** The pointer's [[capability]] identifies the object. The tag and
    entry words identify its fast implementation. *)
Lemma read_hit w s K m ro u tag j q : let base := get_reg S64 RSI u in let n := site_name s in
 honest w (rt A) -> image_zero w -> represents_memory w u m -> home_lower w K m ro u base (Fn n) ->
 Abi.call_signature (site_result s) (site_args s) = Some tag -> word_at u (base+function_object_signature) = tag ->
 locate (word_at u base) = Some (j,q) -> i <> j ->
 function_lower w n = Some base /\ fast_object w n = Some (tag,word_at u base) /\ accessible S64 base u = true.
Proof.
 intros base n H Zero Rep Root Sig Match At Ne. pose proof (SelectRejected.pinned_function _ _ _ _ _ _ _ Root) as Pin.
 split;[exact Pin|]. destruct (fast_object w n) as [[t x]|] eqn:Obj.
 - destruct (linked_fast _ _ H _ _ _ Obj) as (b & g & Lower & _ & _ & Read). rewrite Pin in Lower. injection Lower as <-.
   destruct (Read _ _ Rep) as (Access & Word & _ & Tag & _). change (word_at u (base + 16) = tag) in Match. rewrite Match in Tag. rewrite Word,Tag. auto.
 - rewrite (Zero _ _ Pin Obj _ _ _ _ Rep At Ne) in Match. subst tag. now apply SelectIndirectCall.nonzero_signature in Sig.
Qed.

(** The caller can identify the binding before it chooses the frame
    and the roots it must protect for this particular callee. *)
Lemma target owner L V exact names D p u h j q v s tag K ro m :
 let w := active_world V i D in let n := site_name s in let base := get_reg S64 RSI u in
 Hit.agreement files owner V i L -> Hit.complete V i names ->
 Hit.check files owner V locate i exact names (site_result s) (site_args s) = true ->
 honest w (rt A) -> image_zero w -> represents_memory w u m -> home_lower w K m ro u base (Fn n) ->
 Abi.call_signature (site_result s) (site_args s) = Some tag -> word_at u (base+function_object_signature) = tag ->
 step files locate rel i p h fast_line u = Some (next j q (Some (into i p u j q)),v) ->
 foreign files locate rel i fast_line u = Some (j,q) /\ (S p < List.length (code A))%nat /\
 v = push_address u (address_of (addr A) (S p)) /\ i <> j /\ function_lower w n = Some base /\
 fast_object w n = Some (tag,word_at u base) /\ accessible S64 base u = true /\
 exists b, table A n = Some b /\ find_fn (env (files j)) n = Some (Semantics.Defined (callee b)) /\
 direct_route L A (files j) s b q /\ symbol_name b = impl_symbol tag (name_text n) /\
 word_at u base = address_of (addr (files j)) q /\ Hit.good s (callee b).
Proof.
 intros w n base Agree Complete Check Honest Zero Rep Root Sig Match Step.
 destruct (crossing _ _ _ _ _ _ Step) as (Foreign & Bound & Push & Ne & At).
 destruct (read_hit w s _ _ _ _ _ _ _ Honest Zero Rep Root Sig Match At Ne) as (Pin & Obj & Access).
 do 7 (split;[assumption|]).
 exact (Hit.sound files owner V locate i L exact names s _ _ _ _ Agree Check (Complete _ _ Pin) Sig Obj At Ne).
Qed.
End Machine.

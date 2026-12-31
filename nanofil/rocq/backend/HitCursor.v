(** A function pointer can send the processor to a different file.
    This policy admits a pointer request only when the fast signature
    matches and the destination lies in scope. The caller must rule
    out a generic transfer or a target outside that scope. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics Steps ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
 Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime SelectContext
 SelectFramedSafety SelectImport SelectCrossEdge FunctionImage FileCuts ImageViews ImageExtended
 SelectFile Located OpenLocated SelectTrack SelectDriver.
From Backend Require Hit HitMachine FastEvent DirectPolicy ImagePolicy LinkedIR ReturnCut SelectRun
 ImageHistory BufferedOrigin UniqueCheck SelectCrossProtect.
Import ListNotations.
Local Open Scope Z_scope.
(** Conversion without a buffer must preserve the result channel. *)
Lemma compatible f s xs ys : In (fn_ret f) [RVoid;RClass W;RClass L;RClass P;RClass Single;RClass Double] ->
 (forall ds,site_result s <> CTuple ds) ->
 indirect_call_conv f (site_result s) (site_args s) xs = Some (Converted ys None) ->
 compatible_result (fn_ret f) (Abi.result_ret (site_result s)).
Proof.
 intros Ret Scalar Conv. unfold indirect_call_conv in Conv. destruct (Nat.ltb _ _);try discriminate.
 destruct (map2_option _ _ _) eqn:E;[|discriminate].
 destruct (site_result s) as [|n k|ds];[|destruct k|exfalso;exact (Scalar ds eq_refl)];
 destruct Ret as [R|[R|[R|[R|[R|[R|[]]]]]]]; rewrite <- R in Conv |- *; try discriminate;
 unfold compatible_result,SelectResult.compatible_result;cbn;auto.
Qed.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable first : function_call.
Variable scope : id -> bool.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
(** The tag in memory identifies the rows the selector checked. *)
Definition tag_checked u := exists owner names exact d args tag,
 Hit.agreement files owner V i L /\ Hit.complete V i names /\
 Hit.check files owner V locate i exact names d args = true /\ Abi.call_signature d args = Some tag /\
 word_at u (get_reg S64 RSI u + function_object_signature) = tag.
(** Two names may denote the same object. Each explanation must use
    a checked row, even if the caller selected a different name. *)
Lemma alternate origin s b xs ys m p u F th d j q : tag_checked u -> i <> j ->
 locate (word_at u (get_reg S64 RSI u)) = Some (j,q) ->
 FastEvent.fast_ask L w A (files j) origin BufferedOrigin.ordinary s b xs ys m p u F th d q ->
 compatible_result (fn_ret (callee b)) (Abi.result_ret (site_result s)).
Proof.
 intros (owner & names & exact & ret & args & tag & Agreement & Complete & Check & Sig & Word) Ne At
  (_ & _ & _ & _ & Tab & _ & _ & (t & _ & _ & Lower & Obj & Tag) & _ & Addr & Conv & _ & _ & _ & Scalar).
 rewrite Word in Tag. subst t. rewrite Addr in At.
 pose (s' := mkCallSite (site_label s) ret (site_name s) args (site_rest s) (site_jump s)).
 destruct (Hit.sound files owner V locate i L exact names s' tag _ j q Agreement Check (Complete _ _ Lower) Sig Obj At Ne)
  as (b' & Tab' & _ & _ & _ & _ & OK).
 change (table A (site_name s) = Some b') in Tab'. rewrite Tab in Tab'. injection Tab' as <-.
 exact (compatible _ _ _ _ (Hit.returns _ _ OK) Scalar Conv).
Qed.
(** The processor must have space to push a unique return address. *)
Definition edge p u j := scope j = true /\ unique_line files locate i (S p) /\
 pushable files i p u /\ limit u <= stack u /\ tag_checked u.
(** The caller chooses one child whose actual return resumes its proof. *)
Definition offer c p u j q accept := edge p u j /\ exists d child receive,
 FastEvent.fast files locate relocate V L i p u j q D c BufferedOrigin.ordinary d child receive /\
 entry_account files V L first j child BufferedOrigin.ordinary /\ accept = (fun v => SelectCrossProtect.slots_at c v /\
 exists o m, ReturnCut.result (extra:=nil) L (active_world V j d) (env (files j)) child
   (Returned (address_of (addr A) (S p))) v o m).
(** Named requests keep their original meaning. *)
Definition request c p l u accept := DirectPolicy.request files locate units relocate V L i D c p l u accept \/
 l = fast_line /\ exists j q, offer c p u j q accept.
(** Only the request changes. The image still decides when execution leaves. *)
Definition policy := SelectRun.Policy (ImagePolicy.prefix files locate relocate i)
 (ImagePolicy.leaves files locate relocate i) request (fun _ _ => True).
Let branch := SelectRun.tree (addr A) (LinkedIR.E_link L) policy FileCall.owned (ReturnCut.result (extra:=nil) L w (env A))
 (env A) (layout_of (program A)).
Let pre := ImagePolicy.prefix files locate relocate i.
(** The cursor keeps the IR path and the remaining instruction proof together. *)
Definition cursor c p u := pre c p u /\ exists cut rep l,
 (forall l p u, pre c p u -> branch c cut rep (cut p) l p u -> branch c cut rep false l p u) /\
 open_reached (LinkedIR.E_link L) (program A) (env A) c l /\ branch c cut rep false l p u.
(** A named call or getter cannot explain the indirect instruction.
    The selected child fixes the continuation, even when another child
    explains the same transfer. *)
Theorem focus c p u h j q v : cursor c p u -> nth_error (code A) p = Some fast_line ->
 step files locate relocate i p h fast_line u = Some (next j q (Some (into i p u j q)),v) ->
 exists accept, offer c p u j q accept /\ forall t, accept t ->
 ImageHistory.replay files locate relocate i p u i (S p) t -> cursor c (S p) t.
Proof.
 intros (Prefix & cut & rep & l & Restart & Path & Tree) At Step.
 pose proof (proj1 (HitMachine.crossing files locate relocate i _ _ _ _ _ _ Step)) as Away.
 inversion Tree as [|l1 m1 p1 u1 n Here Move Tail|l0 p0 u0 op suf args y Here Access Local Next Halted Progress|
   l0 p0 u0 op suf args accept y Here Access Leave Ask Resume]; subst; fold A in Here; [rewrite At in Here;discriminate| |].
 - unfold y in *. rewrite At in Here. injection Here as <- <- <-.
   change (ImagePolicy.leaves files locate relocate i fast_line u = false) in Local.
   unfold ImagePolicy.leaves in Local. rewrite Away in Local. discriminate.
 - unfold y in *. rewrite At in Here. injection Here as <- <- <-.
   change (request c p fast_line u accept) in Ask. destruct Ask as [Direct|(_ & z & r & Choice)];[inversion Direct|].
   pose proof Choice as (_ & d & child & receive & Fast & _). inversion Fast;subst.
   match goal with H : foreign _ _ _ _ _ _ = _ |- _ => rewrite Away in H;injection H as <- <- end.
   exists accept. split;[exact Choice|]. intros t Answer Replay. destruct Prefix as (log & Past & Depth).
   pose proof (Replay _ _ _ _ Past Depth) as P. destruct (Resume t Answer P) as (m' & Move & Tail).
   split; [exact P|]. exists cut,rep,m'. split; [exact Restart|]. split; [eapply extend_run; eassumption|now apply Restart].
Qed.
End Image.

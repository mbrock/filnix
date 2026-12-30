(** A named variadic call returns through two extra frames. The
    caller releases its original packet, whose size can differ from
    the packet that the private body received. The old frame map
    still describes the caller's [[root]] slots. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Steps.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop Amd64StaticUsesLines Amd64File Amd64AuditCompiler
  Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectReturn SelectDriver SelectInv
  SelectFile SelectFragment SelectMoves SelectRelease SelectAdapterStep SelectThunkBind.
From Backend Require SelectRuntime SelectResult SelectForwardTrace SelectRetained LocatedReplay.
Import ListNotations.
Local Open Scope Z_scope.

Section Finish.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}
  (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc)
  (c : function_call) (s parent before u entry mid : machine) (rc : rctx)
  (lf : lframe) (cs : list (lframe * pending)) (m : Memory.mem) (fuel : Z)
  (f : func) (st : store) (b : name) (j : jump) (d : SelectResult.destination)
  (outgoing alloc drop : Z) (links ls : list Z).
Let outer := call_machine c.
Let lo := layout_of md.
Let pd := mkPending (SelectResult.result_binding rc d) None.
Let fr := mkLFrame f st [] None (Exec b [] j).
Let l := mkLConfig fr ((lf,pd)::cs) m fuel.
Let run := segment FileCall.owned result a hs ge lo (cuts os md)
  (rep os md (inv_at w md os a ge (pending_names d))) c.

Theorem finish_thunk K ro arrays resume v x cap lw :
  SelectRuntime.preserves w (call_memory c) m ->
  program_ok md ge -> SelectRuntime.ready w md c -> returns_outside a c /\ SelectRuntime.sites_for w md c a ->
  (exists i, label_pc (output_lines os) (call_label c) = Some i) -> reached md ge c l ->
  LocatedReplay.replay md ge c l -> backed c u -> SelectRetained.retained_on w md c l u K ro arrays ->
  Forall2 (SelectRetained.waiting w md K m ro u) ((lf,pd)::cs) links ->
  SelectMapLocal.return_map w K m outer s u -> SelectRuntime.lock_state w (bytes u) (tls outer) = SelectRuntime.released ->
  chain md outer ((lf,pd)::cs) s u links -> callers_linked w outer s u -> SelectRuntime.word_at u (tls s) = limit s ->
  stack outer + 8 <= tls s \/ tls s + 24 <= stack s -> limit outer - stack_slack <= stack s + 8 ->
  saved_continuation md os a entry outgoing lf cs m fuel rc (SelectImportLane.General d) resume ->
  thunk_link md outer cs parent before ls rc entry mid s outgoing alloc drop ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> backed c before -> frame_ready (mkLConfig lf cs m fuel) ->
  active_frame w md os a c parent (mkLConfig lf cs m fuel) before -> fn_ret f = SelectResult.result_type rc d ->
  body_value ge (view (lo_place lo f) st) f j x cap -> SelectRuntime.home_lower w K m ro u lw cap ->
  (forall p, p < tls s + 16 \/ tls s + 24 <= p -> ~ cc outer p -> bytes v p = bytes u p) ->
  mapped v = mapped u -> top_link s v = top_link s s -> get_reg S64 RBP v = get_reg S64 RBP entry ->
  stack v = wrap S64 (stack entry + 8) ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) entry) ->
  get_reg S64 RAX v = 0 -> (d <> SelectResult.Plain None -> get_reg S64 RDX v = x) ->
  (forall n, d = SelectResult.Pair n -> get_reg S64 RCX v = lw) ->
  exists next, lreachable ge lo l next /\ run (cuts os md resume) next resume v.
Proof.
  intros Bank Program Ready Outside Origin Reach Replay Map Roots Waiting (Pages & TLS0 & Slots & Arrays) Free Chain Child Limit Apart Low
    Saved (Susp & Head & Mem & Out & Alloc & Drop & Amount & Pos & Nonneg & _) Framed NZ Back Control Old Ret Value Root
    Agree Same Top BP SP Regs Clear Data Shadow.
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof Saved as (Objects & Suffix & Window & Site & Point & _ & _ & Room & Floor & pl & Plan & Ctx & Home).
  pose proof Susp as (Tail & _ & _ & Snapshot & _ & TLS & Link & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & Thread).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (_ & _ & Parent).
  destruct (here _ _ _ _ _ _ _ _ Old) as (p & q & A & B & Body). cbn [lc_frame lf_fn] in A,B.
  rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  assert (Private : private_change outer u v).
  { intros p Away. split; [apply Agree; [rewrite Thread; lia|tauto]|now rewrite Same]. }
  assert (Stack : forall p, stack s + 8 <= p < stack outer + 8 -> bytes v p = bytes u p).
  { intros p P. apply Agree; [lia|]. intro In. exact (proj2 (proj2 (SelectRuntime.initial_cc _ _ _ Ready) p In) ltac:(fold outer; lia)). }
  set (t := released outgoing (hs 0 0) v).
  assert (TopEntry : top_link entry v = top_link entry entry).
  { assert (Eq : tls s = tls parent) by congruence. unfold top_link in *. now rewrite TLS,<- Eq,Top,Eq,Head,<- Link. }
  assert (Fresh : body (lo_place lo (lf_fn lf)) rc parent (refresh (lf_store lf) t) t).
  { enough (chain md outer cs parent t ls /\ homes (lo_place lo (lf_fn lf)) rc parent (refresh (lf_store lf) t) t /\ frame rc parent t)
      by (destruct H as (_ & Homes & Frame); now constructor).
    refine (pop_frame md outer lf cs entry t parent ls pl rc before s Susp _ Plan Ctx Body _ _ _ _).
    - intros p P. unfold t. rewrite released_bytes,Stack by lia. apply (suspended_stack _ _ _ _ _ _ _ _ Chain). lia.
    - unfold t. now rewrite released_reg by easy.
    - unfold t,top_link. now rewrite released_bytes.
    - intros r R. unfold t. rewrite released_reg by (destruct r; discriminate). now apply Regs.
    - unfold t. rewrite released_reg,BP by easy. apply (released_floor _ _ _ _ _ Pos SP Floor).
      rewrite <- Floor,Out. apply get_reg_range. }
  assert (Current : active_frame w md os a c parent (mkLConfig (with_store lf (refresh (lf_store lf) t)) cs m fuel) t).
  { refine (restore_frame w md os a c s parent before lf cs m fuel rc pl ls u t _ pd links entry Chain _ _ Susp
      ltac:(lia) ltac:(congruence) _ Plan Ctx Framed NZ Back _ _ Old _).
    - apply (inline_links _ _ _ _ _ _ Ready Child); unfold t; [unfold private_change; rewrite released_bytes,released_map; exact Private|exact Low|now rewrite released_bytes].
    - rewrite <- Limit. apply read_at_agree. intros i I. cbn in I. unfold t. rewrite released_bytes. apply Agree; [lia|unfold cc,cc_at; lia].
    - intros p P. now rewrite Mem,Snapshot by assumption.
    - unfold backed,t. rewrite released_map,Same. exact Map.
    - unfold t. now rewrite released_bytes.
    - exists pl,rc. auto. }
  pose proof (SelectForwardTrace.caller_cut _ _ _ _ _ _ _ _ _ _ Valid Plain Reads Env Ready Reach) as Empty.
  destruct (thunk_bind w md os a ge c parent entry rc lf cs m fuel f st b j outgoing resume v (hs 0 0) d x cap
    Ready Saved Control Empty Current Ret Value Clear Data) as (out & Step & Phase & Read).
  set (next := mkLConfig (with_store lf out) cs m fuel).
  exists next. split; [now apply rt_step|].
  assert (Cut : cuts os md resume = true).
  { destruct Suffix as (y & Y & InR & _). apply existsb_exists. exists y. split; [exact Y|].
    apply existsb_exists. exists resume. split; [now right|apply Nat.eqb_refl]. }
  rewrite Cut. apply leaf. split; [exact Site|]. constructor; try assumption.
  - destruct Reach as (n & init & first & Neg & Start & Path). exists n,init,first. split; [exact Neg|].
    split; [exact Start|eapply append_core; [exact Path|now apply rt_step]].
  - exact (replay_one _ _ _ _ _ _ Program Ready Replay Step eq_refl).
  - unfold backed. now rewrite Same.
  - refine (return_roots w md ge c s parent u v rc pl pd (pending_names d) lf cs m fuel out fr K ro arrays links
      Valid Plain Reads Env Ready Reach Step Chain Waiting Roots _ Free Objects Plan Ctx Framed _ Point _ Parent Apart Same Private Stack
      (ex_intro _ t (conj (body_frame _ _ _ _ _ Fresh) (conj (released_bytes _ _ _) (released_reg _ _ _ S64 RBP ltac:(discriminate))))) _).
    + intros New Meta. split; [unfold SelectMap.outer_mapped; now rewrite Same|]. rewrite New. split.
      2: { eapply SelectMapLocal.private_aux with (base:=outer) (low:=stack s+8); [|rewrite <- Thread; exact (proj1 Slots)|exact Arrays|exact Meta|exact Same|].
           - pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)). unfold outer in *. lia.
           - intros p _ Away Buffer. apply Agree; [now rewrite Thread|exact Buffer]. }
      eapply SelectMapLocal.saved_map; [exact Slots|exact Meta|]. intros p _ Away Buffer. apply Agree; [exact Away|].
      unfold cc in *. now rewrite Thread in Buffer.
    + destruct d as [[n|]|n]; [|intros ? ? ? []|intros; assumption].
      destruct Home as (_ & Only & _). intros y Class _ [Eq|[]]. subst y. specialize (Only _ Class). destruct (temp_is_w _ _); discriminate.
    + unfold top_link at 1. rewrite Thread,<- Parent. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Head. exact Head.
    + intros Meta Active. destruct d as [n|n].
      * apply SelectRetained.at_cut; [exact Empty|]. apply (in_body w md c next v K ro (fun n => Point n None)). exact Active.
      * split; [exact Active|]. eexists. split; [exact Read|]. rewrite (Shadow n eq_refl).
        eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|exact Meta].
  - intro Has. exact (False_rect _ (Has Objects)).
  - now apply SelectBank.resume.
Qed.
End Finish.

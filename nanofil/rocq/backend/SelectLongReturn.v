(** A local callee returns two longs in RDX and RCX. The caller
    resumes with both values in its located store before either
    machine move writes a destination. *)
From Stdlib Require Import List String ZArith Relations Lia.
From Backend Require SelectNumericReturn SelectTuple.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AllocatedHome
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64Xmm Amd64File Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectCall SelectStack SelectResult
  SelectImportLane SelectDriver SelectInv SelectRelease SelectReservation SelectSpill SelectLanes.
From Backend Require SelectRuntime SelectRetained SelectForwardTrace LocatedReplay SelectMapLocal.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section CallerMode.
Context {allow_locals : bool}.

Section Return.
Context {result : FileCall.exit_contract}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.
Theorem nested_longs_by (route : routing a) (LocalExit : SelectCall.local_exit result) c inner pc u resume f st b src arg prefix lf cs m fuel caller d e rc links K ro arrays x y :
  let s := call_machine inner in let pd := mkPending (binding_of caller (Longs d e)) None in
  let fr := mkLFrame f st [] None (Exec b prefix (JRets [src;arg])) in
  let l := mkLConfig fr ((lf,pd)::cs) m fuel in
  let ret := mkLConfig (mkLFrame f st [] None (Exec b [] (JRets [src;arg]))) ((lf,pd)::cs) m fuel in
  let lines := rejump_lines rc b None (EJumpPlain (PReturnTyped [L;L] [src;arg])) in
  stays_on route lines -> program_ok md ge -> local_path ge lo [] l ret ->
  balance w allow_locals c lf cs m -> saved_locals md c lf cs ->
  SelectRuntime.ready w md c -> returns_outside a c /\ services route w md c ->
  (exists entry, label_pc (output_lines os) (call_label c) = Some entry) ->
  reached md ge c l -> LocatedReplay.replay md ge c l -> backed c u -> SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectRuntime.origin_links w rt -> SelectMapLocal.return_map w K m (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  saved_continuation md os a (call_machine inner) (packet_bytes inner) lf cs m fuel caller (Longs d e) resume -> frame_ready (mkLConfig lf cs m fuel) ->
  (exists parent before rest, suspended md (call_machine c) cs parent before rest caller s s /\
    rc_framed caller = true /\ frame_link caller parent <> 0 /\ backed c before /\
    active_frame w md os a c parent (mkLConfig lf cs m fuel) before) ->
  callers_linked w (call_machine c) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  chain md (call_machine c) ((lf,pd)::cs) s u links -> borrowed c inner ->
  frame rc s u -> exit_area rc s u -> (stack (call_machine c) + 8 <= tls s \/ tls s + 24 <= stack s) ->
  fn_ret f = RTuple [L;L] -> input_word false rc s u (view (lo_place lo f) st) src x ->
  input_word false rc s u (view (lo_place lo f) st) arg y ->
  lines <> [] -> Amd64LoopGuard.placed_at (output_lines os) pc lines ->
  (forall j, (pc < j < pc + List.length lines)%nat -> cuts os md j = false) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) (region_post m (rep os md (inv_by w md os a ge allow_locals route))) c false l pc u.
Proof.
  intros s pd fr l ret lines Stay Program Local Bank SavedLF Ready External Origin Path Replay Map Roots Parents Origins Slots Free
    (Objects & Suffix & Window & Site & Point & Address & Room & Stack & pl & Plan & Ctx & Dst & Dst' & Ne)
    Control (parent & before & rest & Suspended & Framed & NZ & Back & Old) Child Limit Chain Borrow Frame Area Apart Ret Word Word' Nonempty Here Interior.
  pose proof Program as (Valid & Plain & Keep & Env).
  destruct (here _ _ _ _ _ _ _ _ Old) as (q & r & A & B & Body). cbn [lc_frame lf_fn] in A,B.
  rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  pose proof (local_run _ _ _ _ _ Local) as Skip.
  assert (At : reached md ge c ret).
  { destruct Path as (z & init & first & Neg & Start & Reach). exists z,init,first. split; [exact Neg|].
    split; [exact Start|eapply append_core; eassumption]. }
  assert (Run : fragment result a inner ge lo
      (fun dst next v => dst = Some (Resume resume) /\ region_post m (rep os md (inv_by w md os a ge allow_locals route)) c next resume v) lines pc l u).
  { unfold lines. rewrite SelectNumericReturn.emitted by reflexivity.
    refine (SelectNumericReturn.move_number inner a ge lo rc f st _ l l pc L src x false false u _ eq_refl Word (proj1 Frame) (rt_refl _ _ _) _).
    intro i. refine (SelectNumericReturn.move_number inner a ge lo rc f st _ l ret i L arg y true false _ _ eq_refl
      (SelectNumericReturn.still_readable _ _ _ _ _ _ _ L x eq_refl Word') (proj1 Frame) Skip _).
    intro j. eapply numeric_exit; [apply SelectNumericReturn.intact,SelectNumericReturn.intact; exact Frame|destruct Area; constructor; assumption|exact Address|].
    intros v Same Bytes Clear D C _ SP BP Top Regs. fold s in Bytes.
    change (mapped v = mapped u) in Same.
    change (forall q, q < tls s + 16 \/ tls s + 24 <= q -> bytes v q = bytes u q) in Bytes.
    set (pm := lo_place lo (lf_fn lf)).
    destruct (replace_cell (refresh (lf_store lf) v) (pm_home pm d) (CWord (WInt (get_reg S64 RDX v)))) as (mid & Other & Cell).
    destruct (replace_cell mid (pm_home pm e) (CWord (WInt (get_reg S64 RCX v)))) as (out & Other' & Cell').
    pose proof Dst as (_ & Class & Only & _). pose proof Dst' as (_ & Class' & Only' & _).
    set (next := mkLConfig (with_store lf out) cs m fuel).
    assert (Step : lstep ge lo ret next).
    { refine (SelectTuple.bind_two ge (Abi.module_symbols md) f st b src arg lf cs m fuel d e L L
        (WInt (get_reg S64 RDX v)) (WInt (get_reg S64 RCX v)) v out Ret _ _ _ _ Class Only Class' Only' _ _ _).
      - change (get_reg S64 RDX v = wrap S64 (wrap S64 (wrap S64 x))) in D.
        rewrite D,!wrap_wrap. exact (input_value _ _ _ ge _ _ _ false Word).
      - change (get_reg S64 RCX v = wrap S64 (wrap S64 (wrap S64 y))) in C.
        rewrite C,!wrap_wrap. exact (input_value _ _ _ ge _ _ _ false Word').
      - cbn [word_at_class]. rewrite Z.mod_small by apply (get_reg_range S64). reflexivity.
      - cbn [word_at_class]. rewrite Z.mod_small by apply (get_reg_range S64). reflexivity.
      - change (read_temp pm out d L = Some (WInt (get_reg S64 RDX v))). unfold read_temp. rewrite Other' by exact Ne. now rewrite Cell.
      - change (read_temp pm out e L = Some (WInt (get_reg S64 RCX v))). unfold read_temp. now rewrite Cell'.
      - intros h Hd He. now rewrite Other',Other. }
    assert (Live : reached md ge c next).
    { destruct At as (n & init & first & Neg & Start & Reach). exists n,init,first. split; [exact Neg|].
      split; [exact Start|eapply append_core; [exact Reach|now apply rt_step]]. }
    assert (Private : private_change (call_machine c) u v).
    { intros q Away. split; [|now rewrite Same]. destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS). apply Bytes. rewrite TLS. lia. }
    assert (Fresh : forall h, let t := released (packet_bytes inner) h v in
      active_frame w md os a c parent (mkLConfig (with_store lf (refresh (lf_store lf) t)) cs m fuel) t).
    { intros h t. refine (restore_parent w md os a c s parent before lf cs m fuel caller pl rest u t _ pd links
        Ready Chain Child Limit Apart Suspended Plan Ctx Framed NZ Back _ _ _ Old _).
      - unfold backed,t. rewrite released_map,Same. exact Map.
      - unfold private_change,t. rewrite released_bytes,released_map. exact Private.
      - unfold t. rewrite released_bytes. exact Bytes.
      - exists pl,caller. split; [exact Plan|]. split; [exact Ctx|].
        exact (released_body md (call_machine c) lf cs s v parent rest pl caller before (packet_bytes inner) h
          Suspended ltac:(intros q Range; rewrite Bytes by lia; exact (suspended_stack _ _ _ _ _ _ _ _ Chain q Range))
          Plan Ctx Body BP Top Regs SP (proj1 Room) Stack). }
    pose proof (SelectForwardTrace.caller_cut _ _ _ _ _ _ _ _ _ _ Valid Plain Keep Env Ready Path) as Empty.
    assert (Restored : SelectRetained.resident w md c next v /\ SelectLocalState.live w md c next v).
    { pose proof Suspended as (Tail & _ & _ & _ & _ & TLS & Link & _).
      assert (Head : top_link s s = frame_link caller parent).
      { unfold top_link at 1. rewrite TLS. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Link. exact Link. }
      refine (return_roots w md ge allow_locals c s parent u v caller pl pd [] lf cs m fuel out (mkLFrame f st [] None (Exec b [] (JRets [src;arg]))) K ro arrays links
        Valid Plain Keep Env Ready At Step Chain Parents ltac:(destruct Roots; constructor; assumption)
        (fun Top' Meta => SelectMapLocal.unlink_map _ _ _ _ _ _ _ Slots Top' Meta Same Bytes) Free SavedLF Bank Plan Ctx Framed _ Point Head
        (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Tail))) Apart Same Private ltac:(intros; apply Bytes; lia) _ _).
      - intros n Cl _ [Eq|[Eq|[]]]; subst n; [specialize (Only _ Cl)|specialize (Only' _ Cl)]; discriminate.
      - exists (released (packet_bytes inner) (fun _ => false) v). split; [|split; [apply released_bytes|apply released_reg; discriminate]].
        destruct (here _ _ _ _ _ _ _ _ (Fresh (fun _ => false))) as (q & r & P & Q & Body').
        cbn [lc_frame with_store lf_fn] in P,Q. rewrite Plan in P. injection P as <-. rewrite Ctx in Q. injection Q as <-.
        exact (body_frame _ _ _ _ _ Body').
      - intros _ Active. apply SelectRetained.at_cut; [exact Empty|]. eapply in_body; [exact (fun n => Point n None)|exact Active]. }
    destruct Restored as [Resident Alive].
    exists next. split; [now apply rt_step|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Site|].
    constructor; try assumption.
    - exact (replay_one _ _ _ _ _ _ Program Ready (replay_local _ _ _ _ _ _ _ Program Ready Replay Local) Step eq_refl).
    - unfold backed. now rewrite Same.
    - refine (resuming w md os a c next resume v caller (Longs d e) Suffix _ Point). split; [exact Control|].
      exists (packet_bytes inner). split; [exact Room|]. split; [exact Window|]. intro h. split; [now rewrite released_reg by discriminate|].
      refine (SelectTuple.save_both w md os a ge c lf cs m fuel parent caller pl v _ d e mid out Alive Program Ready Origins
        (proj1 (reached_ready _ _ _ _ _ Valid Plain Keep Env Ready Live)) Control Empty Plan Ctx (Fresh h) _ Resident
        (released_bytes _ _ _) (released_map _ _ _) (released_reg _ _ _ S64 RBP ltac:(discriminate)) Dst Dst' Ne _ _ Other' _).
      + unfold backed. now rewrite released_map,Same.
      + unfold released. destruct (packet_bytes inner >? 0); exact Other.
      + rewrite released_reg by discriminate. exact Cell.
      + rewrite released_reg by discriminate. exact Cell'.
    all: exact Bank. }
  pose proof (nested_fragment LocalExit md c inner _ _ _ a ge lo _ lines pc l u resume Chain Borrow
    Address Run) as Whole.
  destruct lines; [contradiction|].
  refine (segment_local route c ge lo (cuts os md) (region_post m (rep os md (inv_by w md os a ge allow_locals route)))
    _ _ l _ _ _ _ _ Stay (rt_refl _ _ _) Here eq_refl Interior Whole).
  intros dst next v j Reach (-> & Done) Target. change (j = resume) in Target. subst j. split; [|exact Done].
  destruct Suffix as (item & Y & InR & _). apply existsb_exists. exists item. split; [exact Y|].
  apply existsb_exists. exists resume. split; [now right|apply Nat.eqb_refl].
Qed.
End Return.
End CallerMode.

(** The prologue sets the [[origin]] when it links a [[frame]].
    The code for an atomic pointer store relies on this origin
    when it calls the runtime. We show where the link occurs
    in the allocated code and how it updates the frame chain. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Emit Regs Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Layout
  Amd64Checks Amd64Flow Amd64Reload Amd64Origin Amd64Access Amd64Callee
  Amd64Survives.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Linking the frame

    The prologue has already established the frame pointer and
    placed the thread in `%rdi`. The next instructions copy the
    previous top of the frame chain, set the origin and publish
    the new record to the thread. *)

(** On a failure path the address and lower bound must stay in
    their registers. The failure block uses a different pair. *)
Definition link_arg (panic : bool) := if panic then "rsi" else "rdi".
Definition link_tmp (panic : bool) := if panic then "rdx" else "rax".
Definition thread_reg (panic : bool) := if panic then RSI else RDI.
Definition scratch_reg (panic : bool) := if panic then RDX else RAX.

Definition link_lines cx panic :=
  let tr := link_arg panic in
  let tmp := link_tmp panic in
  [ins "mov" "q" [mem thread_top_frame tr; reg tmp];
   ins "mov" "q" [reg tmp; mem (- cx_base cx) "rbp"];
   ins "lea" "q" [rip (origin_label (cx_name cx) "c"); reg tmp];
   ins "mov" "q" [reg tmp; mem (eight - cx_base cx) "rbp"];
   ins "lea" "q" [mem (- cx_base cx) "rbp"; reg tmp];
   ins "mov" "q" [reg tmp; mem thread_top_frame tr]].

Local Lemma link_entry cx : link_lines cx false =
  [ins "mov" "q" [mem thread_top_frame "rdi"; reg "rax"];
   ins "mov" "q" [reg "rax"; mem (- cx_base cx) "rbp"]]
  ++ origin_store cx "c" ++
  [ins "lea" "q" [mem (- cx_base cx) "rbp"; reg "rax"];
   ins "mov" "q" [reg "rax"; mem thread_top_frame "rdi"]].
Proof. reflexivity. Qed.

Lemma entry_links rc p :
  rc_framed rc = true ->
  exists pre post, rentry_lines rc p = pre ++ link_lines (rc_cx rc) false ++ post.
Proof.
  intro Frame. unfold rentry_lines. rewrite Frame, link_entry.
  rewrite !app_assoc.
  match goal with
  | |- context [?start ++ [ins "mov" "q" [mem thread_top_frame "rdi"; _]; _]] =>
      exists start; generalize start
  end.
  intro start. rewrite <- !app_assoc. eexists. reflexivity.
Qed.

Definition record_address cx s := regs s RBP - cx_base cx.
Definition top_address thread := thread + thread_top_frame.

(** The thread's top word lies outside the new stack frame. *)
Definition top_access cx s thread :=
  0 <= top_address thread < size_modulus S64 /\
  accessible S64 (top_address thread) s = true /\
  (top_address thread + 8 <= regs s RBP - cx_size cx \/
   regs s RBP <= top_address thread).

Definition link_bytes cx s thread origin :=
  let top := top_address thread in
  let fp := record_address cx s in
  let m := write_at S64 (bytes s) fp (read_at S64 (bytes s) top) in
  write_at S64 (write_at S64 m (origin_address cx s) origin) top fp.

(** Walking from the thread visits the new record, then the
    previous top. The origin belongs to the new record. *)
Definition linked_frame cx s t thread origin :=
  regs t RBP = regs s RBP /\ mapped t = mapped s /\
  bytes t = link_bytes cx s thread origin /\
  read_at S64 (bytes t) (top_address thread) = record_address cx t /\
  read_at S64 (bytes t) (record_address cx t) = read_at S64 (bytes s) (top_address thread) /\
  read_at S64 (bytes t) (origin_address cx t) = origin.

Local Lemma parent_operand cx s :
  frame_encodable cx -> frame_placed cx s -> origin_layout cx ->
  memory_operand (mem (- cx_base cx) "rbp") = Some (mkAddress RBP (- cx_base cx)) /\
  effective_address (mkAddress RBP (- cx_base cx)) s = record_address cx s /\
  accessible S64 (record_address cx s) s = true /\
  0 <= record_address cx s < size_modulus S64.
Proof.
  intros Enc [Frame Map] [Base _]. unfold frame_encodable in Enc.
  unfold record_address. split.
  - assert (Fit : fits_signed S32 (- cx_base cx) = true).
    { apply fits_signed_iff. change (-2147483648 <= - cx_base cx < 2147483648). lia. }
    unfold memory_operand, mem. change (register "rbp") with (Some (S64,RBP)).
    now rewrite Fit.
  - split.
    + unfold effective_address, get_reg. cbn [address_base address_displacement].
      rewrite (wrap_small S64 (regs s RBP)) by lia. apply wrap_small. lia.
    + split; [|lia]. apply all_mapped_spec. intros i I. apply Map. cbn in I. lia.
Qed.

Local Lemma link_reads cx s t thread origin :
  origin_layout cx -> top_access cx s thread ->
  0 <= record_address cx s < size_modulus S64 ->
  0 <= origin < size_modulus S64 ->
  regs t RBP = regs s RBP -> mapped t = mapped s ->
  bytes t = link_bytes cx s thread origin ->
  linked_frame cx s t thread origin.
Proof.
  intros [Base _] [_ [_ Apart]] Range O BP Map Bytes.
  split; [exact BP|]. split; [exact Map|]. split; [exact Bytes|].
  rewrite Bytes. unfold link_bytes, origin_address, record_address, eight. rewrite BP.
  split.
  - rewrite read_write_at_same. now apply wrap_small.
  - split.
    + do 2 rewrite read_write_at_apart by (change (Z.of_nat (size_bytes S64)) with 8; lia).
      rewrite read_write_at_same. apply wrap_small, read_at_range.
    + rewrite read_write_at_apart by (change (Z.of_nat (size_bytes S64)) with 8; lia).
      rewrite read_write_at_same. now apply wrap_small.
Qed.

Local Lemma link_store rt h panic d b a addr s n :
  memory_operand (mem d b) = Some a -> effective_address a s = addr ->
  accessible S64 addr s = true -> get_reg S64 (scratch_reg panic) s = n ->
  flow_step rt h (ins "mov" "q" [reg (link_tmp panic); mem d b]) s =
    Some (None,set_bytes (write_at S64 (bytes s) addr n) s,[]).
Proof.
  intros Mem Addr Map Val.
  assert (D : decode_line (ins "mov" "q" [reg (link_tmp panic); mem d b]) =
              Some (IStore S64 (scratch_reg panic) a)).
  { change (decode_move S64 (reg (link_tmp panic)) (mem d b) =
            Some (IStore S64 (scratch_reg panic) a)).
    unfold decode_move. rewrite Mem. destruct panic; reflexivity. }
  unfold flow_step. cbn [check_step ins]. rewrite D. cbn [step].
  now rewrite Addr, Map, Val.
Qed.

(** Both paths copy the parent before they overwrite the thread's
    top word. The only register they change is their scratch register. *)
Theorem link_correct rt hs cx s thread origin panic :
  frame_encodable cx -> frame_placed cx s -> origin_layout cx ->
  call_origin rt cx origin -> get_reg S64 (thread_reg panic) s = thread ->
  top_access cx s thread ->
  exists t, run_flow rt hs (link_lines cx panic) s = Some (None,t,[]) /\
    linked_frame cx s t thread origin /\
    (forall g, g <> scratch_reg panic -> regs t g = regs s g).
Proof.
  intros E F L [Resolved Range] Thread Top.
  destruct Top as [TopR [Map Apart]].
  set (old := read_at S64 (bytes s) (top_address thread)).
  set (fp := record_address cx s).
  set (u := set_reg S64 (scratch_reg panic) old s).
  set (v := set_bytes (write_at S64 (bytes s) fp old) u).
  set (w := set_reg S64 (scratch_reg panic) origin v).
  set (x := set_bytes (write_at S64 (bytes v) (origin_address cx s) origin) w).
  set (y := set_reg S64 (scratch_reg panic) fp x).
  set (t := set_bytes (write_at S64 (bytes x) (top_address thread) fp) y).
  assert (T : effective_address (mkAddress (thread_reg panic) thread_top_frame) s =
              top_address thread).
  { unfold effective_address. cbn [address_base address_displacement].
    rewrite Thread. now apply wrap_small. }
  assert (Load : flow_step rt (hs O)
      (ins "mov" "q" [mem thread_top_frame (link_arg panic); reg (link_tmp panic)]) s =
      Some (None,u,[])).
  { assert (D : decode_line (ins "mov" "q"
        [mem thread_top_frame (link_arg panic); reg (link_tmp panic)]) =
        Some (ILoad S64 (mkAddress (thread_reg panic) thread_top_frame) (scratch_reg panic)))
      by (destruct panic; reflexivity).
    unfold flow_step. cbn [check_step ins]. rewrite D. cbn [step]. now rewrite T, Map. }
  destruct (parent_operand cx s E F L) as [Mem [Addr [Access Bound]]].
  assert (Parent : flow_step rt (hs 1%nat)
      (ins "mov" "q" [reg (link_tmp panic); mem (- cx_base cx) "rbp"]) u =
      Some (None,v,[])).
  { apply (link_store _ _ panic _ _ _ fp u old Mem).
    - destruct panic; exact Addr.
    - exact Access.
    - unfold u. rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range. }
  assert (Symbol : flow_step rt (hs 2%nat)
      (ins "lea" "q" [rip (origin_label (cx_name cx) "c"); reg (link_tmp panic)]) v =
      Some (None,w,[])).
  { change (symbolic_address rt (origin_label (cx_name cx) "c") (link_tmp panic) v =
            Some (None,w,[])).
    unfold symbolic_address. rewrite Resolved. destruct panic; reflexivity. }
  destruct (origin_operand cx s E F L) as [OMem [OAddr OAccess]].
  assert (Origin : flow_step rt (hs 3%nat)
      (ins "mov" "q" [reg (link_tmp panic); mem (eight - cx_base cx) "rbp"]) w =
      Some (None,x,[])).
  { apply (link_store _ _ panic _ _ _ (origin_address cx s) w origin OMem).
    - destruct panic; exact OAddr.
    - exact OAccess.
    - unfold w. rewrite get_set_reg_same by reflexivity. now apply wrap_small. }
  assert (Lea : flow_step rt (hs 4%nat)
      (ins "lea" "q" [mem (- cx_base cx) "rbp"; reg (link_tmp panic)]) x =
      Some (None,y,[])).
  { assert (Eval : flow_step rt (hs 4%nat)
          (ins "lea" "q" [mem (- cx_base cx) "rbp"; reg (link_tmp panic)]) x =
            match memory_operand (mem (- cx_base cx) "rbp") with
            | Some a => Some (None,set_reg S64 (scratch_reg panic) (effective_address a x) x,[])
            | None => None end) by (destruct panic; reflexivity).
    rewrite Eval, Mem. unfold y, fp. rewrite <- Addr. destruct panic; reflexivity. }
  assert (Publish : flow_step rt (hs 5%nat)
      (ins "mov" "q" [reg (link_tmp panic); mem thread_top_frame (link_arg panic)]) y =
      Some (None,t,[])).
  { apply (link_store _ _ panic _ _ (mkAddress (thread_reg panic) thread_top_frame)
              (top_address thread) y fp).
    - destruct panic; reflexivity.
    - destruct panic; exact T.
    - exact Map.
    - unfold y. rewrite get_set_reg_same by reflexivity. now apply wrap_small. }
  exists t. split.
  - unfold run_flow, link_lines. cbn [forward].
    rewrite Load, Parent, Symbol, Origin, Lea, Publish. reflexivity.
  - split.
    + apply link_reads; [exact L|exact (conj TopR (conj Map Apart))|exact Bound|exact Range| | |];
        destruct panic; reflexivity.
    + intros g G. unfold t, y, x, w, v, u. cbn [set_bytes regs].
      do 3 (rewrite regs_set_reg_other by exact G; cbn [set_bytes regs]). reflexivity.
Qed.

(** The allocation check guarantees the link occurs before a
    store that can call the runtime. In particular the atomic
    helper uses the origin in this frame. *)
Theorem allocated_pointer_entry sy f p code b side n rights al off v dest effects :
  let pi := PInst (FFused (aligned_check side n rights al)
                   (AStorePointer off v (AtValue (Tmp dest)) effects)) in
  function_code_allocated sy f p = Some code ->
  In b (pl_blocks p) -> In pi (pb_insts b) ->
  (In AuxEnsure effects \/ In AtomicWrite effects) ->
  exists rc i pre mid post,
    code = pre ++ link_lines (rc_cx rc) false ++ mid ++
           reinst_lines rc (pb_label b) (EPlain i pi) ++ post /\
    (locals_sized p -> slots_laid_out (rc_cx rc) /\ origin_layout (rc_cx rc)) /\
    rc_framed rc = true /\ survives_call rc dest /\ source_survives_call rc v.
Proof.
  intros pi Run Block Inst Calls.
  destruct (allocated_pointer_store_survives sy f p code b side n rights al off v dest effects
              Run Block Inst Calls)
    as [rc [i [start [body [post [Eq [Layout [Frame Saved]]]]]]]].
  destruct (entry_links rc (entry_plan f p) Frame) as [pre [rest Link]].
  exists rc, i, (start ++ pre), (rest ++ body), post.
  split; [|split; [exact Layout|now split]]. rewrite Eq, Link. now rewrite !app_assoc.
Qed.

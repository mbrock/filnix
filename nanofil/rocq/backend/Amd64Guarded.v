(** A failed [[check]] must skip the whole access, even if an
    instruction in the access could read memory without changing
    any observable result. A successful check must authorize the
    exact address, byte count, [[rights]] and alignment of the
    operation that follows it.

    We split the emitted lines where the raw access begins. The
    machine reaches that boundary with the checked pointer in its
    registers or jumps past every line of the access. The second
    case needs no assumptions about the runtime helpers. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Layout EmitOps EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Access Amd64Flow Amd64Covering
  Amd64Failure Amd64FailAccess Amd64ReusedCheck Amd64AllocatedHome Amd64AllocatedCheck
  Amd64AllocatedPointerLoad Amd64AllocatedPointerStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Labels inside the access

    A jump skips all lines up to its target. None of the labels
    inside a raw access can name the shared failure block. This
    holds even for operations whose success path we have yet to
    model, such as compare and exchange. *)

Local Lemma avoids_app dst xs ys :
  avoids dst (xs ++ ys) = avoids dst xs && avoids dst ys.
Proof. unfold avoids. apply forallb_app. Qed.

Local Lemma avoids_read dst rc v k r :
  avoids dst (rload rc v k r) = true.
Proof.
  unfold rload, with_slot. destruct v as [x|n|g], (class_half k) as [[]|]; try reflexivity.
  all: try solve [destruct (nm_find x (rc_reg rc)), (slot (rc_cx rc) (KTmp x)); reflexivity].
  all: unfold load_const_reg; repeat match goal with
       | |- context [if ?c then _ else _] => destruct c
       end; reflexivity.
Qed.

Local Lemma avoids_write dst rc d r :
  avoids dst (rstore_key rc r (KTmp d)) = true.
Proof.
  unfold rstore_key. destruct (nm_find d (rc_reg rc)); [reflexivity|].
  apply Amd64FailAccess.avoids_save.
Qed.

Local Lemma avoids_read_access dst rc t k d :
  avoids dst (rraw_load rc t k d) = true.
Proof.
  destruct t; cbn [rraw_load].
  all: try solve [destruct (load_op _ _) as [[[o suf] r]|]; [|reflexivity];
    destruct (nm_find d (rc_reg rc)); [reflexivity|];
    now rewrite avoids_app, Amd64FailAccess.avoids_save].
  unfold x87_pop, with_slot. destruct (slot (rc_cx rc) (KTmp d)); reflexivity.
Qed.

Local Lemma avoids_write_access dst rc w v :
  avoids dst (rraw_store rc w v) = true.
Proof.
  destruct v as [x|n|g], w; cbn [rraw_store width_value_class width_suffix]; try reflexivity.
  all: try solve [unfold x87_push, with_slot; destruct (slot (rc_cx rc) (KTmp x)); reflexivity].
  all: repeat match goal with
       | |- context [match nm_find ?x ?m with _ => _ end] => destruct (nm_find x m)
       | |- context [match integer_immediate ?b ?n with _ => _ end] => destruct (integer_immediate b n)
       end; try reflexivity; now rewrite avoids_app, avoids_read.
Qed.

Local Lemma avoids_exchange dst rc t k d e n :
  avoids dst (rraw_cas rc t k d e n) = true.
Proof.
  destruct t as [| |nt]; cbn [rraw_cas cas_operand].
  - rewrite !avoids_app, !avoids_read, avoids_write. reflexivity.
  - destruct k; try reflexivity.
    unfold rlower_load, rflight_store.
    rewrite !avoids_app, !avoids_read, !Amd64FailAccess.avoids_lower, Amd64PointerCheck.avoids_slot_load,
      avoids_write, Amd64FailAccess.avoids_save. reflexivity.
  - destruct nt; cbn [cas_operand]; rewrite !avoids_app, !avoids_read, avoids_write;
      destruct k; reflexivity.
Qed.

Lemma skips_access rc b i p ac n rights al :
  supported_check n al -> access_place ac = AtValue (Tmp p) ->
  avoids (failure_label_aligned (rc_cx rc) n rights al) (rraw_access rc b i ac) = true.
Proof.
  intros Span Place.
  destruct ac as [d k t off dst|w off v dst|d off es dst|off v dst es|dst|d k t off dst e x];
    cbn [access_place] in Place; subst dst.
  - apply avoids_read_access.
  - apply avoids_write_access.
  - exact (avoids_allocated_pointer_load rc b i p d es n rights al Span).
  - exact (avoids_allocated_pointer_store rc b i p v es n rights al Span).
  - reflexivity.
  - apply avoids_exchange.
Qed.

(** ## The boundary of the raw access

    The backend tests a span that can be wider than the operand.
    The [[validator]] relates the permission for that span to
    the one that the raw instruction needs. We require permission
    for the operand at the address in the machine register. *)

Definition authorized m c x need t :=
  let '(size,align) := Validate.access_size_align x in
  access_res m (get_reg S64 RAX t) c size need align = Some ok.

Lemma authorized_operand m a c n rights al x need t :
  covers_operand x need n rights al -> get_reg S64 RAX t = a ->
  access_res m a c n rights al = Some ok -> authorized m c x need t.
Proof.
  intros Cover Address Pass.
  assert (Positive : 0 < snd (Validate.access_size_align x)).
  { destruct x as [[]|[]| |[| |[]]]; reflexivity. }
  unfold covers_operand in Cover. unfold authorized. rewrite Address.
  destruct (Validate.access_size_align x) as [size align].
  cbn [fst snd] in Positive, Cover. destruct Cover as [Size [Allow Div]].
  exact (access_in_span _ _ _ _ _ _ _ _ _ Size Allow Positive Div Pass).
Qed.

(** The branch on failure skips even an access with internal
    labels and calls. The equality on success keeps the precise
    continuation, including the choices of undefined flags. *)
Definition guarded rt hs s prefix raw failure m a base c n rights al x need :=
  exists t, scratch_only s t /\ bytes t = bytes s /\
    get_reg S64 RAX t = a /\ get_reg S64 RCX t = base /\
    match access_res m a c n rights al with
    | Some (RVal _) =>
        run_flow rt hs prefix s = Some (None,t,[]) /\
        authorized m c x need t /\
        run_flow rt hs (prefix ++ raw) s = run_flow rt (advance hs prefix) raw t
    | Some (RTrap _) =>
        run_flow rt hs prefix s = Some (Some failure,t,[]) /\
        avoids failure raw = true /\
        run_flow rt hs (prefix ++ raw) s = Some (Some failure,t,[])
    | _ => False
    end.

Local Lemma guarded_after rt hs cx s prefix raw m a base c n rights al x need :
  let failure := failure_label_aligned cx n rights al in
  covers_operand x need n rights al ->
  (exists t, scratch_only s t /\ bytes t = bytes s /\
    get_reg S64 RAX t = a /\ get_reg S64 RCX t = base /\
    match access_res m a c n rights al with
    | Some (RVal _) => run_check hs prefix s = Some (None,t)
    | Some (RTrap _) => run_check hs prefix s = Some (Some failure,t)
    | _ => False
    end) ->
  avoids failure prefix = true -> avoids failure raw = true ->
  guarded rt hs s prefix raw failure m a base c n rights al x need.
Proof.
  intros failure Cover [t [Keep [Bytes [A [B Run]]]]] Prefix Access.
  exists t. split; [exact Keep|]. split; [exact Bytes|]. split; [exact A|]. split; [exact B|].
  destruct (access_res m a c n rights al) as [[[]|why|why]|] eqn:Verdict; try contradiction.
  - pose proof (checked_flow rt _ _ _ _ Run) as Pass.
    split; [exact Pass|]. split; [eapply authorized_operand; eassumption|].
    rewrite run_flow_app, Pass, record_empty. reflexivity.
  - pose proof (checked_exit rt _ _ _ _ _ Run Prefix) as Jump.
    split; [exact Jump|]. split; [exact Access|]. eapply flow_exit; eassumption.
Qed.

Theorem guarded_span rt hs cx s prefix raw m a base c n rights al x need :
  let failure := failure_label_aligned cx n rights al in
  covers_operand x need n rights al ->
  span_run cx s m prefix a base c n rights al hs ->
  avoids failure prefix = true -> avoids failure raw = true ->
  guarded rt hs s prefix raw failure m a base c n rights al x need.
Proof.
  intros failure Cover [t [Keep [Bytes [A [B Run]]]]] Prefix Access.
  refine (guarded_after rt hs cx s prefix raw m a base c n rights al x need
    Cover _ Prefix Access).
  exists t. split; [exact Keep|]. split; [exact Bytes|]. split; [exact A|]. split; [exact B|].
  destruct (access_res m a c n rights al) as [[[]|why|why]|]; try exact Run. exact (proj1 Run).
Qed.

(** ## The check in isolation

    The machine needs the two pointer words and the object header
    to decide whether to enter the access. We do not require even
    one byte of the payload to be mapped at this point. A null
    capability needs no mapped header either. *)

Definition guard_lines cx side n rights al :=
  heap_check cx (aligned_check side n rights al) (mkKind n (rights_write rights) al).

Inductive guard_input s m : Z -> cap -> Prop :=
| GuardNull : guard_input s m 0 CNone
| GuardObject base r ro : header_at s (addr base) r ro ->
    object_region base (m_regions m) = Some r -> guard_input s m (addr base) (object_cap base ro).

Lemma guard_decides cx s m a base c side n rights al :
  supported_check n al -> guard_input s m base c ->
  get_reg S64 RAX s = a -> get_reg S64 RCX s = base -> prior_access side m a c n ->
  exists pass, access_decision (access_res m a c n rights al) = Some pass /\
    decides (guard_lines cx side n rights al) s (failure_label_aligned cx n rights al) pass.
Proof.
  intros Span Input Address Lower Prior. destruct Input as [|base r ro Header Region].
  - destruct side as [bd|].
    + destruct Prior as [before [old [span [r [align [delta [Pass _]]]]]]]. discriminate.
    + exists false. split; [reflexivity|]. now apply null_check_fails.
  - exact (aligned_decides cx s m a base r ro side n rights al Address Header Region Span Prior).
Qed.

Theorem guarded_registers rt hs cx s raw m a base c side n rights al x need :
  let prefix := guard_lines cx side n rights al in
  let failure := failure_label_aligned cx n rights al in
  supported_check n al -> covers_operand x need n rights al ->
  guard_input s m base c -> get_reg S64 RAX s = a -> get_reg S64 RCX s = base ->
  prior_access side m a c n -> avoids failure raw = true ->
  guarded rt hs s prefix raw failure m a base c n rights al x need.
Proof.
  intros prefix failure Span Cover Input A B Prior Skip.
  refine (guarded_after rt hs cx s prefix raw m a base c n rights al x need Cover _ _ Skip).
  - destruct (guard_decides cx s m a base c side n rights al Span Input A B Prior)
      as [pass [Verdict Run]].
    destruct (Run hs) as [t [Next [Bytes [Map Reg]]]].
    exists t. split; [split; [exact Map|intros; now apply Reg]|].
    split; [exact Bytes|]. split; [unfold get_reg; now rewrite Reg by discriminate|].
    split; [unfold get_reg; now rewrite Reg by discriminate|].
    destruct (access_res m a c n rights al) as [[[]|why|why]|]; try discriminate;
      injection Verdict as <-; exact Next.
  - destruct Span as [_ Align].
    destruct Align as [-> | [-> | [-> | ->]]], side as [[]|], rights; reflexivity.
Qed.

(** If the address calculation has its own instruction, the check
    also includes the reload of both words from their allocated
    homes. Here the theorem starts before that reload. *)
Theorem guarded_reload rt hs rc b i p ac s m a base c side n rights al x need :
  let cx := rc_cx rc in
  let prefix := allocated_prefix rc p side n rights al in
  let raw := rraw_access rc b (decimal i) ac in
  let failure := failure_label_aligned cx n rights al in
  supported_check n al -> covers_operand x need n rights al ->
  access_place ac = AtValue (Tmp p) ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m a n base c side ->
  guarded rt hs s prefix raw failure m a base c n rights al x need.
Proof.
  intros cx prefix raw failure Span Cover Place L E F Ptr Obj.
  exact (guarded_span rt hs cx s prefix raw m a base c n rights al x need Cover
    (allocated_checked_span rc s m p a base c side n rights al hs Span L E F Ptr Obj)
    (avoids_allocated_prefix _ _ _ _ _ _ _ Span)
    (skips_access rc b _ p ac n rights al Span Place)).
Qed.

(** A runtime handle has a [[lower]] and a readable header. A program can
    copy its address or change it with pointer arithmetic. Only an operation
    that uses the handle as its original type needs the payload address. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory Ops Semantics.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64File SelectFootprint SelectDataFlags SelectSpanBounds
  SelectFile SelectRep SelectNotFunction EmptyBounds.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition payload v b := read_at S64 (bytes v) (b-8) mod 2^48.

(** The loader can put a library address in the low bits. Other runtime
    handles carry their own address there. *)
Definition header v k b := readable v b /\ b mod 16 = 0 /\
  (k <> DlHandle -> payload v b = b) /\
  Z.land (read_at S64 (bytes v) (b-8)) special_type_mask = special_type k * 2^55.

Definition accepts v k b raw := header v k b /\ raw = payload v b.

Lemma unique_kind v b k h : header v k b -> header v h b -> k = h.
Proof.
  intros (_ & _ & _ & K) (_ & _ & _ & H). rewrite K in H.
  apply special_kind_eqb_eq. unfold special_kind_eqb. apply Z.eqb_eq. lia.
Qed.

Lemma not_data v k b obj ro : header v k b -> ~ header_at (set_reg S64 RCX b v) b obj ro.
Proof.
  intros (_ & _ & _ & Bits) Data. pose proof (data_tag _ _ _ _ Data) as Tag.
  rewrite bytes_set_reg,Bits in Tag. destruct k; discriminate.
Qed.

(** Even type numbers can pass the first byte test. The second byte
    contains the remaining three type bits, so the pair always fails. *)
Lemma flags_reject v k b : header v k b ->
  ((Z.land (read_at S8 (bytes v) (b-2)) 132 =? 0) &&
   (Z.land (read_at S8 (bytes v) (b-1)) 7 =? 0)) = false.
Proof.
  intros (_ & _ & _ & Tag). rewrite <- split_flags. apply Z.eqb_neq.
  apply (f_equal (fun z => Z.shiftr z 48)) in Tag. cbn beta in Tag.
  rewrite Z.shiftr_land,high_flags in Tag. change (Z.shiftr special_type_mask 48) with 1920 in Tag.
  change 1924 with (Z.lor 4 1920). rewrite Z.land_lor_distr_r,Z.lor_eq_0_iff,Tag.
  intros [_ Bad]. destruct k; discriminate.
Qed.

(** The call guard checks the type before comparing the raw address.
    Its caller still has to justify the load of the second header word. *)
Lemma call_rejected {rt code} (a : addresses rt code) c lo l u k :
  let b := get_reg S64 RCX u in header u k b ->
  (forall h, permitted FileCall.owned a lo c l (set_flags h (binary_flags BTest S64 b b) u)
    (ins "mov" "q" [mem (-8) "rcx";reg "rdx"])) ->
  rejected a c lo l u.
Proof.
  intros b ((Range & _ & _ & Map) & _ & _ & Tag) Read.
  unfold rejected. fold b. intros _. split; [lia|]. split; [exact Map|].
  split; [exact Read|]. left. rewrite Tag. destruct k; discriminate.
Qed.

Lemma access_traps k i rs x size r al :
  cap_access_res (Special k i) rs x size r al = Some (RTrap OutOfBounds).
Proof. reflexivity. Qed.

Lemma call_traps ge k i x :
  function_check_res ge (mkPtr x (Special k i)) = Some (RTrap NotAFunction).
Proof. reflexivity. Qed.

(** A [[span_test]] produces zero even when either endpoint wraps. *)
Lemma span v k i x lo hi m : header v k (addr i) ->
  probe v (addr i) x lo hi = 0 /\
  op_res (SpanTest lo hi) W [WPtr (mkPtr x (Special k i))] m = Some (OpRes (RVal (WInt 0)) m).
Proof.
  intros ((_ & _ & End & _) & _). split; [|reflexivity].
  unfold probe. rewrite End,empty_span. now destruct (addr i =? 0).
Qed.

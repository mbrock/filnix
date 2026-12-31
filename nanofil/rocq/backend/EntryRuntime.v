(** A debugger may record only one byte of the collector's marking flag.
    The write barrier reads four. We check that the loader mapped all
    four bytes, without guessing their contents. We also check the
    symbols and function objects that the runtime promises at entry. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Layout Amd64Word Amd64Machine Amd64Step Amd64Flow
  SelectFootprint SelectRuntime.
From Backend Require Amd64Barrier ImageEnvironment ImageRows SelectMapKeep.
From Backend Require Import EntryServices.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A saved caller can supply an anonymous [[origin]]. Only named
    origins have two assembly labels to compare with the loader's table. *)
Definition descriptor rt (row : option (string * string) * Z * Z) :=
  match row with
  | (Some (n,k),o,info) => at_address rt (origin_label n k) o &&
      at_address rt (".L" ++ n ++ "..forigin_" ++ k) info
  | (None,_,_) => true end.

Lemma descriptors w rt : forallb (descriptor rt) (origin_table w) = true <-> origin_links w rt.
Proof.
  rewrite forallb_forall. split.
  - intros All n k o info I. specialize (All _ I). cbn [descriptor] in All.
    now rewrite andb_true_iff,!address_ok in All.
  - intros Links [[[[n k]|] o] info] I; [|reflexivity].
    cbn [descriptor]. rewrite andb_true_iff,!address_ok. now apply Links.
Qed.

Definition marking rt v := match symbol_address rt Amd64Barrier.marking_symbol with
  | Some p => (0 <=? p) && (p <? size_modulus S64) && accessible S32 p v
  | None => false end.

Lemma marking_ok rt v : marking rt v = true <-> exists p,
  symbol_address rt Amd64Barrier.marking_symbol = Some p /\
  0 <= p < size_modulus S64 /\ accessible S32 p v = true.
Proof.
  unfold marking. destruct (symbol_address _ _) as [p|].
  - rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt. split; [now exists p|].
    intros (q & Eq & Range & Read). now injection Eq as <-.
  - split; [discriminate|intros (p & Bad & _); discriminate].
Qed.

(** The header identifies a read-only function object. If the object
    has a [[fast-generic-convention|fast entry]], its address and
    signature must match the loader's record. The runtime must keep
    the generic address stable after this first read. *)
Definition header v b := (16 <=? b) && (b <? 2^48) && (b mod 8 =? 0) &&
  accessible S64 (b-16) v && (word_at v (b-16) =? b) &&
  accessible S64 (b-8) v && (word_at v (b-8) =? b + 131 * 2^48).

Lemma header_ok v b : header v b = true <-> function_header v b.
Proof.
  unfold header,word_at,function_header. rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt,!Z.eqb_eq. tauto.
Qed.

Definition body w rt v n b := match fast_object w n with
  | None => true
  | Some (tag,pc) => at_address rt (impl_symbol tag (name_text n)) pc &&
      (b+24 <=? size_modulus S64) && accessible S64 b v && (word_at v b =? pc) &&
      accessible S64 (b+16) v && (word_at v (b+16) =? tag) && accessible S64 (b+8) v end.

Definition fast_words w rt v n b := forall tag pc,
  fast_object w n = Some (tag,pc) -> symbol_address rt (impl_symbol tag (name_text n)) = Some pc /\
  b+24 <= size_modulus S64 /\ accessible S64 b v = true /\ word_at v b = pc /\
  accessible S64 (b+16) v = true /\ word_at v (b+16) = tag /\ accessible S64 (b+8) v = true.

Lemma body_ok w rt v n b : body w rt v n b = true <-> fast_words w rt v n b.
Proof.
  unfold body,fast_words. destruct (fast_object w n) as [[tag pc]|]; [|split; [intros; discriminate|reflexivity]].
  rewrite !andb_true_iff,address_ok,Z.leb_le,!Z.eqb_eq. split.
  - intros H t p Eq. injection Eq as <- <-. tauto.
  - intro H. specialize (H tag pc eq_refl). tauto.
Qed.

Definition function_at_entry w rt v r := let n := ImageEnvironment.key r in
  match function_lower w n with
  | Some b => at_address rt (function_object_symbol (name_text n)) (b-16) &&
      header v b && body w rt v n b
  | None => true end.

Definition check T w rt v := forallb (descriptor rt) (origin_table w) &&
  at_address rt "filc_free_singleton" (singleton w-16) && marking rt v &&
  forallb (function_at_entry w rt v) (ImageEnvironment.functions T).

(** The inventory lists every name that has a function [[lower]].
    The runtime must still rule out fast entries with no such name.
    A snapshot cannot tell us what a later lookup will return. *)
Record facts w rt v : Prop := {
  origins : origin_links w rt;
  free : symbol_address rt "filc_free_singleton" = Some (singleton w-16);
  flag : exists p, symbol_address rt Amd64Barrier.marking_symbol = Some p /\
    0 <= p < size_modulus S64 /\ accessible S32 p v = true;
  functions : forall n b, function_lower w n = Some b ->
    symbol_address rt (function_object_symbol (name_text n)) = Some (b-16) /\ function_header v b /\
    fast_words w rt v n b
}.

Theorem exact_check T w rt v : function_lower w = ImageEnvironment.lower T ->
  (check T w rt v = true <-> facts w rt v).
Proof.
  intro Table. unfold check. rewrite !andb_true_iff,descriptors,address_ok,marking_ok,forallb_forall.
  split.
  - intros [[[O S] M] All]. constructor; try assumption. intros n b Lower.
    pose proof Lower as Row. rewrite Table in Row. unfold ImageEnvironment.lower in Row.
    destruct (ImageEnvironment.named _ _) as [r|] eqn:E; [|discriminate].
    destruct (ImageRows.named_spec _ _ _ E) as (_ & I & Key). specialize (All _ I).
    unfold function_at_entry in All. rewrite Key,Lower in All.
    rewrite !andb_true_iff,address_ok,header_ok,body_ok in All. tauto.
  - intros [O S M F]. split; [auto|]. intros r _. unfold function_at_entry. cbn zeta.
    destruct (function_lower _ _) as [b|] eqn:Lower; [|reflexivity].
    rewrite !andb_true_iff,address_ok,header_ok,body_ok. specialize (F _ _ Lower). tauto.
Qed.

(** A failed check contradicts the runtime contract for this machine
    state. A successful check says nothing about future helper calls. *)
Theorem required T w rt v m : function_lower w = ImageEnvironment.lower T ->
  honest w rt -> represents_memory w v m -> check T w rt v = true.
Proof.
  intros Table H Rep. apply (exact_check _ _ _ _ Table).
  refine (Build_facts _ _ _ (linked_origins _ _ H) (linked_singleton _ _ H)
    (linked_marking _ _ H v m Rep) _).
  intros n b Lower. destruct (linked_functions _ _ H n b Lower) as [Symbol Header].
  split; [exact Symbol|]. split; [now apply (Header v m)|]. intros tag pc Fast.
  destruct (linked_fast _ _ H n tag pc Fast) as (x & g & Pin & Label & Range & At).
  rewrite Lower in Pin. injection Pin as <-. specialize (At v m Rep). tauto.
Qed.

(** When the runtime preserves the function object, the same three
    words serve every call. We take the generic address from the
    initial machine instead of asking the loader to supply it again. *)
Theorem fast_link w rt v n tag pc : facts w rt v ->
  (forall t m, represents_memory w t m -> metadata_kept w v t) ->
  fast_object w n = Some (tag,pc) -> (exists b, function_lower w n = Some b) ->
  exists b generic, function_lower w n = Some b /\ symbol_address rt (impl_symbol tag (name_text n)) = Some pc /\
    b+24 <= size_modulus S64 /\ forall t m, represents_memory w t m ->
      accessible S64 b t = true /\ word_at t b = pc /\
      accessible S64 (b+16) t = true /\ word_at t (b+16) = tag /\
      accessible S64 (b+8) t = true /\ word_at t (b+8) = generic.
Proof.
  intros Links Keep Fast [b Lower].
  destruct (functions _ _ _ Links n b Lower) as (_ & _ & Body).
  destruct (Body tag pc Fast) as (Symbol & Range & Words).
  exists b,(word_at v (b+8)). refine (conj Lower (conj Symbol (conj Range _))).
  intros t m Rep. assert (Meta : forall x, b <= x < b+24 -> metadata w x).
  { intros x X. right. right. exists n,b. split; [exact Lower|]. right. split; [eauto|exact X]. }
  pose proof (SelectMapKeep.metadata_word w v t (b+16) (Keep t m Rep) ltac:(intros; apply Meta; lia)) as Low.
  pose proof (SelectMapKeep.metadata_word w v t (b+24) (Keep t m Rep) ltac:(intros; apply Meta; lia)) as High.
  destruct (Low S64 b ltac:(lia) ltac:(cbn; lia)) as [P A].
  destruct (High S64 (b+16) ltac:(lia) ltac:(cbn; lia)) as [S B].
  destruct (Low S64 (b+8) ltac:(lia) ltac:(cbn; lia)) as [G C].
  unfold word_at in *. rewrite P,A,S,B,G,C. tauto.
Qed.

(** A function's label tells us where the caller put its arguments.
    Both kinds of generic entry use the thread buffer. Neither can
    borrow stack arguments from the caller, even when the private body
    needs more parameters than fit in registers. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Procedure Amd64File
  SelectTerms SelectRep SelectRuntime SelectImport SelectFootprint.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Abi SelectPacket SelectGenericSend LocatedTyped SelectVariadicDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition label f := let n := name_text (fn_name f) in
  match Abi.public_object f with
  | Some (FastAndGeneric _ _ _ _) => Some (".L" ++ n ++ "..generic")
  | Some (GenericOnly _ _ _) => Some (impl_symbol 0 n)
  | None => None end.
Definition buffer c := match label (call_function c) with
  | Some n => String.eqb (call_label c) n | None => false end.
Definition stack_words c := if buffer c then 0 else
  snd (fst (typed_locations (Abi.fast_params (fn_params (call_function c))) Registers)).
Definition loan c x := let s := call_machine c in
  limit s - stack_slack <= x < stack s + 8 + 8 * stack_words c \/ tls s <= x < tls s + 24 \/ cc s x.
Lemma buffer_loan c : label (call_function c) = Some (call_label c) ->
  forall x, loan c x <-> reserved (call_machine c) x.
Proof. intros At x. unfold loan,stack_words,buffer. rewrite At,String.eqb_refl. cbn iota. now rewrite Z.mul_0_r,Z.add_0_r. Qed.
Lemma fast_loan c : buffer c = false -> loan c = lent c.
Proof. intro Fast. unfold loan,stack_words. rewrite Fast. reflexivity. Qed.

(** The adapter places the body's stack parameters below its own
    return address. The body can read them from that private space. *)
Definition owned c m v p n r := let s := call_machine c in
  (limit s - stack_slack <= p /\ p + n <= stack s + 8 /\ (r = Write -> p + n <= stack s)) \/
  (tls s <= p /\ p + n <= tls s + 24 /\ (r = Write -> p = tls s + 16 /\ n = 8)) \/
  (buffer c = false /\ r = Read /\ exists i, In (LocStack i) (inputs (call_function c)) /\
    stack s + 8 + 8*i <= p /\ p+n <= stack s + 16 + 8*i) \/
  (r = Read /\ exists K ro arrays lw obj, heap_on K m ro arrays v /\
    object_region lw (m_regions m) = Some obj /\
    lower_on K m ro v (addr lw) (Amd64Checks.object_cap lw (ro lw)) /\ addr lw - 16 <= p /\ p+n <= addr lw) \/
  (exists b obj, object_region b (m_regions m) = Some obj /\
    (exists K ro arrays, heap_on K m ro arrays v /\ K b) /\
    arrays_of v b <> 0 /\ arrays_of v b <= p /\ p+n <= arrays_of v b + (r_end obj-addr b)) \/
  (r = Read /\ n = 8 /\ exists K ro arrays b a q,
    heap_on K m ro arrays v /\ K b /\ box_at m arrays v b a q /\ p = q+8) \/
  (n = 8 /\ exists i, 0 <= i < 32 /\
    (p = tls s + thread_cc_inline_buffer + 8*i \/ p = tls s + thread_cc_inline_aux_buffer + 8*i)).
Lemma body_read c m v p : let s := call_machine c in
  limit s - stack_slack <= p -> p + 8 <= stack s -> owned c m v p 8 Read.
Proof. intros s Low High. left. fold s. intuition lia. Qed.

(** The test checks both ends independently. A void return clears
    the cell and a void caller ignores the cell. Neither case needs
    the result classes to agree. Short packets reach the size test. *)
Definition supported k := match k with W | L | P | Double => true | _ => false end.
Definition result_ok r := match r with RVoid => true | RClass k => supported k | _ => false end.
Definition check f site :=
  Nat.leb (List.length (site_args site)) 32 &&
  forallb supported (map SelectPacket.arg_class (site_args site)) &&
  forallb supported (map fst (fn_params f)) && result_ok (fn_ret f) && result_ok (Abi.result_ret (site_result site)).
Definition cells w c K ro site ys words := let s := call_machine c in let xs := call_arguments c in
  let args := site_args site in let f := call_function c in
  check f site = true /\ (List.length (fn_params f) <= List.length args)%nat /\
  indirect_call_conv f (site_result site) args xs = Some (Converted ys words) /\
  get_reg S64 RDX s = 8 * Z.of_nat (List.length args) /\
  SelectGenericSend.packet_at c (home_lower w K (call_memory c) ro s) s 0 (buffer_args args) xs /\
  LocatedTyped.pointer_arguments xs /\ LocatedTyped.canonical_args f ys.

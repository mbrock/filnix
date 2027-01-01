(** A local [[thunk]] must return to this file even when two files call
    the same variadic function. We check the actual continuation after
    the indirect call, in addition to checking the binding of the thunk. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRuntime SelectImport
  SelectCrossEdge SelectIndirectLink FunctionImage ImageViews.
From Backend Require SelectLibrarySpan SelectThunkPacket SelectLibrary BufferEntry
  LinkedIR LinkedRows SelectNamedTarget SelectFunctionGet SelectVariadicDepth PacketRoot
  Amd64StaticUsesLines SelectRep SelectCrossProtect Ledger NextRequest SelectPacket.
From Backend Require SelectStubPrefix SelectImportPacket DirectProvider.
From Backend Require BufferedOrigin.
From Backend Require Import SelectContext.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition classes_dec (a b : class) : {a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition same_result (a b : ret_type) : {a=b}+{a<>b}.
Proof. decide equality; [apply classes_dec|apply list_eq_dec; apply classes_dec]. Defined.
Definition prefix f site := let ks := map fst (fn_params f) in
  let args := buffer_args (site_args site) in
  (if same_result (fn_ret f) (Abi.result_ret (site_result site)) then true else false) &&
  (if list_eq_dec classes_dec ks (firstn (List.length ks) (map SelectPacket.arg_class args)) then true else false) &&
  Nat.leb (List.length ks) (List.length args) && Nat.leb (List.length args) 32 &&
  forallb (fun a => match SelectPacket.arg_class a with W | L | P => true | _ => false end) args.
Definition allowed f site := variadic_func f && BufferEntry.check f site && prefix f site &&
  (SelectLibrary.generic_capable (site_result site) (site_args site) ||
   SelectLibrary.long_capable (site_result site) (site_args site)).
Lemma prefix_sound f site : prefix f site = true -> fn_ret f = Abi.result_ret (site_result site) /\
  PacketRoot.prefix_ok f (buffer_args (site_args site)).
Proof.
  unfold prefix. rewrite !andb_true_iff. intros [[[[Ret Eq] Low] High] Valid].
  destruct (same_result _ _) in Ret; [|discriminate]. destruct (list_eq_dec _ _ _) in Eq; [|discriminate].
  apply Nat.leb_le in Low,High. rewrite length_map in Low.
  split; [assumption|]. split; [now split|]. split; [now rewrite <- (length_map fst (fn_params f))|].
  apply Forall_forall. intros a Ha. apply forallb_forall with (x:=a) in Valid; [|assumption].
  destruct (SelectPacket.arg_class a); try discriminate; cbn; auto.
Qed.
Definition shape md f site := let sy := Abi.module_symbols md in
  allowed f site && SelectNamedTarget.separate f && SelectFunctionGet.function_ok md (fn_name f) &&
  match local_objects f, Abi.lower_function sy f with
  | [],Some pl => match Amd64StaticUsesLines.allocated_context sy f pl with
    | Some rc => SelectVariadicDepth.promotion_depth (buffer_args (site_args site)) + PacketRoot.drop f + 16 +
        Z.max 0 (SelectRep.depth rc) <=? SelectRep.stack_slack
    | None => false end
  | _,_ => false end.

Definition named md n := existsb (fun item => match item with
  | IFunc g => existsb (fun block => existsb (fun op => match op with
    | Call _ (Global k) _ => name_eqb k n
    | _ => false end) (b_insts block)) (fn_blocks g)
  | _ => false end) md.
Definition compatible_calls md f := forallb (fun item => match item with
  | IFunc g => forallb (fun block => forallb (fun op => match op with
    | Call d (Global n) args => negb (name_eqb n (fn_name f)) ||
        allowed f (mkCallSite n d n args [] JRetVoid)
    | _ => true end) (b_insts block)) (fn_blocks g)
  | _ => true end) md.
Lemma packet B f site : In (IFunc f) (program B) -> fn_name f = site_name site ->
  shape (program B) f site = true -> defines_packet B site.
Proof.
  intros Member Name. unfold shape,allowed. rewrite !andb_true_iff.
  intros [[[[[[Var _] Pre] _] Sep] Ok] More].
  destruct (local_objects f) as [|x xs] eqn:No; [|discriminate].
  destruct (Abi.lower_function _ _) as [pl|] eqn:Plan; [|discriminate].
  destruct (Amd64StaticUsesLines.allocated_context _ _ _) as [rc|] eqn:Rc; [|discriminate].
  exists f. rewrite Name in Ok. apply Z.leb_le in More.
  pose proof (proj2 (prefix_sound _ _ Pre)) as Prefix.
  do 7 (split; [assumption|]). now exists pl,rc.
Qed.

Section Route.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable owner : name -> option id.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable i : id.
Let A := files i.
Let w := at_file V i.

(** Use the first manifest owner for the linked effect even when the
    object has no fast entry. A declaration alone does not install
    a generic binding because it need not give rise to a named call. *)
Definition links : LinkedIR.links := fun ge n => match find_fn ge n, owner n with
  | None,Some j => let g := env (files j) in match find_fn g n with
    | Some (Semantics.Defined f) => Some (g,f) | _ => None end
  | _,_ => None end.
Definition imports n := match links (env A) n with
  | Some (g,f) => match fast_object w n with
    | Some (tag,_) => Some (Binding (impl_symbol tag (name_text n)) f g)
    | None => if variadic_func f && named (program A) n then Some (Binding (impl_symbol 0 (name_text n)) f g) else None end
  | None => None end.
Definition image := File (program A) (code A) (rt A) (addr A) (env A) imports.
Lemma environments : (forall j, built (files j)) -> (forall j, ge_free (env (files j)) = free_res) ->
  LinkedRows.environments links.
Proof.
  intros Built Free ge n dst f Hit. unfold links in Hit.
  destruct (find_fn ge n); [discriminate|]. destruct (owner n) as [j|]; [|discriminate].
  destruct (find_fn _ _) as [[g|]|]; try discriminate. injection Hit as <- <-.
  exact (conj (Free j) (proj2 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built j))))))).
Qed.

Fixpoint every {k} : (Fin.t k -> bool) -> bool := match k return (Fin.t k -> bool) -> bool with
  | O => fun _ => true | S n => fun f => f Fin.F1 && @every n (fun j => f (Fin.FS j)) end.
Lemma all k (f : Fin.t k -> bool) : every f = true -> forall j, f j = true.
Proof.
  induction k; [intros _ j; inversion j|]. cbn. rewrite andb_true_iff. intros [H T] j.
  exact (Fin.caseS' j (fun j => f j = true) H (IHk _ T)).
Qed.
Definition at_pc x j p := match locate x with
  | Some (k,q) => (if Fin.eq_dec j k then true else false) && Nat.eqb p q
  | None => false end.
Definition unique p := let x := address_of (addr A) p in at_pc x i p &&
  every (fun j => if Fin.eq_dec i j then true else
    match line_at (addr (files j)) x with None => true | _ => false end).
Lemma located x j p : at_pc x j p = true -> locate x = Some (j,p).
Proof.
  unfold at_pc. destruct (locate x) as [[k q]|]; [|discriminate].
  destruct (Fin.eq_dec j k) as [->|]; [|discriminate]. cbn. rewrite Nat.eqb_eq. now intros ->.
Qed.
Lemma single p : unique p = true -> unique_line files locate i p.
Proof.
  unfold unique. rewrite andb_true_iff. intros [H T]. split; [now apply located|].
  intros j Ne. pose proof (all _ _ T j) as U. cbn beta in U. destruct (Fin.eq_dec i j); [contradiction|].
  unfold A in *. destruct (line_at (addr (files j)) (address_of (addr (files i)) p)); easy.
Qed.

Definition remote (C : file) n := let gs := getter_symbol (name_text n) in
  match label_pc (code C) gs,symbol_address (rt C) gs with
  | None,Some x => match line_at (addr C) x with None => true | _ => false end
  | _,_ => false end.
Definition getter j n base := let t := getter_symbol (name_text n) in
  match symbol_address (rt A) t,label_pc (code (files j)) t,label_pc (code A) t,
    symbol_address (rt (files j)) (function_object_symbol (name_text n)) with
  | Some x,Some r,None,Some y => at_pc x j r && Z.eqb y (base-16) | _,_,_,_ => false end.
Definition getter_pc entry args := (entry + List.length
  (SelectStubPrefix.prepare (Abi.fast_args args) (SelectImportPacket.import_alloc args)))%nat.
Definition same_tag a b := match a,b with
  | SigNumber x,SigNumber y => x =? y
  | SigNever r k,SigNever s l => (r =? s) && (k =? l)
  | _,_ => false end.
Lemma same_tag_eq a b : same_tag a b = true -> a = b.
Proof using Type.
  clear - a b. destruct a,b; cbn; try discriminate; rewrite ?andb_true_iff, !Z.eqb_eq; intuition congruence.
Qed.
Definition check site tag := let n := site_name site in
  let t := SelectLibrarySpan.symbol_for n tag in let ls := code A in
  match owner n,find_fn (env A) n,fast_object w n,function_lower w n,
    label_pc ls t,relocate i t,Abi.call_symbol_signature (site_result site) (site_args site) with
  | Some j,None,None,Some base,Some entry,Some x,Some s =>
    let B := files j in
    match find_fn (env B) n,SelectLibrarySpan.send_pc ls n tag (site_args site) entry with
    | Some (Semantics.Defined f),Some send =>
      let p := (send + List.length (SelectThunkPacket.setup (site_args site)))%nat in
      let dest := impl_symbol 0 (name_text n) in
      match BufferEntry.label f,label_pc (code B) dest with
      | Some key,Some q => let y := address_of (addr B) q in
        negb (Fin.eqb i j) && same_tag s tag && DirectProvider.unambiguous (program A) n && Z.eqb x (address_of (addr A) entry) &&
        external_target (env A) n && negb (is_free_name n) && term_eqb (fn_name f) n &&
        shape (program B) f site && (compatible_calls (program A) f && named (program A) n) &&
        getter j n base && unique (S (getter_pc entry (site_args site))) &&
        String.eqb key dest && unique (S p) && at_pc y j q && remote A n &&
        DirectProvider.located_at (relocate j dest) y &&
        match line_at (addr A) y with None => true | _ => false end
      | _,_ => false end
    | _,_ => false end
  | _,_,_,_,_,_,_ => false end.

Definition loader site sig := check site sig = true -> forall j base f q,
  owner (site_name site) = Some j -> function_lower w (site_name site) = Some base ->
  find_fn (env (files j)) (site_name site) = Some (Semantics.Defined f) ->
  label_pc (code (files j)) (impl_symbol 0 (name_text (site_name site))) = Some q ->
  generic_header w base (address_of (addr (files j)) q) /\ adapter_link (at_file V j) (files j) f.

(** The branch of [DirectPolicy.request] carries this obligation at
    the actual indirect instruction. Its continuation demands the
    report from the compiled child, including its stack account. *)
Variable D : footprint.
Variable origin : function_call.
Let src := active_world V i D.
Let E := LinkedIR.E_link_roots extra links.
Definition branch p u accept := exists site sig j b xs m F thread childD q r,
  let B := files j in let k := address_of (addr A) (S p) in let c := invoke b xs m u k in
  check site sig = true /\
  BufferedOrigin.generic_ask src (program A) (addr A) (table A) origin BufferedOrigin.ordinary site b xs m p u F thread childD /\
  (exists d, BufferedOrigin.reaches_from BufferedOrigin.ordinary E (env A) origin d /\ c_mem d = m) /\
  getter_route files locate i j r (site_name site) /\ defines_packet B site /\
  generic_route links A B site b q /\
  NextRequest.request files locate relocate links i j src origin p u site b xs m F thread childD q /\
  accept = (fun v => SelectCrossProtect.slots_at (BufferedOrigin.lender origin) v /\ exists o t,
    PacketRoot.result E (active_world V j childD) (env B) c (Returned k) v o t /\ Ledger.account src m t).
End Route.
End PrivateRoots.

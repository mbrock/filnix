(** A named variadic call reads the same function object as a pointer
    call. The adapter then reads a separate slot for the function body.
    We keep both reads under the original site test. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64Compiled SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectImport ObjectWords
  Amd64Step Amd64Procedure SelectFamilies SelectInvoke MarkCall.
From Backend Require DirectManifest NextChoice LocalRule.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable local : id -> list (list (list line)) -> plan_item -> bool.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Definition checked i os x := let md := program (files i) in
  force_pieces (module_code_allocated md) = Some os /\ In x (items md) /\ local i os x = true /\
  LocalRule.arm raw units relocate V providers i os x = true.
Definition request i x n g b q body := let A := files i in exists ord eb off op idx d sig args,
  action x = Instruction ord eb off op /\ decode_named (unmark op) = Some (idx,d,TEntry n (SigNumber sig),args) /\
  variadic_site (program A) n g /\ function_lower (at_file V i) n = Some b /\
  label_pc (code A) (impl_symbol 0 (name_text n)) = Some q /\
  linked_word (rt A) (impl_symbol 0 (name_text n) ++ ".body") 0 = Some body.
Definition needs i x b (fast:option Z) generic tag := exists n g q body,
  request i x n g b q body /\ fast = None /\ generic = address_of (addr (files i)) q /\ tag = 0.
Definition targets := law (fun _ => shared_world V) checked needs.
Definition bodies := forall i os x, checked i os x -> forall n g b q body, request i x n g b q body ->
  ObjectWords.body (shared_world V) (program (files i)) (addr (files i)) n g body.
Lemma equivalent : LocalRule.targets_by raw units relocate V providers local <-> targets /\ bodies.
Proof.
  split.
  - intro Load. split.
    + intros i os x (Build & InX & On & Arm) b fast generic tag
        (n & g & q & body & (ord & eb & off & op & idx & d & sig & args & Act & Dec & Site & Pin & Pc & Link) & -> & -> & ->).
      exact (proj1 (Load i os x Build InX On Arm ord eb off op idx d n sig args g b q body Act Dec Site Pin Pc Link)).
    + intros i os x (Build & InX & On & Arm) n g b q body
        (ord & eb & off & op & idx & d & sig & args & Act & Dec & Site & Pin & Pc & Link).
      exact (proj2 (Load i os x Build InX On Arm ord eb off op idx d n sig args g b q body Act Dec Site Pin Pc Link)).
  - intros [Load Body] i os x A md w Build InX On Arm ord eb off op idx d n sig args g b q body Act Dec Site Pin Pc Link.
    assert (Check : checked i os x) by (exact (conj Build (conj InX (conj On Arm)))).
    assert (Ask : request i x n g b q body) by (exists ord,eb,off,op,idx,d,sig,args; auto 8).
    split; [|exact (Body i os x Check n g b q body Ask)].
    apply (Load i os x Check b None (address_of (addr A) q) 0). exists n,g,q,body. auto.
Qed.
End Image.

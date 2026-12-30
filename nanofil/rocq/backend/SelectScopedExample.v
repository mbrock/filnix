(** A library can return a double to one function without preventing
    a caller from entering its neighbour. We use the call to cvar
    from float.ir to distinguish checking a provider from checking
    the instructions that would receive its result. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Semantics IRNotation.
From Backend Require Import Abi Regs Amd64AuditCompiler Amd64Compiled Gimso SelectRuntime SelectImport
  SelectScope SelectLibrary SelectFamilies.
From Backend Require SelectLibraryExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition quiet := ir_fn{ "export" "quiet"() -> (RClass W) {
  @"entry": => ret #7
} }.
Definition ncallvar := ir_fn{ "export" "ncallvar"(P %"p") -> (RClass Double) {
  @"start": call %"r" : Double = $"cvar"(W #3, Double #4608308318706860032,
    Double #4612811918334230528, P %"p") => ret %"r"
} }.
Definition provider := ir_fn{ "export" "cvar"(W %"n") -> (RClass Double) {
  @"entry": %"cursor" : P = VaArgs #8 => ret #0
} }.
Definition md := [IFunc quiet; IFunc ncallvar].
Definition ge := mkGenv md [] (fun _ _ => None).
Definition only_quiet f := name_eqb (fn_name f) (fn_name quiet).
Definition code := Eval vm_compute in match force_pieces (module_code_allocated md) with
  | Some os => output_lines os | None => [] end.
Definition link := SelectLibraryExample.link_for code (fun _ _ => None) ltac:(reflexivity) eq_refl.
Definition row := Binding "shared" provider ge.
Definition table n := if name_eqb n (fn_name provider) then Some row else None.

Lemma outside : outside_name md (fn_name provider).
Proof.
  split.
  - exists ncallvar. do 3 eexists. split; [right; now left|]. split; [left; reflexivity|left; reflexivity].
  - repeat split. intros lk align items [Bad|[Bad|[]]]; discriminate.
Qed.

(** Both functions pass selection. Only the call to the generic
    provider prevents us from using the larger scope. *)
Example checked : validated md /\ closed_calls md only_quiet = true /\
  all_on family md (fun _ => true) = true.
Proof. vm_compute. easy. Qed.

Example dormant : imports_on only_quiet false SelectLibraryExample.w md link ge table.
Proof.
  split.
  - intros n b. unfold table. destruct (name_eqb n (fn_name provider)) eqn:E; [|discriminate].
    apply term_eqb_eq in E. subst n. intros [= <-]. split; [exact outside|].
    repeat split; try discriminate.
    + intros (f & block & d & [F|[F|[]]] & B & I); injection F as <-;
        destruct B as [<-|[]]; first [contradiction|destruct I as [Bad|[]]; discriminate].
    + exists 4096,999. split; [reflexivity|]. split; [exact SelectLibraryExample.header|].
      split; [reflexivity|]. exists "shared". repeat split; discriminate.
  - intros n f block d args _ [F|[F|[]]] B I; injection F as <-; destruct B as [<-|[]]; [contradiction|].
    destruct I as [Eq|[]]. injection Eq as <- <- <-. exists row. eexists.
    split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|].
    split; [split; [vm_compute; lia|reflexivity]|exact Logic.I].
Qed.

Lemma reachable_refused s w : s ncallvar = true -> fast_object w (fn_name provider) = None ->
  ~ imports_on s false w md link ge table.
Proof.
  intros Active Generic [_ Calls].
  destruct (Calls _ ncallvar _ _ _ outside (or_intror (or_introl eq_refl))
    (or_introl eq_refl) (or_introl eq_refl)) as (b & sig & _ & _ & _ & Route).
  rewrite Generic,Active in Route. discriminate (proj2 Route).
Qed.

(** A direct call to the excluded function and an unknown call both
    prevent the caller from choosing a scope that omits it. *)
Example cannot_hide :
  stays md only_quiet (Call (CResult (TAtom "x") Double) (Global (fn_name ncallvar)) [Arg P (Const 0)]) = false /\
  stays md only_quiet (RawCall CVoid (Tmp (TAtom "fp")) []) = false.
Proof. now split. Qed.

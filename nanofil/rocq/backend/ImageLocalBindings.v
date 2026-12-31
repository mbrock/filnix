(** A direct call can leave its file if the linker replaces a weak
    definition. We check that each selected call names a local label
    with an instruction position in range and no weak declaration.
    A named variadic call needs a separate proof of the adapter link. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout Amd64ProcedureLoop SelectCrossEdge FunctionImage SelectDriver SelectFamilies.
From Backend Require ImageOutside ImageViews SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.

Definition weak name l := match l with
  | Dir (DWeak (LSym n)) => String.eqb n name
  | _ => false end.

Definition local_line listing l := match l with
  | Ins op suf args => if String.eqb op "call" then
      match suf,args with
      | None,[OSym (ELit (LSym name))] =>
          match label_pc listing name with
          | Some p => Nat.ltb p (List.length listing) && negb (existsb (weak name) listing)
          | None => false end
      | _,_ => false end
    else true
  | _ => false end.

(** A same-file variadic call needs its own binding check, even if
    another rule also accepts the instruction. *)
Definition checked_by (local : plan_item -> bool) md listing (s : func -> bool) :=
  forallb (fun x => negb (s (fn x)) ||
    ((local x || negb (fam_variadic md x)) && (negb (fam_call md x) || forallb (local_line listing) (emitted x))))
    (items md).
Definition checked := checked_by (fun _ => false).

Section File.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable i : id.
Let A := files i.
Let md := program A.

Lemma no_override name : ~ In (Dir (DWeak (LSym name))) (code A) ->
  forall j q, ~ overrides files units i name j q.
Proof. intros Strong j q (_ & _ & (p & Weak & _) & _). exact (Strong Weak). Qed.

Lemma no_outside name : ~ In (Dir (DWeak (LSym name))) (code A) ->
  forall x, ~ bound_outside files locate units relocate i name x.
Proof. intros Strong x (p & key & (Weak & _) & _). exact (Strong Weak). Qed.

(** The check rejects any selection that needs a binding for a named
    variadic adapter. No call in the Hello image passes [fam_variadic],
    so the second conclusion has no calls to cover. *)
Theorem bindings (V : @ImageViews.views count) (D : SelectRuntime.footprint) s :
  checked md (code A) s = true ->
  (forall x, In x (items md) -> s (fn x) && fam_call md x = true ->
    ImageOutside.direct_binding files locate units relocate i x) /\
  (forall x, In x (items md) -> s (fn x) && fam_variadic md x = true ->
    ImageOutside.named_binding files locate units relocate V i D x).
Proof.
  unfold checked,checked_by. rewrite forallb_forall. intros All. split;
    intros x Member Pass; specialize (All x Member); apply andb_true_iff in Pass as [Pick Family];
    rewrite Pick,Family in All; cbn [negb orb andb] in All.
  - apply andb_true_iff in All as [_ Lines]. intros l InLine.
    apply forallb_forall with (x:=l) in Lines; [|exact InLine].
    destruct l as [| |op suf args|]; try discriminate. unfold local_line in Lines.
    destruct (String.eqb_spec op "call") as [->|Other].
    + right. destruct suf, args as [|arg tail]; try discriminate.
      destruct arg; try discriminate. destruct e as [[z|name]|]; try discriminate.
      destruct tail; [|discriminate].
      destruct (label_pc _ _) as [p|] eqn:Label; [|discriminate].
      rewrite andb_true_iff,Nat.ltb_lt,negb_true_iff in Lines. destruct Lines as [Range Strong].
      assert (No : ~ In (Dir (DWeak (LSym name))) (code A)).
      { intro Hit. assert (Found : existsb (weak name) (code A) = true).
        { apply existsb_exists. exists (Dir (DWeak (LSym name))). split; [exact Hit|apply String.eqb_refl]. }
        congruence. }
      exists name. split; [reflexivity|]. exists p. exact (conj Label (conj Range (conj (no_override _ No) (no_outside _ No)))).
    + left. exists op,suf,args. now split.
  - discriminate.
Qed.
End File.

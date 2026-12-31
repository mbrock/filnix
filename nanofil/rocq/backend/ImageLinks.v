(** A file can pass a function pointer that the receiver never names
    in a direct call. We read the owner from the same inventory that
    checked the pointer. A compiled function must lead to its body,
    even if the compiler gave it only a generic entry. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import ImageEnvironment ImageRows ImageRegistry.
From Backend Require LinkedIR.
Import ListNotations.

Section Image.
Variable T : ImageEnvironment.table.
Variable source : nat -> Syntax.module.
Definition file_env j := image_env T j (source j).
Definition body j n := match find_fn (file_env j) n with
  | Some (Defined f) => Some (file_env j,f) | _ => None end.
Definition supplies count r := match provider r with
  | Some j => (j <? count)%nat && match body j (key r) with
      | Some (_,f) => name_eqb (fn_name f) (key r) | None => false end
  | None => true end.
Definition checked count := coherent T && forallb (supplies count) (functions T).

(** A direct call need not have a function object. Only names without
    an object use the original direct table. A library row has no body
    in the image. *)
Variable direct : LinkedIR.links.
Definition links : LinkedIR.links := fun ge n => match find_fn ge n with
  | Some _ => None
  | None => match named (functions T) n with
    | Some r => match provider r with Some j => body j n | None => None end
    | None => direct ge n end end.

Theorem complete count ge r j : checked count = true -> In r (functions T) ->
  provider r = Some j -> find_fn ge (key r) = None ->
  (j < count)%nat /\ exists f, links ge (key r) = Some (file_env j,f) /\
    find_fn (file_env j) (key r) = Some (Defined f) /\ fn_name f = key r.
Proof.
  unfold checked. rewrite andb_true_iff. intros [Good All] Here Owner Miss.
  apply forallb_forall with (x:=r) in All; [|exact Here].
  unfold supplies,body in All. rewrite Owner,andb_true_iff,Nat.ltb_lt in All.
  unfold links,body. rewrite Miss,(function_row _ _ Good Here),Owner.
  destruct (find_fn _ _) as [[f|]|]; try (destruct All; discriminate).
  destruct All as [Bound Name]. apply term_eqb_eq in Name. split; [exact Bound|]. exists f. auto.
Qed.

(** The zero-depth case of [LinkedIR.E_link] allows a library result
    without a callee execution. For a compiled row every return must
    instead exhibit a crossing into its owner. *)
Theorem called count ge r j s xs m o t : checked count = true -> In r (functions T) ->
  provider r = Some j -> find_fn ge (key r) = None -> site_name s = key r ->
  LinkedIR.E_link links ge s xs m o t -> exists f,
    find_fn (file_env j) (key r) = Some (Defined f) /\
    LinkedIR.crossing (LinkedIR.E_link links) (file_env j) f s xs m o t.
Proof.
  intros Ok Here Owner Miss Name [depth E].
  destruct (complete _ _ _ _ Ok Here Owner Miss) as (_ & f & Link & Find & _).
  destruct depth as [|k]; cbn [LinkedIR.E_n_roots] in E.
  - rewrite Name,Link in E. destruct E. discriminate.
  - unfold LinkedIR.extend_roots in E. rewrite Name,Link in E.
    exists f. split; [exact Find|].
    eapply LinkedIR.lift_crossing; [|exact (proj2 (proj2 E))]. intros. now exists k.
Qed.
End Image.

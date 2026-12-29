(** We infer a [[check]] from the instructions before
    an access. Its final branch names a failure block
    whose label records the size, permission and alignment.
    Those numbers tell us which instruction sequences to
    try. We compare every instruction before accepting
    any of the candidates.

    We try the full guard first. The upper half of a full
    guard can also match its suffix, and the full guard
    gives the stronger result. *)

From Stdlib Require Import List String Ascii Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Text Asm Layout EmitInst Amd64BlockNames
  Amd64Word Amd64Machine Amd64Checks Amd64Guarded Amd64Access Amd64LoopGuard
  Amd64LoopAttempt Amd64NativePolicy Amd64AuditGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Reading a failure label

    The procedure name determines where the size begins.
    The permission and supported alignment each occupy a
    single digit. The size can occupy several digits. *)

Local Fixpoint skip_prefix (prefix s : string) :=
  match prefix,s with
  | String _ prefix',String _ s' => skip_prefix prefix' s'
  | _,_ => s
  end.

Local Lemma skip_app prefix s :
  skip_prefix prefix (prefix ++ s)%string = s.
Proof. induction prefix; [reflexivity|exact IHprefix]. Qed.

Local Lemma skip_common prefix x y :
  skip_prefix (prefix ++ x)%string (prefix ++ y)%string = skip_prefix x y.
Proof. induction prefix; [reflexivity|exact IHprefix]. Qed.

Local Fixpoint label_fields (s : string) : option (string * rights * Z) :=
  match s with
  | EmptyString => None
  | String c rest =>
      match label_fields rest with
      | Some (digits,r,al) => Some (String c digits,r,al)
      | None =>
          match s with
          | String "." (String w (String "." (String a ""))) =>
              Some ("",if Ascii.eqb w "1" then Write else Read,
                    Z.of_nat (nat_of_ascii a) - 48)
          | _ => None
          end
      end
  end.

Definition read_test_kind (cx : ctx) (target : string) : option (Z * rights * Z) :=
  let prefix := (".L" ++ cx_name cx ++ "..fail.")%string in
  match label_fields (skip_prefix prefix target) with
  | Some (digits,r,al) => Some (Amd64BlockNames.read_number 0 digits,r,al)
  | None => None
  end.

Local Lemma fields_digits digits r al :
  al = 1 \/ al = 2 \/ al = 4 \/ al = 8 ->
  label_fields (digits ++ "." ++ (if rights_write r then "1" else "0") ++
                "." ++ decimal al)%string = Some (digits,r,al).
Proof.
  intro Align. induction digits as [|c rest IH].
  - destruct r; destruct Align as [-> | [-> | [-> | ->]]]; reflexivity.
  - cbn [String.append label_fields] in *. now rewrite IH.
Qed.

Definition test_kind g :=
  mkKind (test_size g) (rights_write (test_need g)) (test_align g).

Lemma emitted_kind cx g :
  supported_check (test_size g) (test_align g) ->
  read_test_kind cx (check_fail_label cx (test_kind g)) =
    Some (test_size g,test_need g,test_align g).
Proof.
  intros (Size & Align). unfold read_test_kind, check_fail_label.
  rewrite !skip_common, skip_app. unfold kind_text, test_kind.
  cbn [ck_size ck_write ck_align]. rewrite fields_digits by exact Align.
  now rewrite Amd64BlockNames.decimal_number by lia.
Qed.

(** ## Inferring a guard

    Each supported guard ends with a conditional branch
    to its own failure block. The preceding target therefore
    identifies its size, even for a lower half check whose
    instructions never subtract that size. *)

Local Open Scope nat_scope.

Local Lemma last_target cx g :
  supported_check (test_size g) (test_align g) ->
  let body := test_lines cx g in
  1 <= List.length body /\
  exists op, nth_error body (List.length body - 1) =
    Some (ins0 op [sym (check_fail_label cx (test_kind g))]).
Proof.
  destruct g as [[[]|] n [] al]; cbn [test_size test_align]; intros (_ & Align);
    destruct Align as [-> | [-> | [-> | ->]]];
    (split; [apply le_n_S, Nat.le_0_l|eexists; reflexivity]).
Qed.

Lemma preceding_kind code pc cx g :
  guard_before code pc cx g = true ->
  exists target, preceding_target code pc = Some target /\
    read_test_kind cx target = Some (test_size g,test_need g,test_align g).
Proof.
  rewrite guard_before_spec. intros (Supported & start & End & Placed).
  destruct (last_target cx g Supported) as (Long & op & Branch).
  exists (check_fail_label cx (test_kind g)). split; [|exact (emitted_kind cx g Supported)].
  unfold preceding_target.
  replace (pc - 1) with (start + (List.length (test_lines cx g) - 1)) by lia.
  now rewrite (Placed _ _ Branch).
Qed.

Definition guard_candidates code pc cx :=
  match preceding_target code pc with
  | Some target =>
      match read_test_kind cx target with
      | Some (n,r,al) =>
          [GuardTest None n r al; GuardTest (Some Upper) n r al; GuardTest (Some Lower) n r al]
      | None => []
      end
  | None => []
  end.

Definition find_guard code pc cx :=
  find (guard_before code pc cx) (guard_candidates code pc cx).

Theorem find_guard_sound code pc cx g :
  find_guard code pc cx = Some g -> guard_before code pc cx g = true.
Proof.
  unfold find_guard. intro Found. exact (proj2 (find_some _ _ Found)).
Qed.

Theorem found_guard_policy rt hs entry code s pc cx g n v :
  find_guard code pc cx = Some g ->
  arrives rt hs entry code s n pc v ->
  native_policy v (test_side g) (test_size g) (test_need g) (test_align g).
Proof.
  intro Found. exact (guard_before_sound rt hs entry code s pc cx g n v
    (find_guard_sound _ _ _ _ Found)).
Qed.

(** The search finds a guard whenever one is present. If
    several guards end at the same line, the failure label
    fixes the size, permission and alignment of all of them. *)
Theorem find_guard_complete code pc cx g :
  guard_before code pc cx g = true ->
  exists found, find_guard code pc cx = Some found /\
    test_size found = test_size g /\ test_need found = test_need g /\
    test_align found = test_align g.
Proof.
  intro Checked. destruct (preceding_kind _ _ _ _ Checked) as (target & Target & Kind).
  unfold find_guard, guard_candidates. rewrite Target, Kind.
  destruct g as [side n r al]. cbn [test_size test_need test_align].
  destruct (find _ _) as [found|] eqn:Search.
  - exists found. apply find_some in Search as (Member & _).
    destruct Member as [<-|[<-|[<-|[]]]]; repeat split.
  - exfalso. eapply find_none in Search; [rewrite Search in Checked; discriminate|].
    destruct side as [[|]|]; cbn; auto.
Qed.

Lemma find_full_guard code pc cx n r al :
  guard_before code pc cx (GuardTest None n r al) = true ->
  find_guard code pc cx = Some (GuardTest None n r al).
Proof.
  intro Checked. destruct (preceding_kind _ _ _ _ Checked) as (target & Target & Kind).
  unfold find_guard, guard_candidates. rewrite Target, Kind.
  cbn [find test_size test_need test_align]. now rewrite Checked.
Qed.

(** ## The bound that was tested

    A lower half check uses a signed comparison. We locate
    that branch before the flag test and the optional alignment
    test. At the same distance from the end of an upper or
    full guard we see an unsigned branch. *)

Local Definition comparison_offset al := if (al =? 1)%Z then 3 else 5.

Local Definition comparison_branch side r :=
  match side with
  | Some Lower => "jl"
  | Some Upper => "ja"
  | None => match r with Read => "jb" | Write => "ja" end
  end.

Local Lemma comparison_code cx g :
  supported_check (test_size g) (test_align g) ->
  let body := test_lines cx g in
  let d := comparison_offset (test_align g) in
  d <= List.length body /\
  nth_error body (List.length body - d) = Some
    (ins0 (comparison_branch (test_side g) (test_need g))
      [sym (check_fail_label cx (test_kind g))]).
Proof.
  destruct g as [[[]|] n [] al]; cbn [test_size test_align]; intros (_ & Align);
    destruct Align as [-> | [-> | [-> | ->]]];
    (split; [repeat apply le_n_S; apply Nat.le_0_l|reflexivity]).
Qed.

Local Lemma comparison_at code pc cx g :
  guard_before code pc cx g = true ->
  nth_error code (pc - comparison_offset (test_align g)) = Some
    (ins0 (comparison_branch (test_side g) (test_need g))
      [sym (check_fail_label cx (test_kind g))]).
Proof.
  rewrite guard_before_spec. intros (Supported & start & End & Placed).
  destruct (comparison_code cx g Supported) as (Long & Branch).
  rewrite <- (Placed _ _ Branch). f_equal. lia.
Qed.

Theorem find_guard_side code pc cx g :
  guard_before code pc cx g = true ->
  find_guard code pc cx = Some g \/
  (test_side g = Some Upper /\
    find_guard code pc cx = Some (GuardTest None (test_size g) (test_need g) (test_align g))).
Proof.
  intro Checked. destruct (find_guard_complete _ _ _ _ Checked)
    as ([found n r al] & Search & Size & Need & Align).
  cbn [test_size test_need test_align] in Size,Need,Align. subst n r al.
  pose proof (comparison_at _ _ _ _ (find_guard_sound _ _ _ _ Search)) as Inferred.
  cbn [test_align test_side test_need] in Inferred.
  rewrite (comparison_at _ _ _ _ Checked) in Inferred.
  destruct g as [[[]|] n [] al]; try (left; exact (find_full_guard _ _ _ _ _ _ Checked));
    destruct found as [[|]|]; try discriminate Inferred; rewrite Search; auto.
Qed.

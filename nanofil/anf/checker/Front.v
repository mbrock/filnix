(** This file is everything around the proof checker of [Checker.v]
    that the page needs: it reads the statement and the proof a visitor
    typed, asks [check] about them, and writes the answer as JSON for the
    page to draw. Nothing here is proved. A mistake in the reader could
    hand [check] a different proof from the one that was typed, which is
    why the page draws back what the checker was given. *)

From Stdlib Require Import String List Ascii Bool Arith.
From Checker Require Import Checker.
Import ListNotations.
Local Open Scope string_scope.

(** ## Words

    The reader first cuts the text into words. An arrow may be typed as
    `->` or `→`, a function's arrow as `=>` or `⇒`, and `fun` as `λ`. *)

(** A word of the input. *)
Inductive word : Type :=
| Open | Close | Colon | Arrow | Gives | Lambda
| Name (s : string)
| Odd (c : ascii).

(** The characters that separate words. *)
Definition is_space (c : ascii) : bool :=
  let n := nat_of_ascii c in Nat.eqb n 32 || (Nat.leb 9 n && Nat.leb n 13).

(** Letters, digits, `_` and `'`, and every byte of a character outside
    ASCII, may be in a name. *)
Definition in_name (c : ascii) : bool :=
  let n := nat_of_ascii c in
  (Nat.leb 97 n && Nat.leb n 122) || (Nat.leb 65 n && Nat.leb n 90) ||
  (Nat.leb 48 n && Nat.leb n 57) || Nat.eqb n 95 || Nat.eqb n 39 || Nat.leb 128 n.

Definition is_digit (c : ascii) : bool :=
  let n := nat_of_ascii c in Nat.leb 48 n && Nat.leb n 57.

(** The name whose characters are [rev], last first, put before the
    words [ws]. A name may not start with a digit or a quote. *)
Definition close_name (rev : list ascii) (ws : list word) : list word :=
  match rev with
  | [] => ws
  | _ =>
      let cs := List.rev' rev in
      match cs with
      | c :: _ =>
          if is_digit c || Nat.eqb (nat_of_ascii c) 39 then Odd c :: ws
          else let s := string_of_list_ascii cs in
               (if String.eqb s "fun" then Lambda else Name s) :: ws
      | [] => ws
      end
  end.

(** The words of the characters [cs], where [rev] is the name being
    read. *)
Fixpoint words (cs rev : list ascii) : list word :=
  match cs with
  | [] => close_name rev []
  | "-"%char :: ">"%char :: r | "226"%char :: "134"%char :: "146"%char :: r =>
      close_name rev (Arrow :: words r [])
  | "="%char :: ">"%char :: r | "226"%char :: "135"%char :: "146"%char :: r =>
      close_name rev (Gives :: words r [])
  | "206"%char :: "187"%char :: r => close_name rev (Lambda :: words r [])
  | "("%char :: r => close_name rev (Open :: words r [])
  | ")"%char :: r => close_name rev (Close :: words r [])
  | ":"%char :: r => close_name rev (Colon :: words r [])
  | c :: r =>
      if is_space c then close_name rev (words r [])
      else if in_name c then words r (c :: rev)
      else close_name rev (Odd c :: words r [])
  end.

(** ## Reading *)

(** A result, or what was wrong with the text. *)
Inductive read (T : Type) : Type :=
| Got (x : T) (rest : list word)
| Bad (why : string).
Arguments Got {T}. Arguments Bad {T}.

Definition shown (w : word) : string :=
  match w with
  | Open => "(" | Close => ")" | Colon => ":" | Arrow => "→" | Gives => "=>" | Lambda => "fun"
  | Name s => s
  | Odd c => String c ""
  end.

(** What was expected, and what is there instead. *)
Definition expected (what : string) (ws : list word) : string :=
  "expected " ++ what ++
  match ws with [] => " at the end" | w :: _ => ", found “" ++ shown w ++ "”" end.

(** A statement: arrows group to the right. *)
Fixpoint statement (fuel : nat) (ws : list word) : read prop :=
  match fuel with
  | O => Bad "too long"
  | S n =>
      let first :=
        match ws with
        | Name s :: r => Got (Atom s) r
        | Open :: r =>
            match statement n r with
            | Got A (Close :: r') => Got A r'
            | Got _ r' => Bad (expected "“)”" r')
            | Bad why => Bad why
            end
        | _ => Bad (expected "a statement" ws)
        end in
      match first with
      | Got A (Arrow :: r) =>
          match statement n r with
          | Got B r' => Got (Imp A B) r'
          | Bad why => Bad why
          end
      | _ => first
      end
  end.

(** A proof: a function, or one part used on the parts after it. *)
Fixpoint proof_text (fuel : nat) (ws : list word) : read proof :=
  match fuel with
  | O => Bad "too long"
  | S n =>
      match ws with
      | Lambda :: r => binders n r
      | _ => match part n ws with Got f r => uses n f r | Bad why => Bad why end
      end
  end
with binders (fuel : nat) (ws : list word) : read proof :=
  match fuel with
  | O => Bad "too long"
  | S n =>
      match ws with
      | Open :: Name x :: Colon :: r =>
          match statement n r with
          | Got A (Close :: r') =>
              match (match r' with
                     | Gives :: r'' => proof_text n r''
                     | Open :: _ => binders n r'
                     | _ => Bad (expected "“=>”" r')
                     end) with
              | Got b r'' => Got (Fun x A b) r''
              | Bad why => Bad why
              end
          | Got _ r' => Bad (expected "“)”" r')
          | Bad why => Bad why
          end
      | Open :: Name _ :: r => Bad (expected "“:”" r)
      | Open :: r => Bad (expected "a name" r)
      | _ => Bad (expected "“(”" ws)
      end
  end
with part (fuel : nat) (ws : list word) : read proof :=
  match fuel with
  | O => Bad "too long"
  | S n =>
      match ws with
      | Name x :: r => Got (Var x) r
      | Lambda :: r => binders n r
      | Open :: r =>
          match proof_text n r with
          | Got p (Close :: r') => Got p r'
          | Got _ r' => Bad (expected "“)”" r')
          | Bad why => Bad why
          end
      | _ => Bad (expected "a proof" ws)
      end
  end
with uses (fuel : nat) (f : proof) (ws : list word) : read proof :=
  match fuel with
  | O => Bad "too long"
  | S n =>
      match ws with
      | Name _ :: _ | Open :: _ | Lambda :: _ =>
          match part n ws with Got a r => uses n (Use f a) r | Bad why => Bad why end
      | _ => Got f ws
      end
  end.

(** All of the text, read by [r]. *)
Definition whole {T : Type} (r : nat -> list word -> read T) (cs : list ascii) : read T :=
  let ws := words cs [] in
  match r (S (S (4 * List.length ws))) ws with
  | Got x [] => Got x []
  | Got _ (w :: _) => Bad ("did not expect “" ++ shown w ++ "”")
  | Bad why => Bad why
  end.

(** ## Answering *)

(** The text of a statement. *)
Fixpoint text (A : prop) : string :=
  match A with
  | Atom a => a
  | Imp (Imp _ _ as A) B => "(" ++ text A ++ ") → " ++ text B
  | Imp A B => text A ++ " → " ++ text B
  end.

(** Characters escaped for a JSON string. *)
Fixpoint escaped (cs : list ascii) : string :=
  match cs with
  | [] => ""
  | c :: r =>
      let n := nat_of_ascii c in
      if Nat.eqb n 34 || Nat.eqb n 92 then String "\"%char (String c (escaped r))
      else if Nat.ltb n 32 then String "?"%char (escaped r)
      else String c (escaped r)
  end.
Definition quoted (s : string) : string :=
  String """"%char (escaped (list_ascii_of_string s) ++ """").

Fixpoint json_prop (A : prop) : string :=
  match A with
  | Atom a => quoted a
  | Imp A B => "[" ++ json_prop A ++ "," ++ json_prop B ++ "]"
  end.
Definition json_option (o : option prop) : string :=
  match o with Some A => json_prop A | None => "null" end.

(** Why the checker stops at [p] itself, given that its parts were
    accepted. *)
Definition why_not (careful : bool) (G : assumptions) (p : proof) : option string :=
  match check careful G p, p with
  | Some _, _ => None
  | None, Var x => Some ("nothing called " ++ x ++ " has been assumed")
  | None, Fun _ _ _ => None
  | None, Use f a =>
      match check careful G f, check careful G a with
      | Some (Imp A B), Some A' => Some ("needed " ++ text A ++ ", got " ++ text A')
      | Some A, Some _ => Some (text A ++ " is not an implication")
      | _, _ => None
      end
  end.

(** The first reason in the proof, reading left to right. *)
Fixpoint first_reason (careful : bool) (G : assumptions) (p : proof) : option string :=
  match why_not careful G p with
  | Some why => Some why
  | None =>
      match p with
      | Var _ => None
      | Fun x A b => first_reason careful ((x, A) :: G) b
      | Use f a =>
          match first_reason careful G f with
          | Some why => Some why
          | None => first_reason careful G a
          end
      end
  end.

(** The proof as a tree, with what [check] says about every part. *)
Fixpoint json_proof (careful : bool) (G : assumptions) (p : proof) : string :=
  let says := ",""proves"":" ++ json_option (check careful G p) ++ "}" in
  match p with
  | Var x => "{""var"":" ++ quoted x ++ says
  | Fun x A b =>
      "{""fun"":" ++ quoted x ++ ",""of"":" ++ json_prop A ++
      ",""body"":" ++ json_proof careful ((x, A) :: G) b ++ says
  | Use f a =>
      "{""use"":" ++ json_proof careful G f ++ ",""on"":" ++ json_proof careful G a ++ says
  end.

Definition answer (verdict message rest : string) : string :=
  "{""verdict"":" ++ quoted verdict ++ ",""message"":" ++ quoted message ++ rest ++ "}".

(** The answer for a statement and a proof, as typed. *)
Definition judge (careful : bool) (goal term : list ascii) : string :=
  match whole statement goal with
  | Bad why => answer "unreadable" ("Can’t read the statement: " ++ why ++ ".") ""
  | Got A _ =>
      match whole proof_text term with
      | Bad why => answer "unreadable" ("Can’t read the proof: " ++ why ++ ".") ""
      | Got p _ =>
          let rest := ",""goal"":" ++ json_prop A ++ ",""proof"":" ++ json_proof careful [] p in
          match check careful [] p with
          | Some B =>
              if same B A then answer "accepted" ("Accepted: ⊢ " ++ text A) rest
              else answer "rejected" ("Rejected: this proves " ++ text B ++ ", which is a different statement.") rest
          | None =>
              answer "rejected"
                ("Rejected: " ++
                 match first_reason careful [] p with Some why => why | None => "it proves nothing" end ++ ".") rest
          end
      end
  end.

(** The characters before the first one numbered 1, and those after. *)
Fixpoint cut (rev cs : list ascii) : list ascii * list ascii :=
  match cs with
  | [] => (List.rev' rev, [])
  | c :: r => if Nat.eqb (nat_of_ascii c) 1 then (List.rev' rev, r) else cut (c :: rev) r
  end.

(** What the page calls. The input is `1` for the careful checker or `0`
    for the careless one, the statement, a character numbered 1, and the
    proof. *)
Definition run (input : string) : string :=
  match list_ascii_of_string input with
  | [] => answer "unreadable" "Nothing was sent." ""
  | c :: r => let '(goal, term) := cut [] r in judge (Ascii.eqb c "1") goal term
  end.

(** ## Examples

    Rocq runs these when it compiles the file. *)

Definition ask (careful goal term : string) : string :=
  run (careful ++ goal ++ String "001"%char term).
Definition begins (s t : string) : bool := String.prefix s t.
Definition accepted := "{""verdict"":""accepted""".
Definition rejected := "{""verdict"":""rejected""".
Definition unreadable := "{""verdict"":""unreadable""".

Example chain : begins accepted
  (ask "1" "(A -> B) → (B -> C) -> A -> C" "fun (f : A -> B) (g : B -> C) (a : A) => g (f a)") = true.
Proof. reflexivity. Qed.
Example mistake : begins rejected (ask "1" "(A -> B) -> B -> A" "fun (f : A -> B) (b : B) => f b") = true.
Proof. reflexivity. Qed.
Example self : begins rejected (ask "1" "B" "λ (x : A) ⇒ x x") = true.
Proof. reflexivity. Qed.
Example false_careful : begins rejected (ask "1" "False" "(fun (x : False) => x) (fun (a : A) => a)") = true.
Proof. reflexivity. Qed.
Example false_careless : begins accepted (ask "0" "False" "(fun (x : False) => x) (fun (a : A) => a)") = true.
Proof. reflexivity. Qed.
Example grouping : begins rejected (ask "1" "(A -> A) -> A" "fun (a : A) (b : A) => a") = true.
Proof. reflexivity. Qed.
Example nonsense : begins unreadable (ask "1" "A ->" "fun (a : A) => a") = true.
Proof. reflexivity. Qed.
Example leftover : begins unreadable (ask "1" "A -> A" "fun (a : A) => a)") = true.
Proof. reflexivity. Qed.

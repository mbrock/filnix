(** We place a byte function between its caller and a
    global object. A source context record disappears before
    emission. We check the resulting position of the whole
    procedure and inspect the actual store and load in it. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  PizlonateEvidenceProof Amd64ByteFamily Amd64ByteSource Amd64ByteOpenItems
  Amd64ByteOpenReuse Amd64ByteOpenSource Amd64ByteOpenRun Amd64ByteOpenCall
  Amd64ByteOpenEmit Amd64SequenceByte.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition invoke_byte :=
  PizlonateProof.enc_uitem (UIFunc
    (mkUFunc (TAtom "caller") (TAtom "export") (RClass W) [(P,TAtom "p")]
      [mkUBlock (TAtom "entry") []
        [UCore ir{ call %"v" : W = $"read_byte" (P %"p") }]
        ir{ ret %"v" }])).

Definition byte_slot :=
  PizlonateProof.enc_uitem (UIData (TAtom "slot") LExport 8 [Zero 8]).

Definition byte_neighbors n d :=
  TApp "module" [TList [TApp "context" [TAtom "caller";TList []];
    invoke_byte;byte_item "read_byte" n d;byte_slot]].

Definition middle_piece n d :=
  match compile_allocated_checks CMCombined (byte_neighbors n d) with
  | Pieces ps =>
      match force_pieces ps with
      | Some outputs => nth_error outputs 1
      | None => None
      end
  | _ => None
  end.

Example short_in_context : middle_piece 305419896 3 = Some [byte_code 305419896 3].
Proof. vm_compute. reflexivity. Qed.

Example wide_in_context : middle_piece (2^56) 7 = Some [byte_code (2^56) 7].
Proof. vm_compute. reflexivity. Qed.

(** ## Positions in the selected code

    A wide literal requires an extra instruction. The byte
    load and its address calculation both move down one
    line in that case. These offsets count from zero. *)

Definition has_lines lines i j writes d :=
  firstn (List.length writes) (skipn i lines) = writes /\
  firstn 2 (skipn j lines) = byte_body d None.

Example actual_positions :
  match middle_piece 305419896 3, middle_piece (2^56) 7 with
  | Some [short], Some [wide] =>
      has_lines short 27 30 (store_lines (ShortStore 305419896)) 3 /\
      has_lines wide 27 31 (store_lines (WideStore (2^56))) 7
  | _, _ => False
  end.
Proof. rewrite short_in_context, wide_in_context. vm_compute. repeat split. Qed.

Example refuse_duplicate :
  compile_allocated_checks CMCombined
    (TApp "module" [TList [byte_item "read_byte" 1 4;byte_item "read_byte" 2 5]]) =
    Refused "the checked module is not valid".
Proof. vm_compute. reflexivity. Qed.

(** ## Compiling the same neighbors with symbolic values

    We leave the stored word and the byte position open.
    The compiler accepts the surrounding caller and global
    object for every byte in the word. *)

Theorem byte_neighbors_compile n d :
  0 <= d < 8 ->
  exists ps, compile_allocated_checks CMCombined (byte_neighbors n d) = Pieces ps.
Proof.
  intro Range.
  change (exists ps, promoted_code CMCombined module_code_allocated (byte_neighbors n d) =
    Pieces ps).
  generalize module_code_allocated. intro emit.
  each_byte d Range. all: vm_compute; eexists; reflexivity.
Qed.

Definition neighbors_ir n d :=
  [IFunc ir_fn{ "export" "caller"(P % "p") -> (RClass W) {
     @"entry":
       call %"v" : W = $"read_byte" (P %"p")
       => ret %"v"
   } };
   IFunc (byte_function n d); IData (TAtom "slot") LExport 8 [Zero 8]].

Lemma neighbors_final n d :
  0 <= d < 8 ->
  final_module CMCombined (byte_neighbors n d) = Some (neighbors_ir n d).
Proof.
  intro Range. unfold neighbors_ir.
  change (IFunc (byte_function n d)) with (IFunc (named_byte "read_byte" n d)).
  rewrite <- (combined_byte _ _ _ Range). reflexivity.
Qed.

Lemma neighbors_emit n d :
  0 <= d < 8 ->
  exists outputs, force_pieces (module_code_allocated (neighbors_ir n d)) = Some outputs /\
    nth_error outputs 1 = Some [byte_code n d].
Proof.
  intro Range.
  cbn [force_pieces module_code_allocated neighbors_ir all_some map app].
  unfold item_piece_allocated.
  rewrite (emit_byte_anywhere _ n d Range). generalize (byte_code n d). intro code.
  vm_compute. eexists. split; reflexivity.
Qed.

Theorem selected_among_neighbors n d :
  0 <= d < 8 -> middle_piece n d = Some [byte_code n d].
Proof.
  intro Range.
  destruct (byte_neighbors_compile n d Range) as (ps & Build).
  destruct (allocated_valid _ _ _ (allocated_entry _ _ _ Build))
    as (md & Final & Valid & Pieces).
  rewrite (neighbors_final n d Range) in Final. injection Final as <-.
  destruct (neighbors_emit n d Range) as (outputs & Built & Here).
  unfold middle_piece. now rewrite Build, Pieces, Built.
Qed.

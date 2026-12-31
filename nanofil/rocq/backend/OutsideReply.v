(** We send two words to three adapters. One refuses the short packet.
    The others return a sixteen-byte packet and a pointer respectively. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values IRNotation.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage SelectIndirectLink OutsideReplay.
From Backend Require Provider OutsideRow ImageEnvironment ImageBuild ResolutionControl MachineReplay FastPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module E := ImageEnvironment.
Definition readfn := ir_fn{ "export" "fread"(P %"p", L %"x", L %"y", P %"f") -> (RClass L) {
  @"entry": => ret %"x"
} }.
Definition shortkey := "pizlonated2ET1434806".
Definition shorttable := E.Table (fun j => (shortkey,6456000)::ResolutionControl.names (ls miss) j)
  [E.Row (fn_name readfn) None [O] (E.Function 4096)] (fun _ _ n => n)
  (fun n => if name_eqb n (fn_name readfn) then Some (1434806,6451584) else None)
  (fun _ => false) (fun _ => []) 16.
Example built : ImageBuild.check shorttable 0 (src miss) (ls miss) (ResolutionControl.points (ls miss)) 1 = true.
Proof. vm_compute. reflexivity. Qed.
Definition required := 8 * Z.of_nat (List.length (fn_params readfn)).
Definition refused := ImageBuild.files shorttable 0 (src miss) (ls miss) (ResolutionControl.points (ls miss)) 1 built
  (fun _ x => if x =? 6456000 then Some shortkey else None)
  (E.Helpers (fun _ _ => None) (fun name u => if String.eqb name shortkey && (get_reg S64 RDX u <? required)
    then Some LibraryAbort else None)) (fun _ _ => None).
Definition shortinput := set_bytes
  (write_at S64 (write_at S64 (write_at S64 FastPair.data 4096 6451584) 4104 6456000) 4112 1434806) (initial true).
Definition decode name (u:machine) reason := name = shortkey /\ reason = Provider.ArgumentBytes 16 32.
Example short : checked refused shorttable = true /\
  match MachineReplay.replay refused (fun _ => None) (fun _ _ => None) 51 [] i 5 shortinput with
  | Some (_,j,p,u) => nth_error (ls miss O) p = Some generic_line /\ get_reg S64 RDX u = 16 /\
    match FunctionImage.step refused (fun _ => None) (fun _ _ => None) j p (fun _ => false) generic_line u with
    | Some (done (RuntimeStop name LibraryAbort),_) => Provider.stopped decode name u required LibraryAbort
    | _ => False end
  | _ => False end.
Proof. vm_compute. repeat split. Qed.

Definition reply u := set_reg S64 RDX 16 (set_reg S64 RAX 0
  (set_bytes (write_at S64 (bytes u) (tls u + thread_cc_inline_buffer) 37) u)).
Definition returning := ImageBuild.files (table miss false) 0 (src miss) (ls miss) (ResolutionControl.points (ls miss)) 1 G
  (fun _ x => if x =? adapter false then Some (key false) else None)
  (E.Helpers (fun name u => if String.eqb name (key false) then Some (reply u) else None) (fun _ _ => None))
  (fun _ _ => None).
Definition run n := MachineReplay.replay returning (fun _ => None) (fun _ _ => None) n [] i 5 (initial false).
Example sixteen : checked returning (table miss false) = true /\
  (match run 52 with
  | Some (_,_,p,u) => p = 67%nat /\ get_reg S64 RDX u = 16 /\
    result_space (CResult (TAtom "r") W) u /\ word_at u (tls u + thread_cc_inline_buffer) = 37
  | _ => False end) /\
  match run 61 with
  | Some (_,_,p,u) => p = 82%nat /\ get_reg S64 RDX u = 37
  | _ => False end.
Proof. vm_compute. repeat split; discriminate || reflexivity. Qed.

(** The caller expects a word. We set both a high bit and a nonzero
    lower so that reading a whole pointer would give a different answer. *)
Definition pkey := "pizlonated2ET142".
Definition pname := TAtom "strerror".
Definition ptable := E.Table (fun j => (pkey,4943600)::ResolutionControl.names (ls miss) j)
  [E.Row pname None [O] (E.Function 4096)] (fun _ _ n => n)
  (fun n => if name_eqb n pname then Some (142,7844576) else None)
  (fun _ => false) (fun _ => []) 16.
Example pbuilt : ImageBuild.check ptable 0 (src miss) (ls miss) (ResolutionControl.points (ls miss)) 1 = true.
Proof. vm_compute. reflexivity. Qed.
Definition preply u := set_reg S64 RDX 8 (set_reg S64 RAX 0
  (set_bytes (write_at S64 (write_at S64 (bytes u) (tls u + thread_cc_inline_buffer) 4294967333)
    (tls u + thread_cc_inline_aux_buffer) 4294967328) u)).
Definition pfiles := ImageBuild.files ptable 0 (src miss) (ls miss) (ResolutionControl.points (ls miss)) 1 pbuilt
  (fun _ x => if x =? 4943600 then Some pkey else None)
  (E.Helpers (fun name u => if String.eqb name pkey then Some (preply u) else None) (fun _ _ => None))
  (fun _ _ => None).
Definition pinput := set_bytes
  (write_at S64 (write_at S64 (write_at S64 FastPair.data 4096 7844576) 4104 4943600) 4112 142) (initial true).
Definition prun n := MachineReplay.replay pfiles (fun _ => None) (fun _ _ => None) n [] i 5 pinput.
Example pointer_to_word : checked pfiles ptable = true /\ fn_ret pairW = RClass W /\
  (match OutsideRow.lookup (ImageViews.at_file (view ptable) i) pname with
  | Some g => fn_ret g = RClass P /\ OutsideRow.object_tag (ImageViews.at_file (view ptable) i) pname = 142
  | _ => False end) /\
  (match prun 51 with
  | Some (_,_,p,u) => nth_error (ls miss O) p = Some generic_line /\ get_reg S64 RSI u = 4096 /\
    word_at u 4104 = 4943600
  | _ => False end) /\
  (match prun 52 with
  | Some (_,_,p,u) => p = 67%nat /\ get_reg S64 RDX u = 8 /\
    SelectGenericSend.cell_at u u 0 4294967333 4294967328
  | _ => False end) /\
  match prun 61 with
  | Some (_,_,p,u) => p = 82%nat /\ get_reg S64 RDX u = 37
  | _ => False end.
Proof. vm_compute. repeat split. Qed.

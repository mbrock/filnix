(** Two input files can define different strings with the same assembler
    name. We resolve private labels within their file and share one row
    between an exported object and the files that import it. We reject
    copied aliases, weak getters and conflicting shared function names. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64Checks Gimso SelectFootprint ImageViews SelectRuntime.
From Backend Require Plan Abi EmitData EmitInst.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The inventory includes every data object but only the functions
    whose addresses the image needs. A library has no file index. *)
Inductive object := Data (pair : cache) (readonly : bool) | Function (lower : Z).
Record row := Row {
  key : name; provider : option nat; readers : list nat; value : object
}.
Record table := WithOpaque {
  labels : nat -> list (string * Z);
  inventory : list row;
  reserve : nat -> option nat -> name -> name;
  fast : name -> option (Z * Z);
  outside : string -> bool;
  origins : nat -> ImageViews.origin_rows;
  singleton_base : Z;
  opaque_rows : list Z
}.
Definition Table labels rows reserve fast outside origins singleton :=
  WithOpaque labels rows reserve fast outside origins singleton [].
Record helpers := Helpers {
  answer : string -> machine -> option machine;
  stop : string -> machine -> option stop_reason
}.

Definition alone {A : Type} (xs : list A) := match xs with [x] => Some x | _ => None end.
Definition reads i r := existsb (Nat.eqb i) (readers r).
Definition owns i r := match provider r with Some j => Nat.eqb i j | None => false end.
Definition visible i r := owns i r || reads i r.
Definition rows T i := filter (visible i) (inventory T).
Definition named rs n := alone (filter (fun r => name_eqb n (key r)) rs).
Definition cache_name T i r := if visible i r then key r else reserve T i (provider r) (key r).
Definition library_labels T i := flat_map (fun r => match provider r, value r with
  | None, Data g _ => let s := name_text (cache_name T i r) in
    [((".LpizlonatedGP_" ++ s)%string,address g);(data_object_symbol s,payload_base g-16)]
  | None, Function b => [(function_object_symbol (name_text (key r)),b-16)]
  | _,_ => [] end) (inventory T).
Definition names T i := labels T i ++ library_labels T i.
Definition symbol T i s := option_map snd (alone (filter (fun p => String.eqb s (fst p)) (names T i))).
Definition runtime T H i := mkLinkage (symbol T i) (answer H) (stop H).

(** A caller must not mistake a function for a writable global.
    Whenever a [[getter]] returns live data, the table must name a
    data object with that address and the same read-only bit. *)
Definition getter_sound T H := forall r i b flag,
  In r (inventory T) -> In i (readers r) ->
  linked_data_getter (runtime T H i) (key r) b flag ->
  match value r with Data g ro => b = payload_base g /\ flag = ro | Function _ => False end.

(** Each imported data object has a helper result with its live header,
    even when the processor actually calls a compiled getter. *)
Definition getter_exists T H := forall r i g ro,
  In r (inventory T) -> In i (readers r) -> value r = Data g ro ->
  linked_data_getter (runtime T H i) (key r) (payload_base g) ro.

Definition pointer r := match value r with
  | Data g ro => let b := payload_base g in mkPtr b (object_cap (global_id b) ro)
  | Function b => mkPtr b (Fn (key r)) end.
Definition globals T i := map (fun r => (key r,pointer r)) (rows T i).
Fixpoint unique (xs : list string) := match xs with
  | [] => true | x :: rest => negb (existsb (String.eqb x) rest) && unique rest end.
Definition required r := match value r, readers r with
  | Function _, _ => true | _, _ :: _ => true | _, [] => false end.
Definition shared T := filter required (inventory T).
Definition getter r := getter_symbol (name_text (key r)).
Definition route T s := alone (filter (fun r => String.eqb s (getter r)) (shared T)).
Definition compiled T s := match route T s with
  | Some r => match provider r with Some _ => true | None => false end
  | None => false end.

(** In at least one state the loaded library returns this payload in
    both registers with a live global header and the listed read-only bit. *)
Definition library_getters T H := forall r i g ro,
  In r (inventory T) -> In i (readers r) -> provider r = None -> value r = Data g ro ->
  linked_data_getter (runtime T H i) (key r) (payload_base g) ro.
Definition library_sound T H := forall r i b flag,
  In r (inventory T) -> In i (readers r) -> provider r = None ->
  linked_data_getter (runtime T H i) (key r) b flag ->
  match value r with Data g ro => b = payload_base g /\ flag = ro | Function _ => False end.

(** A call to another file runs that file's code. When we check the
    caller alone, we need an example of how a data getter could return
    the right address. We construct a machine state for this proof.
    It does not describe a state of any run. *)
Definition pair_result b v := set_reg S64 RAX b (set_reg S64 RDX b v).
Definition witness b (ro : bool) := pair_result b (mkMachine (fun _ => 0) (fun _ => false)
  (fun x => if x =? b-2 then if ro then 2 else 0 else 0) (fun _ => true)).
Definition fake r v := match value r with
  | Data g ro => Some (witness (payload_base g) ro)
  | Function b => if word_at v (b-8) =? b + 131 * 2^48 then Some (pair_result b v) else None end.
Definition graft T H := Helpers (fun s v => match route T s with
  | Some r => match provider r with Some _ => fake r v | None => answer H s v end
  | None => answer H s v end) (stop H).

Definition data r := match value r with Data g ro => Some (g,ro) | _ => None end.
Definition caches T i := flat_map (fun r => match data r with
  | Some p => [(cache_name T i r,p)] | None => [] end) (inventory T).
Definition cache_at T i n := option_map snd (alone (filter (fun p => name_eqb n (fst p)) (caches T i))).
Definition imports T i := map key (filter (fun r => reads i r &&
  match value r with Data _ _ => true | _ => false end) (inventory T)).
Definition functions T := filter (fun r => match value r with Function _ => true | _ => false end) (inventory T).
Definition lower T n := option_map (fun r => ptr_addr (pointer r)) (named (functions T) n).
Definition image_env T i md := mkEnvironment md (globals T i) free_res (Some (lower T)) (opaque_rows T).
Definition foreign_function T n := match named (functions T) n with
  | Some r => match readers r with [] => false | _ => true end | None => false end.

(** A file can call the library only at names that the image does not
    serve itself. The runtime supplies the other call permissions and
    the memory model. The table supplies the caches and origin records. *)
Definition view_of T i w := World (fun s v => compiled T s = false /\ valid_call w s v)
  (borrows w) (represents_memory w)
  (lock_state w) (getter_pair w) (cache_at T i) (origins T i) (singleton_base T)
  (lower T) (fun b => In b (opaque_rows T)) (issued w) (fast T) (foreign_function T)
  (imports T i) (registered_frame w) (local_space w).
(** The compiler aligns each function object to sixteen bytes. A library
    can pack its static function objects consecutively at word boundaries. *)
Definition valid_base r := let b := ptr_addr (pointer r) in
  (16 <=? b) && (b <? 2^48) && Z.even b &&
  match value r with
  | Function _ => b mod (match provider r with Some _ => 16 | None => 8 end) =? 0
  | _ => true end.
(** An unnamed function needs the same address range and word alignment
    as a library function. It must not alias a named function. *)
Definition separate T := forallb (fun b => (16 <=? b) && (b <? 2^48) && (b mod 8 =? 0) &&
  negb (existsb (fun r => ptr_addr (pointer r) =? b)
  (functions T))) (opaque_rows T).
Definition coherent T := unique (map (fun r => name_text (key r)) (shared T)) &&
  (forallb valid_base (inventory T) && separate T).
Definition at_address T i s x := negb (outside T s) &&
  match alone (filter (fun p => String.eqb s (fst p)) (labels T i)) with
  | Some (_,y) => x =? y | None => false end.
Definition fits T i r := let b := ptr_addr (pointer r) in let s := name_text (key r) in
  negb (owns i r && reads i r) &&
  match value r with
  | Function _ => match provider r with None => true
      | Some _ => at_address T i (function_object_symbol s) (b-16) end
  | Data g _ => reads i r || (at_address T i (data_object_symbol s) (b-16) &&
      at_address T i (".LpizlonatedGP_" ++ s) (address g)) end.

(** A direct call requires a function. A copy alone can name either
    kind of object, so the link table must supply its kind. *)
Definition copy_ok md i rs n := match named rs n with
  | None => false
  | Some r => match Abi.getter_target (Abi.module_symbols md) n, find_direct n md,
                     find_alias n md, value r with
    | Plan.GetLocal _, Some (Semantics.Defined _), None, Function _ => owns i r
    | Plan.GetLocal _, None, None, Data _ _ => owns i r && Validate.data_named md n
    | Plan.GetExternal _, None, None, obj =>
        reads i r && negb (Validate.data_named md n) && negb (is_free_name n) &&
        match obj with Function _ => true | Data _ _ => negb (existsb (fun it => Validate.calls_global it n) md) end
    | _,_,_,_ => false end end.
(** A static initializer can publish a pointer without executing a
    copy. Its relocation needs the same visible target as a copy. *)
Definition item_ok md i rs it := match it with
  | IData n lk _ items => match EmitData.linkage_flags lk, named rs n with
    | Some (tag,fs), Some r => owns i r &&
        (match readers r with [] => true | _ => term_eqb tag (TAtom "export") end) &&
        (match value r with Data _ ro => Bool.eqb ro (EmitData.has_readonly fs) | _ => false end) &&
        forallb (fun x => match x with Sym k _ => copy_ok md i rs k | _ => true end) items
    | None,_ => match lk,items with LExternVariadic,[] => true | _,_ => false end
    | _,_ => false end
  | IFunc f => forallb (fun b => forallb (fun ins => match ins with
      | Let _ P Copy [Global n] => copy_ok md i rs n | _ => true end) (b_insts b)) (fn_blocks f)
  | _ => true end.

(** After checking a pointer, the interpreter looks for its body in
    the current file first. A definition or alias here must not divert
    a call to a function that another file owns. *)
Definition local_owner md i r :=
  match find_fn (mkGenv md [] free_res) (key r) with
  | Some _ => owns i r | None => true end.
Definition candidate T H i md := let rs := rows T i in
  if unique (map fst (names T i)) && unique (map (fun r => name_text (key r)) rs) &&
     coherent T && unique (map (fun p => name_text (fst p)) (caches T i)) &&
     forallb (fits T i) rs && forallb (item_ok md i rs) md && forallb (local_owner md i) (functions T)
  then Some (image_env T i md, runtime T H i) else None.

Definition constructor_claim := forall T H i md ge rt,
  getter_sound T H -> candidate T H i md = Some (ge,rt) -> environment_of md rt ge.

Definition lookup_claim := forall T H i md ge rt r,
  candidate T H i md = Some (ge,rt) -> In r (rows T i) ->
  lookup (key r) (ge_globals ge) = Some (pointer r).
Definition graft_claim := forall T H, coherent T = true -> library_getters T H ->
  library_sound T H -> getter_exists T (graft T H) /\ getter_sound T (graft T H).
Definition preserves_claim := forall T H i w, coherent T = true ->
  (forall s v, compiled T s = true -> ~ valid_call (view_of T i w) s v) ->
  honest (view_of T i w) (runtime T H i) -> honest (view_of T i w) (runtime T (graft T H) i).

(** The loader adds the image bias only to labels inside the executable.
    It supplies absolute addresses for library objects and fast entries,
    both runtime symbols and the loaded [[origin]] records. *)
Record layout := LayoutAt {
  bias : Z; library : name -> cache * bool; library_function : name -> Z;
  library_fast : name -> option (Z * Z); external : string -> Z;
  loaded_origins : nat -> ImageViews.origin_rows
}.
Definition shift L r := Row (key r) (provider r) (readers r)
  (match provider r, value r with
   | Some _, Data g ro => Data (Cache (bias L + address g) (bias L + payload_base g)) ro
   | Some _, Function b => Function (bias L + b)
   | None, Data _ _ => Data (fst (library L (key r))) (snd (library L (key r)))
   | None, Function _ => Function (library_function L (key r)) end).
Definition place L T (p : string * Z) :=
  (fst p,if outside T (fst p) then external L (fst p) else bias L + snd p).
Definition relocate L T := WithOpaque (fun i => map (place L T) (labels T i))
  (map (shift L) (inventory T)) (reserve T)
  (fun n => match named (functions T) n with
     | Some r => match provider r with
       | None => library_fast L n
       | Some _ => option_map (fun p => (fst p,bias L + snd p)) (fast T n) end
     | None => None end) (outside T) (loaded_origins L) (external L "filc_free_singleton" + 16)
  (opaque_rows T).
Definition admissible L T := 0 <= bias L /\ bias L mod 16 = 0 /\
  separate (relocate L T) = true /\
  forall r, In r (inventory T) -> match provider r with
  | Some _ => bias L + ptr_addr (pointer r) < 2^48
  | None => readers r <> [] /\ match value r with
      | Data _ _ => let b := payload_base (fst (library L (key r))) in 16 <= b < 2^48 /\ b mod 2 = 0
      | Function _ => let b := library_function L (key r) in 16 <= b < 2^48 /\ b mod 8 = 0 end end.
Definition layout_claim := forall T H i md L, admissible L T ->
  candidate T H i md <> None -> candidate (relocate L T) H i md <> None.

(** When the loader uses [Table], every function has a name. Moving
    the executable preserves this fact and adds no placement constraint. *)
Section Ordinary.
Variable T : table.
Hypothesis Empty : opaque_rows T = [].
Lemma separate_ordinary : separate T = true.
Proof. unfold separate. now rewrite Empty. Qed.
Lemma coherent_ordinary : coherent T = (unique (map (fun r => name_text (key r)) (shared T)) &&
  forallb valid_base (inventory T)).
Proof. unfold coherent. now rewrite separate_ordinary, andb_true_r. Qed.
Lemma image_env_ordinary i md : image_env T i md =
  mkEnvironment md (globals T i) free_res (Some (lower T)) [].
Proof. unfold image_env. now rewrite Empty. Qed.
Lemma relocate_ordinary L : relocate L T = Table (fun i => map (place L T) (labels T i))
  (map (shift L) (inventory T)) (reserve T)
  (fun n => match named (functions T) n with
     | Some r => match provider r with
       | None => library_fast L n
       | Some _ => option_map (fun p => (fst p,bias L + snd p)) (fast T n) end
     | None => None end) (outside T) (loaded_origins L) (external L "filc_free_singleton" + 16).
Proof. unfold relocate. now rewrite Empty. Qed.
Lemma admissible_ordinary L : admissible L T <-> 0 <= bias L /\ bias L mod 16 = 0 /\
  forall r, In r (inventory T) -> match provider r with
  | Some _ => bias L + ptr_addr (pointer r) < 2^48
  | None => readers r <> [] /\ match value r with
      | Data _ _ => let b := payload_base (fst (library L (key r))) in 16 <= b < 2^48 /\ b mod 2 = 0
      | Function _ => let b := library_function L (key r) in 16 <= b < 2^48 /\ b mod 8 = 0 end end.
Proof. unfold admissible. rewrite relocate_ordinary. split.
  - intros (Low & Align & _ & Rows). exact (conj Low (conj Align Rows)).
  - intros (Low & Align & Rows). exact (conj Low (conj Align (conj eq_refl Rows))).
Qed.
End Ordinary.

(** Two readers can each see an unambiguous name while the same
    helper would have to return two different objects. The image
    rejects both disagreements before it consults any helper. *)
Section Conflicts.
Let n := TAtom "stdout".
Let clash obj := Table (fun _ => [])
  [Row n None [0%nat] (Data (Cache 4096 8192) false); Row n None [1%nat] obj]
  (fun _ _ k => k) (fun _ => None) (fun _ => false) (fun _ => []) 16.
Example different_addresses : coherent (clash (Data (Cache 4096 16384) false)) = false.
Proof. reflexivity. Qed.
Example different_kinds : coherent (clash (Function 16384)) = false.
Proof. reflexivity. Qed.
End Conflicts.

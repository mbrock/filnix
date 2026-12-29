(** The first store checks the pointer. The addition and both later
    accesses use other names, but the machine still needs the address
    in the pointer's register. *)

From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Maps Syntax Validate IRNotation.
From Backend Require Import Asm Plan Layout Regs SelectDriver SelectFamilies SelectForwardForm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition again := [IFunc ir_fn{ "export" "again"(P %"p", L %"x") -> (RClass L) {
  @"entry": %"q" : A = (Check 0 8 Write 1) %"p";
    store Wl [%"q" + 0] <- %"x";
    %"y" : L = Add %"x", #1;
    store Wl [%"q" + 0] <- %"y";
    %"v" : L = (RawLoad LdL 0) %"q" => goto poll "exit";
  @"exit": => ret %"v"
} }].

Example held : valid again = Some true /\ forallb (family again) (items again) = true /\
  List.length (filter fam_forward (items again)) = 2%nat.
Proof. vm_compute. repeat split. Qed.

(** The allocator gives the sum its own register. We change the plan
    to put the sum in the pointer's register instead. Both later
    accesses must now fail the reuse test. *)
Definition clobber d x := let rc := context x in
  Item (index x) (fn x) (lowered x)
    (mkRCtx (rc_cx rc) (nm_add (TAtom d) HR10 (rc_reg rc)) (rc_class rc)
      (rc_saves rc) (rc_framed rc) (rc_sy rc)) (action x).

Example overwritten : existsb fam_forward (map (clobber "y") (items again)) = false.
Proof. vm_compute. reflexivity. Qed.

(** This function writes the same field twice and reads it back.
    The processor must use the address it checked for the second
    store when it reads the field. *)
Definition twice (op : Syntax.op) := [IFunc ir_fn{ "export" "twice"(P %"p", L %"x") -> (RClass L) {
  @"entry": %"first" : A = (Check 0 8 Write 1) %"p";
    store Wl [%"first" + 0] <- %"x";
    %"second" : A = (op) %"first", %"p";
    store Wl [%"second" + 0] <- %"x";
    %"v" : L = (RawLoad LdL 0) %"second" => goto poll "exit";
  @"exit": => ret %"v"
} }].

Example half_seed : let md := twice (HalfCheck Lower 0 8 Write 1) in
  valid md = Some true /\ forallb (family md) (items md) = true /\ existsb fam_forward (items md) = true.
Proof. vm_compute. repeat split. Qed.

Example renew_seed : let md := twice (Renew 0 8 Write 1) in
  valid md = Some true /\ forallb (family md) (items md) = true /\ existsb fam_forward (items md) = true.
Proof. vm_compute. repeat split. Qed.

(** The first [[poll]] runs before the check. The branch can then
    reuse the checked address on its left arm. If that arm starts
    with another poll, the collector may have reclaimed the object.
    Both paths into a join must preserve the checked address. *)
Definition diamond left right := [IFunc ir_fn{ "export" "again"(P %"p", W %"b") -> (RClass L) {
  @"entry": => goto poll "check";
  @"check": %"q" : A = (Check 0 8 Read 1) %"p";
    %"x" : L = (RawLoad LdL 0) %"q" => br %"b" ? edge(left) : "no";
  @"no": => goto edge(right);
  @"yes": %"v" : L = (RawLoad LdL 0) %"q" => goto "exit";
  @"exit": => ret %"x"
} }].

Example branch_seed : let md := diamond (To (TAtom "yes")) (To (TAtom "exit")) in
  valid md = Some true /\ forallb (family md) (items md) = true /\ existsb fam_forward (items md) = true.
Proof. vm_compute. repeat split. Qed.

Example poll_cut : existsb fam_forward (items (diamond (Poll (TAtom "yes")) (To (TAtom "exit")))) = false.
Proof. vm_compute. reflexivity. Qed.

Example join_seed : let md := diamond (To (TAtom "yes")) (To (TAtom "yes")) in
  valid md = Some true /\ existsb fam_forward (items md) = true.
Proof. vm_compute. repeat split. Qed.

(** The second load follows the join by one block. A poll on the
    longer path alone suffices to rule out reuse on both paths. *)
Definition fork edge2 := [IFunc ir_fn{ "export" "fork"(P %"p", W %"b") -> (RClass L) {
  @"entry": %"q" : A = (Check 0 16 Read 8) %"p";
    %"x" : L = (RawLoad LdL 0) %"q" => br %"b" ? "join" : "other";
  @"other": => goto edge(edge2);
  @"join": => goto "last";
  @"last": %"v" : L = (RawLoad LdL 8) %"q" => ret %"v"
} }].

Example upstream : let md := fork (To (TAtom "join")) in
  valid md = Some true /\ forallb (family md) (items md) = true /\ existsb fam_forward (items md) = true /\
  existsb fam_forward (items (fork (Poll (TAtom "join")))) = false.
Proof. vm_compute. repeat split. Qed.

(** Each iteration checks a fresh address before the branch. The [[phi]]
    writes the next decision to a different register. Moving that write
    to the address register invalidates the check. *)
Definition loop back := [IFunc ir_fn{ "export" "again"(P %"arg", W %"flag") -> RVoid {
  @"entry": => goto "start";
  @"start": (Flight (TAtom "p") Add [FAddress (Tmp (TAtom "arg")); FValue (Const 8)] (LowerOf (Tmp (TAtom "arg"))));
    %"q" : A = (Check 0 16 Read 8) %"p";
    %"x" : L = (RawLoad LdL 0) %"q" => br %"flag" ? "left" : "right";
  @"left": => goto "join";
  @"right": => goto "join";
  @"join" [%"i" : W = phi("left" => #0, "right" => #1)]: => goto "last";
  @"last": %"v" : L = (RawLoad LdL 8) %"q" => br %"i" ? edge(back) : "exit";
  @"exit": => ret void
} }].

Example phi_loop : let md := loop (Poll (TAtom "start")) in
  valid md = Some true /\ forallb (family md) (items md) = true /\ existsb fam_forward (items md) = true /\
  existsb fam_forward (map (clobber "i") (items md)) = false /\ valid (loop (To (TAtom "start"))) = Some false.
Proof. vm_compute. repeat split. Qed.

(** The middle block does not touch the pointer. Looking back just
    one jump misses the check that protects the second read. *)
Example two_hops : let md := [IFunc ir_fn{ "export" "chain"(P %"p") -> (RClass L) {
  @"entry": %"q" : A = (Check 0 16 Read 8) %"p";
    %"first" : L = (RawLoad LdL 0) %"q" => goto "middle";
  @"middle": => goto "last";
  @"last": %"second" : L = (RawLoad LdL 8) %"q" => ret %"second"
} }] in valid md = Some true /\ (exists os, Amd64Compiled.force_pieces (module_code_allocated md) = Some os) /\
  forallb (family md) (items md) = true /\
  existsb (fun x => let pm := LocatedAllocation.allocated_placement (fn x) (lowered x) (context x) in
    fam_forward x && negb (SelectForwardWindow.incoming [TAtom "last"] pm (fn x) (TAtom "last") (TAtom "p") (TAtom "q")))
    (items md) = true.
Proof. vm_compute. repeat split. eexists. reflexivity. Qed.

(** Four branches give sixteen paths through nine blocks. Each join
    reads the previous join's answer instead of retracing both paths. *)
Example diamonds : let md := [IFunc ir_fn{ "export" "diamonds"(P %"p", W %"b") -> (RClass L) {
  @"entry": %"q" : A = (Check 0 16 Read 8) %"p";
    %"x" : L = (RawLoad LdL 0) %"q" => br %"b" ? "one" : "a";
  @"a": => goto "one";
  @"one": => br %"b" ? "two" : "b";
  @"b": => goto "two";
  @"two": => br %"b" ? "three" : "c";
  @"c": => goto "three";
  @"three": => br %"b" ? "last" : "d";
  @"d": => goto "last";
  @"last": %"v" : L = (RawLoad LdL 8) %"q" => ret %"v"
} }] in valid md = Some true /\ forallb (family md) (items md) = true /\ existsb fam_forward (items md) = true.
Proof. vm_compute. repeat split. Qed.

(** One eight-byte check covers a double and a later read of its low
    four bytes as a single. The second load reuses the first check. *)
Example two_widths : let md := [IFunc ir_fn{ "export" "low"(P %"p") -> (RClass Single) {
  @"entry": %"q" : A = (Check 0 8 Read 1) %"p";
    %"wide" : Double = (RawLoad LdD 0) %"q";
    %"low" : Single = (RawLoad LdS 0) %"q" => ret %"low"
} }] in valid md = Some true /\ forallb (family md) (items md) = true /\
  existsb SelectLoadForm.fam_load (items md) = true /\ existsb fam_forward (items md) = true.
Proof. vm_compute. repeat split. Qed.

(** Five integers occupy the registers that survive a [[poll]]. The
    check must read the address from the frame before the load can
    use it, even though the arithmetic later frees those registers. *)
Example spilled_base : let md := [IFunc ir_fn{ "export" "read"(L %"a", L %"b", L %"c", L %"d", L %"e", P %"p") -> (RClass L) {
  @"entry": => goto poll "read";
  @"read": %"q" : A = (Check 0 8 Read 1) %"p";
    %"x" : L = (RawLoad LdL 0) %"q";
    %"ab" : L = Add %"a", %"b"; %"cd" : L = Add %"c", %"d";
    %"ex" : L = Add %"e", %"x"; %"sum" : L = Add %"ab", %"cd";
    %"v" : L = Add %"sum", %"ex" => ret %"v"
} }] in valid md = Some true /\ forallb (family md) (items md) = true /\
  existsb (fun x => SelectLoadForm.fam_load x &&
    match nm_find (TAtom "p") (rc_reg (context x)) with None => true | _ => false end) (items md) = true.
Proof. vm_compute. repeat split. Qed.

(** The poll leaves both parts of the address in the frame. The
    processor reloads the base and adds the index from its slot
    before checking the resulting pointer. *)
Example spilled_index : let md := [IFunc ir_fn{ "export" "at"(L %"a", L %"b", L %"c", L %"d", L %"e", P %"p", L %"index") -> (RClass L) {
  @"entry": => goto poll "read";
  @"read": %"field" = %"p" +p %"index";
    %"q" : A = (Check 0 8 Read 1) %"field";
    %"x" : L = (RawLoad LdL 0) %"q";
    %"ab" : L = Add %"a", %"b"; %"cd" : L = Add %"c", %"d";
    %"ex" : L = Add %"e", %"x"; %"sum" : L = Add %"ab", %"cd";
    %"v" : L = Add %"sum", %"ex"; %"z" : L = Add %"v", %"a";
    %"w" : L = Add %"z", %"b"; %"y" : L = Add %"w", %"c";
    %"r" : L = Add %"y", %"d"; %"t" : L = Add %"r", %"e" => ret %"t"
} }] in valid md = Some true /\ forallb (family md) (items md) = true /\
  existsb (fun x => SelectLoadForm.fam_load x &&
    match action x, nm_find (TAtom "p") (rc_reg (context x)), nm_find (TAtom "index") (rc_reg (context x)) with
    | Instruction _ _ _ (EFlightFused _ _ _ _ _ _ _ _),None,None => true | _,_,_ => false end) (items md) = true.
Proof. vm_compute. repeat split. Qed.

(** The displacement exceeds the signed field of an effective address
    instruction. The processor must add all 64 bits before the [[check]]. *)
Example wide_index : let md := [IFunc ir_fn{ "export" "far"(P %"p") -> (RClass L) {
  @"entry": %"field" = %"p" +p #4294967296;
    %"q" : A = (Check 0 8 Read 1) %"field";
    %"x" : L = (RawLoad LdL 0) %"q" => ret %"x"
} }] in valid md = Some true /\ forallb (family md) (items md) = true /\
  existsb (fun x => SelectLoadForm.fam_load x && match action x with
    | Instruction _ _ _ (EFlightFused _ _ _ Add _ _ _ _) => true | _ => false end) (items md) = true.
Proof. vm_compute. repeat split. Qed.

(** The [[flight]] takes the address from an integer and the [[lower]]
    from a different argument. The check must use both inputs. *)
Example copied_address : let md := [IFunc ir_fn{ "export" "copied"(P %"p", L %"bits") -> (RClass L) {
  @"entry": (Flight (TAtom "field") Copy [FValue (Tmp (TAtom "bits"))] (LowerOf (Tmp (TAtom "p"))));
    %"q" : A = (Check 0 8 Read 1) %"field";
    %"x" : L = (RawLoad LdL 0) %"q" => ret %"x"
} }] in valid md = Some true /\ (exists os, Amd64Compiled.force_pieces (module_code_allocated md) = Some os) /\
  forallb (family md) (items md) = true /\
  existsb (fun x => SelectLoadForm.fam_load x && match action x with
    | Instruction _ _ _ (EFlightFused _ _ _ Copy _ _ _ _) => true | _ => false end) (items md) = true.
Proof. vm_compute. repeat split. eexists. reflexivity. Qed.

(** Subtracting an index moves the address back from the end of an
    object. The check still uses the original pointer's lower. *)
Example backwards : let md := [IFunc ir_fn{ "export" "back"(P %"p", L %"index") -> (RClass L) {
  @"entry": (Flight (TAtom "field") Sub [FAddress (Tmp (TAtom "p")); FValue (Tmp (TAtom "index"))] (LowerOf (Tmp (TAtom "p"))));
    %"q" : A = (Check 0 8 Read 1) %"field";
    %"x" : L = (RawLoad LdL 0) %"q" => ret %"x"
} }] in valid md = Some true /\ forallb (family md) (items md) = true /\
  existsb (fun x => SelectLoadForm.fam_load x && match action x with
    | Instruction _ _ _ (EFlightFused _ _ _ Sub _ _ _ _) => true | _ => false end) (items md) = true.
Proof. vm_compute. repeat split. Qed.

(** A single [[check]] covers two fields. The second load needs the
    original lower to find the shadow entry eight bytes farther on.
    Returning the base keeps its lower live until both reads finish. *)
Definition fields result := [IFunc ir_fn{ "export" "fields"(P %"p") -> (RClass P) {
  @"entry": %"q" : A = (Check 0 16 Read 8) %"p";
    %"first" : L = (RawLoad LdL 0) %"q";
    %"second" : P = (RawLoadPointer 8 load_effects) %"q" => ret val(result)
} }].

Example second_field : let md := fields (Tmp (TAtom "p")) in
  valid md = Some true /\ forallb (family md) (items md) = true /\ existsb fam_forward (items md) = true.
Proof. vm_compute. repeat split. Qed.

(** The function returns the second field and never uses the base
    pointer again. The machine still needs the pointer's address and
    [[lower]] to read that field. *)
Example held_probe : let md := fields (Tmp (TAtom "second")) in
  valid md = Some true /\ (exists os, Amd64Compiled.force_pieces (module_code_allocated md) = Some os) /\
  forallb (family md) (items md) = true /\
  existsb (fun x => fam_forward x && match action x with
    | Instruction ord eb off _ => match nth_error (fn_blocks (fn x)) ord with
      | Some b => negb (SelectForwardUse.path_use (fn x) (b_label b) (TAtom "p")
          (SelectForwardUse.forward_suffix b eb off) (b_jump b))
      | None => false end
    | _ => false end) (items md) = true.
Proof. vm_compute. repeat split. eexists. reflexivity. Qed.

(** The machine adds eight to the address to point at the next field.
    Both fields belong to the same object, so the [[flight]] writes
    the same [[lower]] back to the stack. *)
Example shared_lower : let md := [IFunc ir_fn{ "export" "pair"(P %"p") -> (RClass P) {
  @"entry": %"q" : A = (Check 0 16 Read 8) %"p";
    %"first" : L = (RawLoad LdL 0) %"q";
    (Flight (TAtom "field") Add [FAddress (Tmp (TAtom "p")); FValue (Const 8)] (LowerOf (Tmp (TAtom "p"))));
    %"second" : L = (RawLoad LdL 8) %"q" => ret %"field"
} }] in valid md = Some true /\ (exists os, Amd64Compiled.force_pieces (module_code_allocated md) = Some os) /\
  forallb (family md) (items md) = true /\
  existsb (fun x => let pm := LocatedAllocation.allocated_placement (fn x) (lowered x) (context x) in
    fam_forward x && negb (SelectForwardWindow.avoids pm (Located.pm_lower pm (TAtom "p")) (TAtom "field")) &&
    match action x with
    | Instruction ord eb off _ => match nth_error (fn_blocks (fn x)) ord with
      | Some b => negb (SelectForwardUse.path_use (fn x) (b_label b) (TAtom "p")
          (SelectForwardUse.forward_suffix b eb off) (b_jump b))
      | None => false end
    | _ => false end)
    (items md) = true.
Proof. vm_compute. repeat split. eexists. reflexivity. Qed.

(** The poll leaves both the pointer and the word in frame slots.
    The second store reloads the pointer and adds one to the address.
    The load reads the first byte, so it needs no addition. *)
Example spilled_byte : let md := [IFunc ir_fn{ "export" "put"(L %"a", L %"b", L %"c", L %"d", L %"e", P %"p", W %"word") -> (RClass L) {
  @"entry": => goto poll "write";
  @"write": %"q" : A = (Check 0 2 Write 1) %"p";
    store Wb [%"q" + 0] <- %"word";
    store Wb [%"q" + 1] <- #1;
    %"byte" : L = (RawLoad (LdNarrow Ub) 0) %"q";
    %"ab" : L = Add %"a", %"b"; %"cd" : L = Add %"c", %"d";
    %"ae" : L = Add %"a", %"e"; %"bc" : L = Add %"b", %"c";
    %"de" : L = Add %"d", %"e";
    %"ab2" : L = Add %"a", %"b"; %"cd2" : L = Add %"c", %"d";
    %"sum" : L = Add %"ab2", %"cd2"; %"v" : L = Add %"sum", %"e" => ret %"v"
} }] in valid md = Some true /\ (exists os, Amd64Compiled.force_pieces (module_code_allocated md) = Some os) /\
  forallb (family md) (items md) = true /\ List.length (filter fam_forward (items md)) = 2%nat /\
  existsb (fun x => SelectStoreForm.fam_store x &&
    match nm_find (TAtom "p") (rc_reg (context x)), nm_find (TAtom "word") (rc_reg (context x)) with
    | None,None => true | _,_ => false end) (items md) = true.
Proof. vm_compute. repeat split. eexists. reflexivity. Qed.

(** This leaf function saves the thread pointer without linking a
    [[frame]]. Its second store reuses the first store's permission
    to write the low byte of the same long integer. *)
Example low_word : let md := [IFunc ir_fn{ "export" "put"(P %"p", L %"long") -> RVoid {
  @"entry": %"q" : A = (Check 0 4 Write 1) %"p";
    store Ww [%"q" + 0] <- %"long";
    store Wb [%"q" + 0] <- %"long" => ret void
} }] in valid md = Some true /\ forallb (family md) (items md) = true /\
  existsb SelectStoreForm.fam_store (items md) = true /\
  existsb (fun x => negb (rc_framed (context x)) && fam_forward x) (items md) = true.
Proof. vm_compute. repeat split. Qed.

(** Checking a local does not disturb the earlier heap [[check]].
    The next store and load both use the original heap address. *)
Example across_local : let md := [IFunc ir_fn{ "export" "apart"(P %"p") -> (RClass W) {
  @"entry": alloca "cell" 4;
    %"q" : A = (Check 0 4 Write 1) %"p";
    store Ww [%"q" + 0] <- #1;
    %"here" : A = (CheckLocal (TAtom "cell") 0 4 Write 1);
    store Ww [%"here" + 0] <- #2;
    store Ww [%"q" + 0] <- #3;
    %"v" : W = (RawLoad (LdNarrow Sw) 0) %"q" => ret %"v"
} }] in valid md = Some true /\ forallb (family md) (items md) = true /\
  List.length (filter fam_forward (items md)) = 2%nat.
Proof. vm_compute. repeat split. Qed.

(** Both stores use the same write permission. The second changes
    only the low four bytes of the double. *)
Example float_stores : let md := [IFunc ir_fn{ "export" "put"(P %"p", Double %"d", Single %"s") -> RVoid {
  @"entry": %"q" : A = (Check 0 8 Write 1) %"p";
    store Wd [%"q" + 0] <- %"d";
    store Ws [%"q" + 0] <- %"s" => goto poll "exit";
  @"exit": => ret void
} }] in valid md = Some true /\ forallb (family md) (items md) = true /\
  existsb SelectStoreForm.fam_store (items md) = true /\ existsb fam_forward (items md) = true.
Proof. vm_compute. repeat split. Qed.

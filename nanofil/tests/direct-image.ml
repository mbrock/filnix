(* The executable supplies one link unit. Keep the source and line numbers
   in link order, including private symbols with the same spelling. *)
module Big = Big_int_Z
let z = Big.big_int_of_string
let zero = z "0"
let int = int_of_string
let root = Sys.argv.(1) ^ "/"
let dir = Sys.argv.(2) ^ "/"
let scanned = Array.length Sys.argv = 4 && Sys.argv.(3) = "scanned"
let portable = scanned || (Array.length Sys.argv = 4 && Sys.argv.(3) = "portable")
let mixed = portable || (Array.length Sys.argv = 4 && Sys.argv.(3) = "mixed")
let read p = In_channel.with_open_bin p In_channel.input_all
let lines p = In_channel.with_open_bin (dir ^ p) In_channel.input_lines
let records p f = List.iter (fun s -> f (String.split_on_char ' ' s)) (lines p)
let names = Array.of_list (lines "objects")
let count = Array.length names
let ids = enumerate count
let num = number0 count
let unit_at _ = 0
let objects = Array.map (fun f -> String.sub f 9 (String.length f - 15)) names
let modules = Array.map (fun f ->
  let input = reader (read (root ^ "terms/" ^ f)) in
  let md = Option.get (decode_module (Option.get (input ()))) in
  assert (input () = None); md) names
let source i = modules.(i)
let outputs = Array.map (fun md -> Option.get (force_pieces (module_code_allocated md))) modules
let code = Array.mapi (fun i os ->
  let ls = output_lines os in
  let asm = read (root ^ "asm/" ^ objects.(i) ^ ".s") in
  assert (String.concat "" (rev_lines_parts (List.rev ls) []) = asm); ls) outputs
let layout = In_channel.with_open_bin (dir ^ "layout.tsv") (fun ch ->
  Array.mapi (fun i ls -> List.mapi (fun p _ ->
    match String.split_on_char '\t' (input_line ch) with
    | [obj;j;x;q] when obj = objects.(i) && int j = p -> z x, p = int q
    | _ -> failwith "line order") ls) code)
let points i = layout.(i)
let labels = Array.mapi (fun i ls -> List.fold_left2 (fun acc l (x,_) -> match l with
  | Label (LSym s) -> (s,x)::acc | _ -> acc) [] ls (points i)) code
let add i s x = match List.assoc_opt s labels.(i) with
  | None -> labels.(i) <- (s,x)::labels.(i)
  | Some y -> assert (x = y)
let relocations = Array.make count []
let patches i = relocations.(i)
let origins = ref []
let bytes = Hashtbl.create 1024
let store a size v = for j = 0 to size - 1 do
  Hashtbl.replace bytes (a+j) (Big.big_int_of_int ((v lsr (8*j)) land 255)) done
let defs = Hashtbl.create 1024
let generics = Hashtbl.create 16
let entries = Hashtbl.create 128
let () = records "table" (function
  | ["origin";i;n;k;o;a;r;s;l] ->
    origins := (int i,n,k,z o,z a)::!origins;
    store (int a+16) 4 (int r); store (int a+36) 4 (int s); store (int a+40) 4 (int l)
  | ["function";i;n;b;tag;x] ->
    assert (original (TAtom n));
    if mixed then begin
      if Hashtbl.mem entries (int i,n) then failwith ("duplicate function: " ^ n);
      Hashtbl.add entries (int i,n) (z b,z tag,z x)
    end;
    if tag="0" && i="-1" then Hashtbl.add generics n (z x);
    Hashtbl.add defs (int i,n) (Function (z b), if tag="0" then None else Some (z tag,z x))
  | ["data";i;n;gp;b] ->
    assert (original (TAtom n));
    let ro = int i >= 0 && List.exists (function
      | IData (k,lk,_,_) when name_text k = n -> has_readonly (snd (Option.get (linkage_flags lk)))
      | _ -> false) (source (int i)) in
    Hashtbl.add defs (int i,n) (Data ({address0=z gp; payload_base=z b},ro),None)
  | ["patch";i;s;x] -> relocations.(int i) <- (s,z x)::patches (int i)
  | _ -> failwith "bad table row")
let pairs = List.map (fun line -> match String.split_on_char ' ' line with
  | [i;a;j;b;n;s] -> (((((int i,int a),int j),int b),int n),s)
  | _ -> failwith "bad span") (lines "pairs")
let () = records "calls" (function
  | [i;_;s;x] -> (match List.assoc_opt s (patches (int i)) with
    | Some y -> assert (y = z x) | None -> add (int i) s (z x))
  | _ -> failwith "bad call")
let exports = Hashtbl.create 128
let uses = Hashtbl.create 128
let () = Array.iteri (fun i md -> List.iter (function
  | IFunc f when f.fn_linkage = TAtom "export" -> Hashtbl.add exports (name_text f.fn_name) i
  | IData (_,LExternVariadic,_,[]) -> ()
  | IData (n,lk,_,_) when fst (Option.get (linkage_flags lk)) = TAtom "export" -> Hashtbl.add exports (name_text n) i
  | _ -> ()) md) modules
let () = Array.iteri (fun i md ->
  let use n =
    let k = name_text n in
    let j = if Hashtbl.mem defs (i,k) then i else Option.value ~default:(-1) (Hashtbl.find_opt exports k) in
    if not (Hashtbl.mem defs (j,k)) then failwith (objects.(i)^": no object for "^k);
    let rs = Option.value ~default:[] (Hashtbl.find_opt uses (j,k)) in
    Hashtbl.replace uses (j,k) (if i=j || List.mem i rs then rs else i::rs) in
  List.iter (function
    | IData (_,LExternVariadic,_,[]) -> ()
    | IData (n,_,_,items) ->
        use n;
        List.iter (function Sym (k,_) -> use k | _ -> ()) items
    | IFunc f -> List.iter (fun b -> List.iter (function
        | Call (_,Global n,_) ->
            (match find_direct n md with
             | Some (Defined g) when variadic_func g -> use n
             | None when find_alias n md=None -> use n
             | _ -> ())
        | Let (_,P,Copy,[Global n]) -> use n
        | _ -> ()) b.b_insts) f.fn_blocks
    | _ -> ()) md) modules
(* The caller outside the image can hold main even when no file in the
   image takes its address. Preserve any readers the scan already found. *)
let () = if mixed then begin
  let key = Hashtbl.find exports "main", "main" in
  if not (Hashtbl.mem defs key) then failwith "missing main function object";
  if not (Hashtbl.mem uses key) then Hashtbl.add uses key []
end
let providers = ref []
let inventory = Hashtbl.fold (fun (j,k) readers acc ->
  let value0,fast = Hashtbl.find defs (j,k) in
  let key1 = TAtom k in
  (match value0 with
   | Function b ->
     Option.iter (fun (tag,x) ->
       List.iter (fun i -> add i (impl_symbol tag k) x) readers) fast;
     if j >= 0 then begin
       List.iter (fun i -> add i ("pizlonatedFO_"^k) (Big.sub_big_int b (z "16"))) readers;
       if Hashtbl.find_opt exports k = Some j then providers := (key1,List.nth ids j)::!providers
     end
   | Data _ -> ());
  { key1; provider=(if j<0 then None else Some j); readers; value0 }::acc) uses []
let public = !providers
(* Check the original names and emitted bytes before qualifying private
   definitions. The relabelling changes names, never line addresses. *)
let mappings = Array.of_list (Option.get (private_prepare (Array.to_list modules)))
let () = assert (private_rows (Array.to_list mappings) inventory)
let renamed i n = private_rename mappings.(i) n
let fasts = Hashtbl.create 128
let inventory = List.map (fun r ->
  let j = Option.value ~default:(-1) r.provider in
  let key1 = if j<0 then r.key1 else renamed j r.key1 in
  Option.iter (fun x -> Hashtbl.replace fasts key1 x) (snd (Hashtbl.find defs (j,name_text r.key1)));
  {r with key1}) inventory
let () = origins := List.map (fun (i,n,k,o,a) -> i,name_text (renamed i (TAtom n)),k,o,a) !origins
let code = Array.mapi (fun i ls ->
  let updated = Option.get (private_relabel mappings.(i) (source i) ls) in
  let sym = Hashtbl.create 32 in
  List.iter2 (fun x y -> match x,y with
   | Label (LSym s),Label (LSym t) when s<>t -> Hashtbl.add sym s t
   | _ -> ()) ls updated;
  labels.(i) <- List.map (fun (s,x) -> Option.value ~default:s (Hashtbl.find_opt sym s),x) labels.(i);
  Hashtbl.iter (fun k dst ->
    if List.mem_assoc (getter_symbol k) labels.(i) then add i (impl_symbol zero k) dst) generics;
  updated) code
(* Every runtime resolves every registered function object. Add the
   qualified definitions here. ImageEnvironment supplies library labels. *)
let () = Array.iteri (fun i _ -> List.iter (fun r -> match r.value0 with
  | Function b when Option.is_some r.provider ->
      add i ("pizlonatedFO_" ^ name_text r.key1) (Big.sub_big_int b (z "16"))
  | _ -> ()) inventory) labels
let modules = Array.mapi (fun i md -> private_qualify mappings.(i) md) modules
let source i = modules.(i)
let listing i = code.(i)
let outputs = Array.map (fun md -> Option.get (force_pieces (module_code_allocated md))) modules
let table = {labels0=(fun i -> labels.(i)); inventory;
  reserve=(fun _ j n -> TAtom (Printf.sprintf "reserve.%d.%s" (Option.value ~default:(-1) j) (name_text n)));
  fast=Hashtbl.find_opt fasts; outside=(fun _ -> false);
  origins0=(fun i -> List.map (fun (j,n,k,o,a) -> ((if i=j then Some (n,k) else None),o),a) !origins);
  singleton_base=zero; opaque_rows=[]}
let choose i x = List.find_map (fun (s,y) -> if x=y then Some s else None) labels.(num i)
let relocate = resolve table patches
let views = {shared_world=view table 0 arena_world; rows_of=(fun i -> cache_at table (num i));
  imports_of=(fun i -> imports table (num i)); origins_of=(fun i -> table.origins0 (num i))}
let main = match find_direct (TAtom "main") (source (Hashtbl.find exports "main")) with
  | Some (Defined f) -> f | _ -> failwith "no main"
(* Proof arguments erase. When ImageBuild refuses, the later decisions
   describe only the candidate, never an instance of DirectBuild.safe. *)
let raw = files table zero source listing points count choose inert (fun _ _ -> None)
(* The manifest can now identify a private function by its qualified
   object key without adding its original name to the exports. *)
let providers = private_owners count table source listing public
let linked = image0 count raw views providers
let locate = image_lookup count points zero
let rel id = relocate (num id)
let scope _ _ = true
(* Register one ABI per reader and name, only for calls matching the
   linked fast signature. The runtime still owes LibraryOffer.contract. *)
let registrations = Array.mapi (fun i md ->
  let found = Hashtbl.create 32 in
  List.iter (function IFunc f -> List.iter (fun b -> List.iter (function
    | Call (d, Global n, args) when not (List.mem_assoc n providers) ->
      (match table.fast n, call_signature d args, List.assoc_opt (getter_symbol (name_text n)) labels.(i) with
       | Some (signature0,destination1), Some tag, Some getter1 when signature0 = tag ->
         let r = {signature0; getter1; destination1; result=result_ret d; params=List.map arg_class0 args} in
         (match Hashtbl.find_opt found n with
          | None -> Hashtbl.add found n (Some r)
          | Some old when old <> Some r -> Hashtbl.replace found n None
          | _ -> ())
       | _ -> ())
    | _ -> ()) b.b_insts) f.fn_blocks | _ -> ()) md;
  fun n -> Option.join (Hashtbl.find_opt found n)) modules
(* ELF supplies generic addresses but no result type or fixed prefix.
   These declarations are assumptions of the measured candidate. *)
let generic_abi = function
  | "zmemmove" -> Some (RVoid, [P; P; L])
  | "error" -> Some (RVoid, [W; W; P])
  | "printf" | "wprintf" -> Some (RClass W, [P])
  | "sprintf" | "fprintf" -> Some (RClass W, [P; P])
  | "snprintf" -> Some (RClass W, [P; L; P])
  | "open" -> Some (RClass W, [P; W])
  | "open64" when mixed -> Some (RClass W, [P; W])
  | "fchmod" when mixed -> Some (RClass W, [W; W])
  | "fchown" when mixed -> Some (RClass W, [W; W; W])
  | "fcntl" -> Some (RClass W, [W; W])
  | _ -> None
let library id n =
  let k = name_text n and i = num id in
  match Hashtbl.find_opt generics k, generic_abi k with
  | Some destination1, Some (result,params) ->
    Option.map (fun getter1 -> {signature0=zero; getter1; destination1; result; params})
      (List.assoc_opt (getter_symbol k) labels.(i))
  | _ -> registrations.(i) n

(* Run the driver as `driver ROOT DIR mixed` for one public entry. Use
   `portable` instead of `mixed` to check named fast entries and remote
   variadic providers against the recorded function objects. `scanned`
   uses the same inputs but checks nested calls in the destination files.
   No mode supplies runtime services or rules out unnamed targets. ROOT
   supplies the terms and assembly, as for a report. DIR contains the
   relocated objects, layout.tsv, calls, pairs and table plus initial
   (registers and stack limit), state (runtime labels and frame metadata),
   headers (function entries) and snapshot (packet, roots, words and maps).
   Portable replay merges body.words when present. For residual words
   it needs DIR/permissions from direct-image-permissions.py. Read-only
   mappings at entry do not establish that the runtime preserves them.
   An optional `local-space LO HI` state row declares a modeled half-open
   interval for IR local identities. EntryStorage.locals checks it against
   the initial heap and the image's bound. It adds no machine mappings
   and does not establish that the runtime preserves the reserve.
   The driver exits 0 on acceptance, 1 on refusal and 2 on missing input.
   It models library ABIs, adapter aliases, getter answers and handle
   identities. It does not certify the recording or runtime. *)
let replay_mixed () =
  let start = List.nth ids (Hashtbl.find exports "main") in
  let md = source (num start) in
  let label = match Option.bind (List.find_index ((=) (IFunc main)) md) (entry_select md) with
    | Some (_,label) -> label | None -> failwith "unsupported main entry" in
  let limit,sp,tls,marker,entry,caller = match lines "initial" with
    | [line] -> (match String.split_on_char ' ' line with
      | [l;s;t;b;m;c] -> z l,z s,z t,z b,z m,z c
      | _ -> failwith "bad initial registers")
    | _ -> failwith "expected one initial record" in
  let packet = ref None and storage = ref M.empty and maps = ref [] in
  let frames = ref [] and globals = ref [] and opaque = ref [] in
  let data = ref [] and keep = ref [] and handles = ref [] in
  let warm = Hashtbl.create 16 in
  let modulus = Big.power_int_positive_int 2 64 in
  let record supplemental p w =
    let a = z p and value = z w in
    if Big.lt_big_int a (z "8") || Big.ge_big_int a modulus || Big.mod_big_int a (z "8") <> zero ||
       Big.sign_big_int value < 0 || Big.ge_big_int value modulus then failwith ("invalid word: " ^ p);
    match M.find (word_index a) !storage with
    | None -> storage := record_words a [value] !storage
    | Some old when old <> value -> failwith ("conflicting word: " ^ p)
    | Some _ when not supplemental -> failwith ("repeated snapshot word: " ^ p)
    | Some _ -> () in
  records "snapshot" (function
    | ["packet";n;a;e;r] when !packet = None -> packet := Some (z n,id (z a),id (z e),z r)
    | "frame"::p::q::o::a::n::j::k::ws when int n = List.length ws ->
        frames := (((((z p,z q),z o),z a),List.map z [n;j;k]),List.map z ws)::!frames
    | ["global";i;n;g;b;x;y] ->
        globals := ((((z i,n),z g),z b),[z x;z y])::!globals;
        if i = "-1" then begin
          if x <> b || y <> b then failwith ("missing warm getter: " ^ n);
          Hashtbl.add warm (getter_symbol n) (z b)
        end
    | "data"::b::u::t::seen::ws when seen = "0" || seen = "1" ->
        data := ((((z b,z u),z t),[]),List.map z ws)::!data;
        if seen = "1" then keep := id (z b)::!keep
    | "handle"::b::u::t::ws -> handles := (((z b,z u),z t),List.map z ws)::!handles
    | ["opaque";b] -> opaque := z b::!opaque
    | ["word";p;w] -> record false p w
    | ["map";l;h] when Big.lt_big_int (z l) (z h) -> maps := (z l,z h)::!maps
    | kind::_ -> failwith ("invalid snapshot row: " ^ kind)
    | [] -> failwith "empty snapshot row");
  if portable && Sys.file_exists (dir ^ "body.words") then
    records "body.words" (function
      | ["word";p;w] -> record true p w
      | _ -> failwith "invalid body.words row");
  let n,a,e,rdx = match !packet with Some p -> p | None -> failwith "missing packet" in
  let storage = !storage and frames = List.rev !frames and globals = List.rev !globals in
  let handles = List.rev !handles and data = List.rev !data in
  let observed x = if Big.lt_big_int x (z "8") || not (M.mem (word_index x) storage) then
    failwith ("missing recorded word for byte " ^ Big.string_of_big_int x) in
  let read x = observed x; byte_at storage x in
  let mapped x = List.exists (fun (lo,hi) -> Big.le_big_int lo x && Big.lt_big_int x hi) !maps in
  let regs = function RSP -> sp | RDI -> tls | RSI -> entry | RDX -> rdx
    | _ -> failwith "unrecorded entry register" in
  let v = mkMachine regs (fun _ -> failwith "unrecorded entry flag") read mapped in
  if !maps = [] then failwith "missing readable maps";
  if word_at v tls <> limit || word_at v sp <> caller then failwith "initial words disagree";
  (* A decoded row and the machine bytes are independent observations.
     Never let Frozen's default zero stand in for a missing word. *)
  let agree kind p ws = List.iteri (fun i w ->
    let x = Big.add_int_big_int (8*i) p in
    if word_at v x <> w then failwith (kind ^ " disagrees at " ^ Big.string_of_big_int x)) ws in
  let minus16 x = Big.add_int_big_int (-16) x in
  List.iter (fun ((((b,u),t),_),shadow) ->
    if Big.lt_big_int u b then failwith "reversed payload bounds";
    (* Advance to the next aligned word, even when the first or last
       word contributes just one byte to the payload. *)
    let rec check p = if Big.lt_big_int p u then begin
      observed p;
      check (Big.add_int_big_int 8 (Big.mult_int_big_int 8 (word_index p)))
    end in
    check b;
    agree "data header" (minus16 b) [u;t];
    let aux = Big.mod_big_int t (Big.power_int_positive_int 2 48) in
    agree "shadow" aux shadow) data;
  List.iter (fun (((b,u),t),ws) -> agree "handle" (minus16 b) (u::t::ws)) handles;
  List.iter (fun (((((p,q),o),_),_),ws) -> agree "frame" p (q::o::ws)) frames;
  List.iter (fun (((_,g),_),ws) -> agree "global" g ws) globals;
  let mark = ref None and descriptors = ref [] and regions = ref [] in
  let local_space = ref None in
  records "state" (function
    | ["mark";x] when !mark = None -> mark := Some (z x)
    | ["local-space";lo;hi] when !local_space = None -> local_space := Some (z lo,z hi)
    | ["frame";o;b;r;s;l] -> descriptors := (z o,z b,List.map z [r;s;l])::!descriptors
    | ["data";b;u] -> regions := (z b,z u)::!regions
    | _ -> failwith "invalid runtime state");
  let mark = match !mark with Some x -> x | None -> failwith "missing marking state" in
  if List.rev !descriptors <> List.map (fun ((((_,o),b),ns),_) -> o,b,ns) frames then
    failwith "frame descriptors disagree";
  let bounds = List.map (fun ((((p,q),_),_),_) -> p,q) data in
  if List.rev !regions <> List.map (fun ((_,b),_) -> match List.assoc_opt b bounds with
    | Some u -> b,u | None -> failwith "missing global payload") globals then
    failwith "global regions disagree";
  let headers = Hashtbl.create 128 and adapters = ref [] in
  records "headers" (function
    | [i;name;b;fast;generic;tag] ->
        let base = z b and fast = z fast and generic = z generic and tag = z tag in
        if Hashtbl.mem headers base then failwith ("duplicate header: " ^ name);
        let target = if tag = zero then generic else fast in
        if Hashtbl.find_opt entries (int i,name) <> Some (base,tag,target) then
          failwith ("header disagrees with table: " ^ name);
        agree ("header for " ^ name) base [fast;generic;tag];
        Hashtbl.add headers base ();
        if i="-1" then adapters := (generic,if tag = zero then impl_symbol zero name
          else "pizlonated2ET" ^ Big.string_of_big_int tag)::!adapters
    | _ -> failwith "bad function header");
  if Hashtbl.length headers <> Hashtbl.length entries then failwith "missing function header";
  let adapters = List.sort_uniq compare !adapters in
  let extra = List.map (fun (o,b,_) -> (None,o),b) !descriptors in
  let table = {table with singleton_base=marker; opaque_rows=List.rev !opaque;
    origins0=(fun i -> extra @ table.origins0 i)} in
  Array.iteri (fun i _ ->
    add i "filc_current_marking_state" mark;
    add i "filc_free_singleton" (minus16 marker);
    List.iter (fun r -> match r.value0 with
      | Data (g,_) when r.provider<>None && not (reads i r) ->
          let name = name_text (cache_name table i r) in
          add i (".LpizlonatedGP_" ^ name) g.address0;
          add i (data_object_symbol name) (minus16 g.payload_base)
      | Function _ ->
          Option.iter (fun (tag,x) -> add i (impl_symbol tag (name_text r.key1)) x) (table.fast r.key1)
      | _ -> ()) inventory;
    List.iter (fun (x,s) -> add i s x) adapters) labels;
  let choose i x = match List.assoc_opt x adapters with Some s -> Some s | None -> choose i x in
  let per_file f = let a = Array.init count f in fun i -> a.(num i) in
  let world = match !local_space with
    | None -> arena_world
    | Some local_space -> {arena_world with local_space} in
  let views = {shared_world=view table 0 world; rows_of=per_file (cache_at table);
    imports_of=per_file (imports table); origins_of=per_file table.origins0} in
  let helpers = {inert with answer=(fun s u -> Option.map (fun b ->
    {u with regs=(function RAX | RDX -> b | r -> u.regs r)}) (Hashtbl.find_opt warm s))} in
  let os = List.map (fun ((_,o),b) -> o,b) (at_file count views start).origin_table in
  let bases = Hashtbl.fold (fun b () bs -> b::bs) headers [] in
  let ks = List.rev !keep,List.map (fun (((b,_),t),_) -> kind_of t,id b) handles in
  let image = {symbols0=table; image_base=zero; modules=source; listings=listing; addresses0=points;
    size1=count; link_unit=unit_at; relocations0=patches; spans0=pairs} in
  if not (build_image table zero source listing points count) then failwith "image build refused";
  let raw = files table zero source listing points count choose helpers (fun _ _ -> None) in
  let linked = mixed_files count raw (mixed_owner count providers) views in
  let provide = getter_compiled count linked locate (fun i -> resolve table patches (num i)) views in
  let choices = {choose; providers; library0=library; provide; marks=(fun _ -> false)} in
  let check = if portable then begin
    let slots = slot_inventory count raw (fun i -> image.link_unit (num i))
      (fun i -> resolve table patches (num i)) views providers table (requested_calls count)
      (site_ptr count raw views providers choices.marks) in
    if not (byte_check (fun x -> observed x; mapped x) slots) then failwith "unmapped slot byte";
    let words = residual_words (at_file count views start) (List.map fst providers) slots
      |> List.sort_uniq Big.compare_big_int in
    if words <> [] then begin
      let rows = match lines "permissions" with
        | header::rows when String.split_on_char ' ' header =
            "entry" :: List.map Big.string_of_big_int [sp;tls;entry] -> rows
        | _ -> failwith "permissions disagree with initial" in
      (* The capture lists disjoint, half-open ranges in address order.
         Check both kinds before discarding the writable ones. *)
      let _,ranges = List.fold_left (fun (last,acc) row -> match String.split_on_char ' ' row with
        | [("ro" | "rw") as kind;l;h] ->
            let lo = z l and hi = z h in
            if Big.lt_big_int lo last || Big.le_big_int hi lo || Big.gt_big_int hi modulus then
              failwith "invalid or overlapping permission ranges";
            hi, (if kind = "ro" then (lo,hi)::acc else acc)
        | _ -> failwith "invalid permission row") (zero,[]) rows in
      let readonly x = List.exists (fun (lo,hi) -> Big.le_big_int lo x && Big.lt_big_int x hi) ranges in
      if not (byte_check readonly words) then failwith "residual byte lacks read-only mapping";
      List.iter (fun x -> Printf.printf "read-only at entry; runtime must preserve [%s,%s)\n%!"
        (Big.string_of_big_int x) (Big.string_of_big_int (Big.add_int_big_int 8 x))) words
    end;
    let bindings = List.filter_map (fun r -> match r.provider, table.fast r.key1 with
      | None, Some (tag,x) -> Some (x,impl_symbol tag (name_text r.key1))
      | _ -> None) (functions table) in
    (if scanned then scanned_start else portable_start) image choices helpers views start data handles storage v label
      main n a (fun x -> List.assoc_opt x bindings)
  end else mixed_start image choices helpers views start data handles storage v label
    main n a (requested_calls count) in
  check [] ks e frames globals marker os bases (fun _ -> v)

let () = if mixed then begin
  let ok = try replay_mixed () with
    | Failure reason | Sys_error reason -> Printf.eprintf "%s input: %s\n%!" Sys.argv.(3) reason; exit 2 in
  Printf.printf "replay %s %b\n%!" Sys.argv.(3) ok;
  exit (if ok then 0 else 1)
end
(* Only the origin counts and the TLS limit are read from the root. The
   latter is a test input, not an observation of a running process. *)
let tls = 1 lsl 40
let () = store tls 8 (int Sys.argv.(3))
let byte a = Hashtbl.find bytes (Big.int_of_big_int a)
let machine = mkMachine (function RDI -> Big.big_int_of_int tls | _ -> zero) (fun _ -> false) byte (fun _ -> false)
let first = {call_label="main"; call_function=main; call_arguments=[]; call_machine=machine;
  call_memory={m_bytes=byte; m_regions=[]; m_aux=(fun _ -> CNone); atomic_address=(fun _ -> None)}}
let check = Sys.argv.(4)
let compiled = getter_compiled count linked locate rel views
let accepts = getter_file count raw unit_at views providers locate rel library scope compiled
let whole () = match check with
  | "build" -> build_image table zero source listing points count
  | "resolve" -> resolve_image table zero listing points count unit_at patches choose
  | "place" -> place_image table zero source listing points count unit_at relocate pairs
  | "manifest" -> manifest_image count raw unit_at views providers
  | "provided" -> provided_image count raw unit_at views providers
  | "library" -> library_image count raw unit_at views providers locate rel library scope
  | "getter" -> List.for_all accepts ids
  | "select" -> select_image count linked unit_at views
  | "inventory" -> inventory_image count raw views providers first
  | "narrow" -> narrow_image count raw views providers
  | "flat" -> flat_image count raw views providers
  | _ -> invalid_arg check
let item_name = function
  | IFunc f -> name_text f.fn_name | IData (n,_,_,_) -> name_text n
  | _ -> "declaration"
let indices = lazy (all count points)
let first_bad ok xs = List.find_opt (fun x -> not (ok x)) xs
let failure id =
  let i = num id in
  let md = source i and ls = listing i and os = outputs.(i) and w = at_file count views id in
  let item test = Option.map item_name (first_bad test md) in
  let refusal f pos stage kind target =
    Printf.printf "refusal\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n" check objects.(i)
      (name_text f.fn_name) pos stage kind target in
  match check with
  | "build" ->
    if check_file table zero source listing points i then None
    else if not (replay md ls) then Some (if valid_fast md <> Some true then "validation"
      else if not (plain_reads md) then "reads:" ^ item_name (List.find (fun x -> not (plain_reads [x])) md)
      else "listing")
    else if not (checked0 ls (points i)) then Some "line-table"
    else if not (coherent table) then
      let shared = shared table in
      let r = List.find (fun r -> not (valid_base r) || List.exists (fun q -> q != r && name_text q.key1 = name_text r.key1) shared) inventory in
      Some ("incoherent:" ^ name_text r.key1)
    else (match first_bad (local table zero listing points i) ls with
      | Some (Label (LSym s)) -> Some s
      | _ -> let rs = rows table i in
        match first_bad (fits table i) rs with
        | Some r -> Some (name_text r.key1)
        | None -> match item (item_ok md i rs) with
          | None -> Some "inventory-uniqueness-or-alignment" | r -> r)
  | "resolve" ->
    if not (unique (List.map fst (patches i))) then Some "duplicate-patch"
    else first_bad (test table zero listing points count unit_at patches choose id) (keys listing count patches id)
  | "place" ->
    let ix = Lazy.force indices in
    let mine = List.filter (fun (((((j,_),_),_),_),_) -> i=j) pairs in
    let span test = Option.map snd (first_bad test mine) in
    (match first_bad (classified count pairs ix id) (PositiveMap.elements (List.assoc id ix)) with
     | Some (x,_) -> Some (Big.string_of_big_int x)
     | None -> match span (selected count points ix) with
       | Some s -> Some s
       | None -> span (pair_ok0 table zero source listing points count unit_at relocate))
  | "manifest" | "provided" ->
    let op = (if check="manifest" then manifest_op else provided_op) count raw unit_at views providers in
    if scan_by count raw op id then None else
    List.find_map (function IFunc f -> List.find_map (fun b ->
      match first_bad (op id) b.b_insts with
      | Some (Call (_,Global n,_)) -> Some (name_text f.fn_name ^ ":" ^ name_text n)
      | _ -> None) f.fn_blocks | _ -> None) md
  | "select" | "library" | "getter" ->
    let accepted,route = if check="select" then
        select_file count linked unit_at views id, direct_route count linked unit_at views id
      else (if check="getter" then accepts id else library_file count raw unit_at views providers locate rel library scope id),
           library_route count raw locate unit_at rel views providers library id in
    if accepted then None else
    let plan = items md in
    let free = check<>"select" && free_enabled count raw locate rel views providers library id in
    let site stage x =
      let kind = if fam_free md x then "free" else if fam_variadic md x then "variadic"
        else if fam_call md x then "local" else if fam_outside md x then "outside"
        else if fam_get md x then "getter" else if fam_return x then "return"
        else if thunk_with true false false false md x then "borrowed"
        else match x.action0 with
          | Instruction (_,_,_,EPlain (_,PAbi acts)) when List.exists (function ADispatch _ -> true | _ -> false) acts -> "indirect"
          | _ -> "other" in
      let dst = match request x, x.action0 with
        | Some (((n,_),_),_),_ -> name_text n
        | None,Instruction (_,_,_,op) -> (match decode_named (unmark op) with
          | Some ((_,TImplementation (n,_)),_) -> name_text n
          | _ -> Option.fold ~none:"-" ~some:name_text (external_name x))
        | _ -> "-" in
      let kind = match stage, List.assoc_opt (TAtom dst) providers with
        | "route",Some j when (match Hashtbl.find defs (num j,dst) with Function _,None -> true | _ -> false) -> "image-variadic"
        | _ -> kind in
      if check<>"select" then refusal x.fn (string_of_int (start os x)) stage kind dst;
      Some (Printf.sprintf "%s:%s:%d:%s:%s" stage (name_text x.fn.fn_name) (start os x) kind dst) in
    let flat = is_flat md and provide = if check="getter" then compiled id else getter_provide count linked views id in
    let eligible = if check="select" then mixed_scope else library_scope in
    let first = ref None in
    let record reason = if !first=None then first := reason in
    (* The driver has no items for a function that calls setjmp, so no
       site below can report it. *)
    List.iter (function IFunc f when setjmp_func f ->
      if check<>"select" then refusal f "-" "scope" "setjmp" "-";
      record (Some ("setjmp:" ^ name_text f.fn_name)) | _ -> ()) md;
    if not flat then List.iter (function IFunc f when not (eligible f) ->
      if check<>"select" then refusal f "-" "scope" "locals" "-";
      record (Some ("locals:" ^ name_text f.fn_name)) | _ -> ()) md;
    List.iter (fun (stage,test) -> List.iter (fun x ->
      if (check<>"select" || !first=None) && not (test x) then record (site stage x)) plan)
      ["binding",(fun x -> flat || (not (fam_variadic md x) &&
        (not (fam_call md x) || List.for_all (local_line ls) (emitted x))));
      "family",family_site md; "selection",(if flat then direct_site free provide os md else mixed_site free provide os md);
      "route",(fun x -> not (fam_outside md x) || route x)];
    if !first=None then Some "missing-plan" else !first
  | "inventory" ->
    if entry_file count views first id md then None else
    (match item (inventory_item w md machine) with None -> item (entry_item views.shared_world md) | r -> r)
  | "flat" -> if flat_file md then None else begin
      List.iter (function IFunc f as it when not (flat_item it) ->
        refusal f "-" "scope" "locals" "-" | _ -> ()) md;
      item flat_item
    end
  | "narrow" -> if narrow_file w md then None else begin
      List.iter (function IFunc f ->
        if not (mixed_scope f) then refusal f "-" "scope" "locals" "-";
        List.iteri (fun b block -> List.iteri (fun j op -> match op with
          | Let (_,P,Copy,[Global n]) when not (pinned w md op) ->
            refusal f (Printf.sprintf "%d:%d" b j) "import" "unpinned" (name_text n)
          | _ -> ()) block.b_insts) f.fn_blocks | _ -> ()) md;
      item (narrow_item w md)
    end
  | _ -> invalid_arg check
let () =
  if check="library" then List.iter (fun id ->
    if library id (TAtom "free")<>None then
      Printf.printf "free %s %b\n%!" objects.(num id)
        (free_enabled count raw locate rel views providers library id)) ids;
  let start = Unix.gettimeofday () in
  let ok = whole () in
  Printf.printf "image %s %b %.6f\n%!" check ok (Unix.gettimeofday () -. start);
  let results = List.map (fun id ->
    (* Every image decision is a conjunction. A pass proves all rows. *)
    let bad = if ok then None else failure id in
    Printf.printf "file %s %s %s\n%!" check objects.(num id) (Option.value ~default:"pass" bad);
    bad=None) ids in
  assert (ok = List.for_all Fun.id results)

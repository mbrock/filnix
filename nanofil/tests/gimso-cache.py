"""Share work in the single-threaded coverage extraction only.

Each imported thunk checks two spans against the same set of starts and
return addresses. The extracted searches recompute them for every span.
Keep the family predicates unchanged and index their immutable inputs. Fail
the build if the definitions behind an index change.
"""

import re
import sys

source = sys.stdin.read()


def require(old):
    if source.count(old) != 1:
        sys.exit(f"Review the coverage index: expected one occurrence of {old}")


def replace(old, new):
    global source
    require(old)
    source = source.replace(old, new)


def after(name, code):
    matches = re.findall(rf"^let (?:rec )?{name} .*?\n\n", source, re.M | re.S)
    if len(matches) != 1:
        sys.exit(f"Expected one extracted definition of {name}")
    replace(matches[0], matches[0] + code + "\n\n")


# A physical identity hit is sufficient. A miss just runs the original code.
# Nesting one-entry caches retains only the last argument tuple.
print("""
let coverage_once f =
  let last = ref None in
  fun x -> match !last with
  | Some (key, value) when key == x -> value
  | _ -> let value = f x in last := Some (x, value); value

let twice f = coverage_once (fun x -> coverage_once (f x))
let thrice f = coverage_once (fun x -> twice (f x))
""")
for name in ("module_symbols", "module_code_allocated", "force_pieces", "output_lines",
             "items", "allocated_blocks", "local_objects", "single_definitions",
             "function_temps", "fn_doms"):
    after(name, f"let {name} = coverage_once {name}")
for name in ("entry_plan", "materialized", "check"):
    after(name, f"let {name} = twice {name}")
after("allocated_placement", "let allocated_placement = thrice allocated_placement")

# A call can revisit a callee long after the counter measured its body.
after("lower_function", """
let by_function compute = coverage_once (fun symbols ->
  let table = Hashtbl.create 128 in
  fun f -> match Hashtbl.find_opt table f.fn_name with
  | Some (key, value) when key == f -> value
  | _ -> let value = compute symbols f in
         Hashtbl.replace table f.fn_name (f, value); value)
let lower_function = by_function lower_function
""")
after("allocated_context", """
let allocated_context = by_function (fun sy f -> coverage_once (allocated_context sy f))
""")

# The name table belongs to a particular placement, never to the next function.
after("has_home", """
let has_home = twice (fun temps kept ->
  let homes = Hashtbl.create 128 in
  fun n -> match Hashtbl.find_opt homes n with
  | Some result -> result
  | None -> let result = has_home temps kept n in Hashtbl.add homes n result; result)
""")

# label_pc returns the line after the first matching symbolic label.
target = "target1" if "let seek target1 = function" in source else "target0"
require(f"""let seek {target} = function
| Label s ->
  (match s with
   | LInt _ -> Some {target}
   | LSym name0 -> if (=) name0 {target} then None else Some {target})
| _ -> Some {target}""")
replace(f"""let rec label_pc code {target} =
  match code with
  | [] -> None
  | l :: rest ->
    (match seek {target} l with
     | Some _ ->
       option_map (fun x -> Stdlib.Int.succ x) (label_pc rest {target})
     | None -> Some (Stdlib.Int.succ 0))""", """
let labels = coverage_once (fun code ->
  let table = Hashtbl.create 512 in
  List.iteri (fun i -> function
    | Label (LSym n) when not (Hashtbl.mem table n) -> Hashtbl.add table n (i+1)
    | _ -> ()) code;
  table)
let label_pc code name = Hashtbl.find_opt (labels code) name""")

# start needs prefix lengths, not copies of all preceding lines. Keep the
# extracted rules for entry shims, block labels and within-block offsets.
for expression in ("concat (concat outputs)",
                   "app (output_lines (firstn index0 outputs)) (allocated_head f pl rc)",
                   "app (head outputs index0 f pl rc)\n    (preceding_blocks rc n0 (allocated_blocks pl))",
                   "app (emitted_block rc eb rest) (preceding_blocks rc k rest)"):
    require(expression)
after("before_block", """
let prefix_lengths size xs =
  let a = Array.make (List.length xs + 1) 0 in
  List.iteri (fun i x -> a.(i+1) <- a.(i) + size x) xs;
  a
let offsets = coverage_once (prefix_lengths (List.fold_left (fun n lines -> n + List.length lines) 0))
let instruction_offsets = twice (fun r eb ->
  prefix_lengths (fun op -> List.length (reinst_lines r eb.eb_label op)) eb.eb_insts)
let block_offsets = thrice (fun f p r ->
  let rec loop n = function
  | [] -> []
  | eb :: rest -> n :: loop (n + List.length (emitted_block r eb rest)) rest in
  Array.of_list (loop (List.length (allocated_head f p r)) (allocated_blocks p)))
""")
replace("List.length (before_block outputs i f p r n0)",
        "(offsets outputs).(i) + (block_offsets f p r).(n0)")
prefixes = re.findall(r"List\.length \(flat_map \(reinst_lines r eb\.eb_label\) (prefix[123])\)", source)
if len(prefixes) != 1:
    sys.exit("Review the coverage index: expected one instruction prefix length")
prefix = prefixes[0]
require(f"let body = fun n0 eb {prefix} ->")
replace(f"List.length (flat_map (reinst_lines r eb.eb_label) {prefix})",
        f"(instruction_offsets r eb).({prefix})")
replace("body n0 eb (firstn k eb.eb_insts)", "body n0 eb k")
replace("body n0 eb eb.eb_insts", "body n0 eb (List.length eb.eb_insts)")
replace("body n0 eb []", "body n0 eb 0")
for tail in ("(symbol_lines (entry_plan f p) r.rc_cx)",
             "(app (symbol_lines (entry_plan f p) r.rc_cx) (shim f p r))"):
    replace(f"List.length\n       (app (output_lines (firstn i outputs))\n         {tail})",
            f"(offsets outputs).(i) + List.length {tail}")

replace("""let entry_at outputs md pc =
  existsb (fun x ->
    match x.action0 with
    | Entry -> (=) pc (start outputs x)
    | PrivateEntry -> (=) pc (start outputs x)
    | _ -> false) (items md)""", """
let positions select = twice (fun outputs md ->
  let pcs = Hashtbl.create 512 in
  List.iter (fun x -> List.iter (fun pc -> Hashtbl.replace pcs pc ())
    (select outputs md x)) (items md);
  Hashtbl.mem pcs)
let entry_at = positions (fun outputs _ x -> match x.action0 with
  | Entry | PrivateEntry -> [start outputs x]
  | _ -> [])""")
# SelectOutsideForm.clear_span_eq lets us query the index once per line
# instead of scanning every start and return address for each short span.
replace("""let clear_span os md pc size1 =
  let stop = add pc size1 in
  forallb (fun x ->
    forallb (fun j -> (||) (Nat.ltb j pc) ((<=) stop j))
      ((start os x) :: (resumes os md x)))
    (items md)""", """
let cuts = positions (fun outputs md x -> start outputs x :: resumes outputs md x)
let clear_span os md pc size1 =
  forallb (fun j -> negb (cuts os md j)) (seq pc size1)
let lines_by_pc = coverage_once (fun os -> Array.of_list (output_lines os))
let slice os pc size =
  let a = lines_by_pc os in
  if pc >= Array.length a then []
  else Array.to_list (Array.sub a pc (min size (Array.length a - pc)))""")
replace("firstn size1 (skipn pc (output_lines os))", "slice os pc size1")
print(source)

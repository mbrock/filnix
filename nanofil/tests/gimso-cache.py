"""Share work in the single-threaded coverage extraction only.

Each imported thunk checks several spans against the same function bodies.
All spans in a file can share the upper bound on their return addresses.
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


def unique_names(pattern, text):
    matches = re.findall(pattern, text, re.M)
    if len(matches) != 1:
        sys.exit(f"Review the coverage index: expected one match for {pattern}")
    return matches[0]


def definition(name):
    # The extractor emits blank lines inside string matches.
    matches = re.findall(rf"^let (?:rec )?{name} .*?\n\n(?=\S)", source, re.M | re.S)
    if len(matches) != 1:
        sys.exit(f"Expected one extracted definition of {name}")
    return matches[0]


def after(name, code):
    old = definition(name)
    replace(old, old + code + "\n\n")


def take(name):
    body = definition(name)
    replace(body, "")
    return body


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
for name in ("entry_plan", "materialized", "check", "item_end"):
    after(name, f"let {name} = twice {name}")
replace("fold_right Nat.max 0", "fold_right Stdlib.Int.max 0")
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

# Move SelectEval's proved equivalents before their first use. Cache the
# partial applications so each placement builds its tables just once.
after("has_home", take("has_home_fast") + "let has_home = twice has_home_fast")
after("present", take("homes") + take("present_fast") +
      "let present = coverage_once (fun pm -> present_fast (homes pm))")
after("checked_since", take("checked_since_fast"))
replace("checked_since pm p q (incoming_check pm x.fn b.b_label p q)",
        "checked_since_fast pm p q (fun () -> incoming_check pm x.fn b.b_label p q)")
after("variadic_thunk", take("variadic_thunk_fast") +
      "let variadic_thunk = coverage_once variadic_thunk_fast")

# label_pc returns the line after the first matching symbolic label.
target = unique_names(r'^let seek (target\d+) = function', source)
code = unique_names(r'^let rec label_pc (code\d*) target\d+ =', source)
rest = unique_names(r'^  \| l :: (rest\d*) ->$', definition('label_pc'))
index = unique_names(r'^let head outputs (index\d+) f pl rc =', source)
require(f"""let seek {target} = function
| Label s ->
  (match s with
   | LInt _ -> Some {target}
   | LSym name0 -> if (=) name0 {target} then None else Some {target})
| _ -> Some {target}""")
replace(f"""let rec label_pc {code} {target} =
  match {code} with
  | [] -> None
  | l :: {rest} ->
    (match seek {target} l with
     | Some _ ->
       option_map (fun x -> Stdlib.Int.succ x) (label_pc {rest} {target})
     | None -> Some (Stdlib.Int.succ 0))\n\n""", """
let coverage_labels = coverage_once (fun code ->
  let table = Hashtbl.create 512 in
  List.iteri (fun i -> function
    | Label (LSym n) when not (Hashtbl.mem table n) -> Hashtbl.add table n (i+1)
    | _ -> ()) code;
  table)
let label_pc code name = Hashtbl.find_opt (coverage_labels code) name\n\n""")

# start needs prefix lengths, not copies of all preceding lines. Keep the
# extracted rules for entry shims, block labels and within-block offsets.
blocks = unique_names(r'^    \| eb :: (rest\d*) ->$', definition('preceding_blocks'))
require(f"""let rec preceding_blocks rc ordinal ebs =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> [])
    (fun k ->
    match ebs with
    | [] -> []
    | eb :: {blocks} ->
      app (emitted_block rc eb {blocks}) (preceding_blocks rc k {blocks}))
    ordinal\n\n""")
for expression in ("concat (concat outputs)",
                   f"app (output_lines (firstn {index} outputs)) (allocated_head f pl rc)",
                   f"app (head outputs {index} f pl rc)\n    (preceding_blocks rc n0 (allocated_blocks pl))"):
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
body, prefix = unique_names(r"let (body\d*) = fun n0 eb (prefix\d+) ->", definition('start'))
replace(f"List.length (flat_map (reinst_lines r eb.eb_label) {prefix})",
        f"(instruction_offsets r eb).({prefix})")
replace(f"{body} n0 eb (firstn k eb.eb_insts)", f"{body} n0 eb k")
replace(f"{body} n0 eb eb.eb_insts", f"{body} n0 eb (List.length eb.eb_insts)")
replace(f"{body} n0 eb []", f"{body} n0 eb 0")
for tail in ("(symbol_lines (entry_plan f p) r.rc_cx)",
             "(app (symbol_lines (entry_plan f p) r.rc_cx) (shim f p r))"):
    replace(f"List.length\n       (app (output_lines (firstn i outputs))\n         {tail})",
            f"(offsets outputs).(i) + List.length {tail}")

# Like firstn, stop at the end even for a shorter output list.
field, context = unique_names(r'head os x\.(index\d*) x\.fn x\.lowered x\.(context\d*)\)', source)
replace(f"List.length (head os x.{field} x.fn x.lowered x.{context})",
        f"(let a = offsets os in a.(min x.{field} (Array.length a - 1)) + "
        f"List.length (allocated_head x.fn x.lowered x.{context}))")
after("quiet", """
let lines_by_pc = coverage_once (fun os -> Array.of_list (output_lines os))
let slice os pc size =
  let a = lines_by_pc os in
  if pc >= Array.length a then []
  else Array.to_list (Array.sub a pc (min size (Array.length a - pc)))""")
size = unique_names(r'^  let (size\d*) = List.length lines0 in$', definition('span'))
require(f"""let span os md pc lines0 =
  let {size} = List.length lines0 in
  if same_lines (firstn {size} (skipn pc (output_lines os))) lines0
  then quiet os md pc {size}
  else false\n\n""")
replace(f"firstn {size} (skipn pc (output_lines os))", f"slice os pc {size}")
if 'let build_image =' in source:
    # Every address lookup visits the same immutable line tables. Share
    # their indices across the files of this one image, never across runs.
    name = unique_names(r'^let rec (index\d*) xs p =', source)
    after(name, f'''
let {name} =
  let tables = ref [] in fun xs p ->
    match List.find_opt (fun (ys,q,_) -> xs == ys && p == q) !tables with
    | Some (_,_,t) -> t
    | None -> let t = {name} xs p in tables := (xs,p,t)::!tables; t''')
    after('all', 'let all = twice all')
    after('visible0', 'let visible0 = coverage_once visible0')
    # Resolution asks each object about every weak name. Only these three
    # directives need an index. Their sole operand is a symbolic string.
    require('let has ls l =\n  if in_dec line_dec l ls then true else false')
    after('has', '''
let has =
  let indexed = function
    | Dir (DWeak (LSym _) | DHidden (LSym _) | DGlobl (LSym _)) -> true
    | _ -> false in
  let tables = ref [] in fun ls l ->
    if not (indexed l) then has ls l else
    let table = match List.find_opt (fun (xs,_) -> xs == ls) !tables with
    | Some (_,t) -> t
    | None -> let t = Hashtbl.create 128 in
      List.iter (fun d -> if indexed d then Hashtbl.replace t d ()) ls;
      tables := (ls,t)::!tables; t in
    Hashtbl.mem table l''')
print(source)

(* The decision and the source map come from Gallina. These printers
   use zero-based indices throughout, including labels and directives
   in each function's assembly. Each driver compiles the printers
   against its own extraction with ocamlopt -open. *)
open Printf

let z = Big_int_Z.string_of_big_int
let reg r = "%" ^ List.hd (List.assoc r register_rows)
let origin (Origin (r, d)) =
  let offset = z d in
  if offset = "0" then reg r
  else reg r ^ (if offset.[0] = '-' then "" else "+") ^ offset

let operation n right =
  sprintf "%s-byte %s" (z n) (match right with Read -> "read" | Write -> "write")

let area = function
  | Frame -> "stack" | Thread -> "thread" | Header -> "header" | Payload -> "object"

(* The two extractions give the Span constructor different OCaml names. *)
let claim = claim_rect
  (fun r -> reg r ^ " is nonzero")
  (fun r start n need al ->
      sprintf "%s at %s via %s (alignment %s)" (operation n need) (origin start) (reg r) (z al))

let permission = function
  | Unrestored rs ->
      "saved-registers", "cannot establish restoration of " ^ String.concat ", " (List.map reg rs)
  | NoPermission reason ->
    match reason with
    | WrongConvention (Invoke name) -> "calling-convention", sprintf "unsupported or ill-prepared call to %S" name
    | WrongConvention _ -> "calling-convention", "cannot establish the calling convention"
    | UnprovedIndex (addr, index) ->
        "unproved-index", sprintf "cannot establish permission for indexed access through %s and %s"
          (reg addr.address_base) (reg index)
    | LostOrigin (kind, addr, n, need) ->
        "lost-origin", sprintf "unknown origin of %s for %s %s"
          (reg addr.address_base) (area kind) (operation n need)
    | OutsideFrame (start, n, need, depth) ->
        "outside-frame", sprintf "%s at entry %s outside the allowed stack range (frame size %s)"
          (operation n need) (origin start) (z depth)
    | OutsideThread (start, n, need) ->
        "outside-thread", sprintf "thread record does not permit %s at entry %s"
          (operation n need) (origin start)
    | UnprovedHeader (start, n, need, _) ->
        "unproved-header", sprintf "no header permission for %s at entry %s"
          (operation n need) (origin start)
    | NoCoveringSpan (start, n, need, al, facts) ->
        let known = match facts with
          | [] -> "no saved checks"
          | _ -> String.concat ", " (List.map claim facts) in
        "no-covering-span", sprintf "no check covers %s at entry %s (alignment %s). Known facts: %s"
          (operation n need) (origin start) (z al) known

let edge = function
  | UnknownTarget -> "unknown-target", "cannot resolve a target"
  | OutsideTable pc -> "outside-table", sprintf "target %d is outside this procedure" pc
  | NoFacts pc -> "no-facts", sprintf "missing facts for target %d" pc
  | InsufficientFacts pc -> "insufficient-facts", sprintf "cannot establish all facts required at %d" pc

let control failure = function
  | LengthMismatch (ls, rows) ->
      None, ("table-length", sprintf "%d assembly lines with %d analysis rows" ls rows)
  | RejectedEntry why -> None, edge why
  | RejectedLine (pc, why) ->
      Some pc, (match why with
        | MissingLine -> "missing-line", "missing assembly line"
        | UnsupportedLine -> "unsupported-instruction", "unsupported instruction"
        | RejectedTransfer -> failure
        | RejectedEdge (_, why) -> edge why)

let procedure = function
  | DuplicateLabel -> None, ("duplicate-label", "repeated label")
  | InvalidTargets -> None, ("invalid-targets", "could not establish control flow")
  | AbiFailure (reason, why) ->
      let refusal = match why with
        | None -> "unknown-transfer", "cannot establish this instruction's effects"
        | Some why -> permission why in
      control refusal reason
  | DepthFailure (reason, depth) ->
      let detail = Option.fold ~none:"" ~some:(sprintf " at depth %d") depth in
      control ("x87-depth", "cannot establish x87 stack discipline" ^ detail) reason

let issue = function
  | CompilerRefused why -> 1, "invalid-ir", why
  | CompilerOutside why -> 3, "unsupported-ir", why
  | EmissionFailed -> 3, "emission-failed", "a function has no assembly plan"
  | MissingFinalModule -> 4, "missing-module", "the compiler did not supply the final IR"
  | RepeatedSymbol -> 4, "repeated-symbol", "two assembly labels have the same name"
  | UnfinishedInstruction -> 4, "unfinished-instruction", "assembly contains a placeholder"
  | MissingPiece i -> 4, "missing-piece", sprintf "no assembly for item %d" i
  | MissingInterface (i, name) ->
      4, "missing-interface", sprintf "no supported calling convention for item %d (%S)" i name
  | UnexpectedPiece (i, name) ->
      4, "unexpected-piece", sprintf "unexpected assembly layout for item %d (%S)" i name
  | RejectedProcedure (i, entry, reason, detail) ->
      let pc, (key, message) = procedure reason in
      let place = Option.fold ~none:"" ~some:(sprintf ", pc %d") pc in
      let text = match Option.bind detail (fun d -> d.current_text) with
        | None -> ""
        | Some line -> sprintf " %S" (String.trim line) in
      let site = match Option.bind detail (fun d -> d.original_site) with
        | None -> ""
        | Some (((((block, index), kind), _), _), _) ->
            sprintf " (IR block %d, instruction %d, %s)" block index kind in
      4, key, sprintf "item %d, entry %S%s%s%s: %s" i entry place text site message

(* Function names and rendered assembly can contain arbitrary input
   bytes. Encode valid UTF-8 directly and replace malformed sequences. *)
let quote s =
  let buf = Buffer.create (String.length s + 2) in
  Buffer.add_char buf '"';
  let rec add i =
    if i < String.length s then begin
      let decoded = String.get_utf_8_uchar s i in
      let u = Uchar.utf_decode_uchar decoded in
      (match Uchar.to_int u with
       | 34 -> Buffer.add_string buf "\\\""
       | 92 -> Buffer.add_string buf "\\\\"
       | n when n < 32 -> bprintf buf "\\u%04x" n
       | _ -> Buffer.add_utf_8_uchar buf u);
      add (i + Uchar.utf_decode_length decoded)
    end in
  add 0;
  Buffer.add_char buf '"';
  Buffer.contents buf

let json_list render xs = "[" ^ String.concat "," (List.map render xs) ^ "]"

let contract_fields f = function
  | RegisterInputs -> {|,"contract":"registers"|}
  | ShadowInputs -> {|,"contract":"shadow"|}
  | FollowInputs -> {|,"contract":"follow"|}
  | StoreInputs -> {|,"contract":"store"|}
  | LocalInputs -> {|,"contract":"local"|}
  | AllocationInputs -> {|,"contract":"allocation"|}
  | StackInputs ->
      let word (d, part) =
        let name = match part with AddressWord -> "address" | LowerWord -> "lower" in
        sprintf {|{"offset":%s,"part":"%s"}|} (z d) name in
      sprintf {|,"contract":"stack","scalar_offsets":%s,"pointer_words":%s|}
        (json_list z (argument_offsets f)) (json_list word (pointer_offsets f))

(* A refused suffix can follow a certified entry. Keep the two
   outcomes separate, and never print assembly for a refusal. *)
let allocation_fields = function
  | None | Some ([], _) -> ""
  | Some (entries, rows) ->
      let entry (i, name) = sprintf {|{"item":%d,"entry":%s}|} i (quote name) in
      sprintf {|,"allocation_entries":%s,"allocation_witnesses":%s|}
        (json_list entry entries) (json_list Fun.id rows)

let report ?contracts ?hints ?allocations ?calls ?rechecked md =
  let sy = module_symbols md in
  let contracts = Option.map Array.of_list contracts in
  let entry i = function
    | IFunc f ->
        let spec = Option.get (function_interface sy f) in
        let extra = match contracts with
          | None -> ""
          | Some cs -> contract_fields f (Option.get cs.(i)) in
        Some (sprintf {|{"item":%d,"entry":%s,"stack_bytes":%s,"capability_registers":%s%s}|}
          i (quote spec.symbol) (z spec.bounds.stack_depth)
          (json_list (fun r -> quote (reg r)) spec.bounds.root_registers) extra)
    | _ -> None in
  let row (((((item, block), k), kind), pc), lines) =
    sprintf {|{"item":%d,"block":%d,"instruction":%d,"reason":%s,"pc":%d,"lines":%s}|}
      item block k (quote kind) pc (json_list quote lines) in
  let entries = List.filter_map Fun.id (List.mapi entry md) in
  let extra = match hints with
    | None -> ""
    | Some (sites, rows) ->
        sprintf {|,"hinted_items":%s,"witnesses":%s|}
          (json_list string_of_int sites) (json_list Fun.id rows) in
  let direct = match calls with
    | None -> ""
    | Some (stride, returns_lower) ->
        sprintf {|,"scope":"direct-calls","call_stride":%s,"returns_lower":%s|}
          (z stride) (json_list quote returns_lower) in
  let certified = match rechecked with
    | None -> ""
    | Some replay ->
        sprintf {|,"scope":"word-file","rechecked":%b,"theorem":"Amd64WordReport.report_words_safe"|} replay in
  printf "{\"accepted\":true,\"entries\":%s,\"accesses\":%s%s%s%s%s}\n"
    (json_list Fun.id entries) (json_list row (proof_map md))
    extra (allocation_fields allocations) direct certified

let fail ?allocations ?item json (status, key, message) =
  if json then
    printf "{\"accepted\":false,\"reason\":%s,\"message\":%s%s%s}\n"
      (quote key) (quote message) (allocation_fields allocations)
      (Option.fold ~none:"" ~some:(sprintf {|,"item":%d|}) item)
  else eprintf "nanofil-backend: audit [%s] %s\n" key message;
  exit status

let refuse ?allocations json why = fail ?allocations json (issue why)

(* The harness passes two raw operands and observes RAX, XMM0 and EFLAGS. *)
module Bits = Z
open Model

let () =
  let arg = Array.get Sys.argv in
  let suffix = if arg 2 = "" then None else Some (arg 2) in
  let op = Option.get (xmm_decode (arg 1) suffix (arg 3) (arg 4)) in
  In_channel.input_lines stdin |> List.iter (fun row ->
    let a, b = Scanf.sscanf row "%s %s" (fun x y -> Bits.of_string x, Bits.of_string y) in
    let s = { regs = (fun _ -> if arg 3 = "eax" || arg 3 = "rax" then b else a);
              flags = (function PF | ZF -> true | _ -> false);
              bytes = (fun _ -> Bits.zero); mapped = (fun _ -> false); x87 = [];
              xmm_bits = (function XMM0 -> a | _ -> b) } in
    let t = xmm_step op s in
    let bit f n = if t.flags f then 1 lsl n else 0 in
    Printf.printf "%s %s %d\n" (Bits.to_string (t.regs RAX)) (Bits.to_string (t.xmm_bits XMM0))
      (bit CF 0 + bit PF 2 + bit AF 4 + bit ZF 6 + bit SF 7 + bit OF 11))

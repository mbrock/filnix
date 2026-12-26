(* Link with ocamlfind ocamlopt -package nanofil-sfi -linkpkg sfi_example.ml *)
open Nanofil_sfi

let block = {
  nb_id = Z.one; nb_phis = []; nb_cold = false;
  nb_insts = [NAlu (Z.one, AAdd, NC (Z.of_int 19), NC (Z.of_int 23))];
  nb_jump = NRet (NV Z.one);
}

let program b = {
  sim_entry = { nf_name = "anf_run"; nf_nparams = 0; nf_blocks = [b] };
  sim_funcs = []; sim_tables = []; sim_pool_words = [];
}

let () =
  let image, info = match compile (program block) with
    | Ok output -> output
    | Error why -> failwith why
  in
  assert (String.starts_with ~prefix:"\x7fELF" image);
  assert (info.sei_funcs = 1 && info.sei_tables = 0);
  assert (verify_elf image = Ok info);
  assert (Result.is_error (verify_elf (String.sub image 0 64)));
  let bad = { block with nb_insts = [NCallRt (Some Z.one, "unknown", [], Z.zero, false)] } in
  assert (Result.is_error (compile (program bad)));
  Out_channel.with_open_bin Sys.argv.(1) (fun oc -> output_string oc image);
  Printf.printf "Wrote %s: %d bytes, %d function, %d instructions\n"
    Sys.argv.(1) (String.length image) info.sei_funcs info.sei_insns

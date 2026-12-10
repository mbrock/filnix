(* Standalone raw-ELF64 + x86-64 machine-code SFI verifier driver.
   Reads a raw ELF64 shared object (including /proc/self/fd/N for sealed
   memfds) and runs the Rocq-extracted AnfSfiElfVerify.verify_sfi_elf. *)

let read_file_bytes (path : string) : string =
  let ic = open_in_bin path in
  let buf = Buffer.create 65536 in
  let chunk = Bytes.create 65536 in
  let rec loop () =
    let n = input ic chunk 0 65536 in
    if n > 0 then begin
      Buffer.add_subbytes buf chunk 0 n;
      loop ()
    end
  in
  Fun.protect ~finally:(fun () -> close_in_noerr ic) loop;
  Buffer.contents buf

let () =
  let quiet = ref false in
  let paths = ref [] in
  for i = 1 to Array.length Sys.argv - 1 do
    let a = Sys.argv.(i) in
    if a = "--quiet" || a = "-q" then quiet := true
    else paths := a :: !paths
  done;
  match List.rev !paths with
  | [path] ->
      let t0 = Unix.gettimeofday () in
      let data = read_file_bytes path in
      let len = String.length data in
      let zlen = Big_int_Z.big_int_of_int len in
      let z_byte = Array.init 256 Big_int_Z.big_int_of_int in
      let get_b zi =
        let i = Big_int_Z.int_of_big_int zi in
        Array.unsafe_get z_byte (Char.code (String.unsafe_get data i))
      in
      let res = Anf_sfi_elf.verify_sfi_elf zlen get_b in
      let dt = Unix.gettimeofday () -. t0 in
      begin match res with
      | Anf_sfi_elf.ElfOk info ->
          if not !quiet then
            Printf.printf
              "OK stack_limit=0x%Lx roots_limit=0x%Lx rodata_pool=0x%Lx pool_words=%s funcs=%d insns=%d tables=%d time=%.3fs\n"
              (Big_int_Z.int64_of_big_int info.sei_bss_stack_limit)
              (Big_int_Z.int64_of_big_int info.sei_bss_roots_limit)
              (Big_int_Z.int64_of_big_int info.sei_rodata_pool)
              (Big_int_Z.string_of_big_int info.sei_pool_words)
              info.sei_funcs info.sei_insns info.sei_tables dt;
          exit 0
      | Anf_sfi_elf.ElfErr msg ->
          Printf.eprintf "REJECT %s: %s (%.3fs)\n" path msg dt;
          exit 1
      end
  | _ ->
      Printf.eprintf "usage: anf-sfi-verify-elf [-q] MODULE.so\n";
      exit 2

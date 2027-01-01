(** Do not edit. Indirect calls can reach additional functions in the pinned libc.
    The header closure has SHA256 2dcd49f7a0248835eaf5fd1eebab2197ecf6756d7725b6920844b9d50dac013e.
    The DSO has SHA256 6e587de7b1dfba135b607236e4162080eb69210748405b657d6e0a28ca3fd785. *)
From Stdlib Require Import String List.
From Nanofil Require Import Term Syntax.
Import ListNotations.
Local Open Scope string_scope.
Definition extra : list (string * (ret_type * list class * bool * string)) := [
  ("__ctype_b_loc", (RClass P, [], false, "GLIBC_2.3"));
  ("__errno_location", (RClass P, [], false, "GLIBC_2.2.5"));
  ("calloc", (RClass P, [L;L], false, "GLIBC_2.2.5"));
  ("exit", (RVoid, [W], false, "GLIBC_2.2.5"));
  ("fdopen", (RClass P, [W;P], false, "GLIBC_2.2.5"));
  ("fopen", (RClass P, [P;P], false, "GLIBC_2.2.5"));
  ("fopen64", (RClass P, [P;P], false, "GLIBC_2.2.5"));
  ("free", (RVoid, [P], false, "GLIBC_2.2.5"));
  ("getenv", (RClass P, [P], false, "GLIBC_2.2.5"));
  ("malloc", (RClass P, [L], false, "GLIBC_2.2.5"));
  ("memchr", (RClass P, [P;W;L], false, "GLIBC_2.2.5"));
  ("memcpy", (RClass P, [P;P;L], false, "GLIBC_2.2.5"));
  ("memmove", (RClass P, [P;P;L], false, "GLIBC_2.2.5"));
  ("memset", (RClass P, [P;W;L], false, "GLIBC_2.2.5"));
  ("perror", (RVoid, [P], false, "GLIBC_2.2.5"));
  ("rewind", (RVoid, [P], false, "GLIBC_2.2.5"));
  ("signal", (RClass P, [W;P], false, "GLIBC_2.2.5"));
  ("strcat", (RClass P, [P;P], false, "GLIBC_2.2.5"));
  ("strcmp", (RClass W, [P;P], false, "GLIBC_2.2.5"));
  ("strcpy", (RClass P, [P;P], false, "GLIBC_2.2.5"));
  ("strerror", (RClass P, [W], false, "GLIBC_2.2.5"));
  ("strlen", (RClass L, [P], false, "GLIBC_2.2.5"));
  ("strncmp", (RClass W, [P;P;L], false, "GLIBC_2.2.5"));
  ("strncpy", (RClass P, [P;P;L], false, "GLIBC_2.2.5"));
  ("strrchr", (RClass P, [P;W], false, "GLIBC_2.2.5"));
  ("strstr", (RClass P, [P;P], false, "GLIBC_2.2.5"));
  ("utime", (RClass W, [P;P], false, "GLIBC_2.2.5"))].

# This check compiles the theorems that the course (pages/course) shows on
# its pages, and asks Rocq what each one rests on. It fails if a file does
# not compile, or if a theorem, lemma or example depends on an axiom or on
# an unfinished proof. The chapters' files are in `course/`, and the first
# page's are in `anf/checker/`.
{ pkgs }:
let
  rocq = import ./rocq-packages.nix { inherit pkgs; };
in
pkgs.runCommand "nanofil-course"
  {
    nativeBuildInputs = [ rocq.rocq-core ];
    ROCQPATH = "${rocq.stdlib}/lib/coq/9.3/user-contrib";
  }
  ''
    cp ${../anf/checker/Checker.v} Checker.v
    cp ${../anf/checker/Russell.v} Russell.v
    cp ${../course}/*.v .
    rocq compile -R . Checker Checker.v

    closed() { # LIBRARY FILE: every proved statement of the file
      local names=$(sed -nE 's/^ *(Theorem|Lemma|Corollary|Example|Fact) ([A-Za-z0-9_]+).*/\2/p' $2.v)
      { echo "From $1 Require Import $2."
        for n in $names; do echo "Print Assumptions $n."; done; } > Ask$2.v
      rocq compile -R . $1 Ask$2.v > $2.said
      local want=$(wc -w <<< "$names") got=$(grep -c '^Closed under the global context$' $2.said)
      echo "$2: $got of $want statements rest on nothing but Rocq"
      if [ "$want" = 0 ] || [ "$want" != "$got" ]; then cat $2.said; return 1; fi
    }
    one() { # FILE: compile it, then ask
      { [ $1 = Checker ] || rocq compile -R . Checker $1.v; } && closed Checker $1
    }
    declare -A jobs
    for f in *.v; do case $f in Ask*) ;; *) one ''${f%.v} & jobs[$f]=$! ;; esac; done
    failed=0
    for f in "''${!jobs[@]}"; do wait ''${jobs[$f]} || { echo "failed: $f"; failed=1; }; done
    [ $failed = 0 ]
    touch $out
  ''

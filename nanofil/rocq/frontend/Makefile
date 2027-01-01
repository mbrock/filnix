# Build the Gallina C frontend and extract ./nanofil-frontend.
FLAGS = -R ../theories Nanofil -R ../backend Backend -R ../opt Opt -R . Frontend
SOURCES = $(shell grep '\.v$$' _RocqProject)
MODEL = $(shell find ../theories -name '*.v' | sort)
BACKEND = $(shell awk '/\.v$$/' ../backend/_RocqProject | sed 's|^|../backend/|')
OPT = $(shell awk '/\.v$$/' ../opt/_RocqProject | sed 's|^|../opt/|')
AUDIT = CAudit CAuditCalls CAuditExamples CAuditCallExamples CAuditStore CAuditComparison \
  CKeys CTopKeys CLinkKeys CModuleKeys COptFunctions COptKeys CGetterInput CInlineArgument \
  CGlobalTerms CLowerGlobals CLowerScope CScopeAsm CScopeMemory CScopeArithmetic CScopeCalls CScopeHelpers \
  CScopeRun CScopeBuiltins CScopeComplete CGlobalCallee CGlobalInline CGlobalCode CGlobalRounds CGlobalInput \
  CGlobalAddress CGlobalLocal CGlobalReps CGlobalSubst CGlobalCopy CGlobalSlots CGlobalWalk CGlobalPromote CGlobalOptimizer \
  CGlobalArithmetic CGlobalBoolean CGlobalFold CGlobalFacts CGlobalOperands CGlobalInstructions CGlobalDom \
  CGlobalPrune CGlobalLive CGlobalEdges CGlobalBypass CGlobalMerge CGlobalSimplify CGlobalLink \
  CGlobalShadows CGlobalDemands CGlobalRewrite CGlobalLaunder CGlobalState CGlobalFrame CGlobalEmit \
  CGlobalParams CGlobalMemory CGlobalMath CGlobalArgs CGlobalFinish CGlobalReturn CGlobalInit \
  CGlobalFunction CGlobalControl CGlobalAsm CGlobalPlaces CGlobalNodes CGlobalBuiltins \
  CGlobalComplete CGlobalTop CGlobalHandoff CGlobalImage

all: nanofil-frontend

audit-proofs: words $(addsuffix .vo,$(AUDIT))
	sh ../backend/closed.sh --namespace Frontend "$(AUDIT)" $(FLAGS)

words:
	@if grep -nwE 'Admitted|Axiom|Axioms|Parameter|Conjecture' $(SOURCES) $(OPT); then \
	  echo "frontend: no Admitted and no axioms" >&2; exit 1; fi

.deps: _RocqProject $(SOURCES) $(MODEL) $(BACKEND) $(OPT)
	rocq dep $(FLAGS) $(MODEL) $(BACKEND) $(OPT) $(SOURCES) >$@ 2>/dev/null

%.vo: %.v
	rocq compile $(FLAGS) $<

nanofil-frontend: words Extract.vo ../backend/extraction/audit.ml extraction/main.ml
	cd extraction && ocamlfind ocamlopt -w -a -package zarith -c nanofil_frontend.mli nanofil_frontend.ml
	cd extraction && ocamlfind ocamlopt -w -a -package zarith -open Nanofil_frontend \
	  -c -o audit.cmx ../../backend/extraction/audit.ml
	cd extraction && ocamlfind ocamlopt -w -a -package zarith,unix -linkpkg \
	  nanofil_frontend.cmx audit.cmx main.ml -o ../nanofil-frontend

clean:
	rm -f .deps *.vo *.vok *.vos *.glob .*.aux nanofil-frontend
	rm -f extraction/nanofil_frontend.ml extraction/nanofil_frontend.mli extraction/*.cm* extraction/*.o

.PHONY: all audit-proofs words clean

-include .deps

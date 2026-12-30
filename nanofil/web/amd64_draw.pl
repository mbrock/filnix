:- encoding(utf8).
/* Nanofil prints AMD64 instructions in AT&T syntax. Dterm aligns the
   instructions by mnemonic and groups each address with its displacement,
   base, index and scale. */
:- module(amd64_draw, [amd64_fence//1]).
:- use_module(library(dcg/basics), [blanks//0, nonblanks//1, digit//1, digits//1]).
:- include(dterm_html).

%! amd64_fence(+Lines)// is semidet.
%
%  Draw an excerpt of instructions and labels. Reject the whole excerpt
%  if a line falls outside the supported syntax.
amd64_fence(Lines) -->
    { atomics_to_string(Lines, "\n", Text), split_string(Text, "\n", " \t\r", Rows),
      exclude(=(""), Rows, Code), Code \= [], maplist(parse_row, Code, Terms) },
    el(div, "clause dterm-amd64", seq(Terms, row)).

parse_row(Line, Term) :- string_codes(Line, Cs), phrase(instruction(Term), Cs).

instruction(label(Name)) --> symbol(Name), ":", !.
instruction(insn(Op, Args)) --> nonblanks(Cs), { atom_codes(Op, Cs) }, blanks, operands(Op, Args).

operands(Op, []) --> { memberchk(Op, [leave,ret,ud2]) }.
operands(Op, [Arg]) --> { memberchk(Op, [pushq,popq]) }, location(Arg).
operands(Op, [Target]) -->
    { memberchk(Op, [call,callq,jmp,ja,jae,jb,jbe,je,jne,jg,jge,jl,jle,jz,jnz]) },
    target(Target).
operands(Op, [Src, Dst]) -->
    { memberchk(Op, [movb,movl,movq,movslq,movzbl,movabsq,andq,leaq,addl,addq,subl,subq,shll,shlq,
                     xorl,xorq,cmpl,cmpq,testb,testl,testq]) },
    source(Src), comma, location(Dst).

target(indirect(Loc)) --> "*", location(Loc).
target(target(Name, Suffix)) --> symbol(Name), ( "@PLT" -> { Suffix = plt } ; { Suffix = none } ).
source(imm(N)) --> "$", decimal(N).
source(Loc) --> location(Loc).
location(reg(R)) --> register(R).
location(mem(Disp, Base, Index, Scale)) -->
    displacement(Disp), "(", blanks,
    ( register(Base) -> [] ; { Base = none } ),
    ( comma -> register(Index),
      ( comma -> [S], { memberchk(S, `1248`), Scale = [S] } ; { Scale = none } )
    ; { Base \== none, Index = none, Scale = none } ), blanks, ")".
comma --> blanks, ",", blanks.

displacement(offset(N)) --> decimal(N).
displacement(relative(Name, Addend)) --> symbol(Name),
    ( [Sign], { memberchk(Sign, `+-`) } -> magnitude(Cs), { Addend = [Sign|Cs] }
    ; { Addend = [] } ).
displacement(none) --> [].
decimal([0'-|Cs]) --> "-", magnitude(Cs).
decimal(Cs) --> magnitude(Cs).
magnitude([C|Cs]) --> digit(C), digits(Cs).

register(R) --> "%", identifier(Cs), { atom_codes(R, Cs),
    memberchk(R, [rip,rax,rbx,rcx,rdx,rdi,rsi,rbp,rsp,r8,r9,r10,r11,r12,r13,r14,r15,
                  eax,ebx,ecx,edx,edi,esi,ebp,esp,r8d,r9d,r10d,r11d,r12d,r13d,r14d,r15d,
                  al,bl,cl,dl,dil,sil,bpl,spl,r8b,r9b,r10b,r11b,r12b,r13b,r14b,r15b]) }.
symbol([0'.,0'L,C|Cs]) --> ".L", [C], { code_type(C, csym) }, symbol_rest(Cs).
symbol(Cs) --> identifier(Cs).
identifier([C|Cs]) --> [C], { code_type(C, csymf) }, symbol_rest(Cs).
symbol_rest([C|Cs]) --> [C], { ( C = 0'. ; code_type(C, csym) ) }, !, symbol_rest(Cs).
symbol_rest([]) --> [].

row(label(Name)) --> el(div, "asm-label", ( esc(Name), ":" )).
row(insn(Op, Args)) -->
    el(div, "asm-insn", ( el(span, "f asm-op", esc(Op)), " ", el(span, "asm-operands", args(Args)) )).
args([]) --> [].
args([A|As]) --> draw(A), ( { As = [] } -> [] ; el(span, op, ","), " ", args(As) ).

draw(reg(R)) --> el(span, "v asm-reg", ['data-v'=R], ( "%", esc(R) )).
draw(imm(N)) --> el(span, "n asm-imm", ( "$", esc(N) )).
draw(indirect(Loc)) --> el(span, op, "*"), draw(Loc).
draw(target(Name, Suffix)) -->
    el(span, "asm-target", esc(Name)), ( { Suffix == plt } -> el(span, "asm-plt", "@PLT") ; [] ).
draw(mem(Disp, Base, Index, Scale)) -->
    el(span, "asm-mem",
       ( disp(Disp), el(span, op, "("),
         ( { Base == none } -> [] ; el(span, "asm-base", draw(reg(Base))) ),
         ( { Index == none } -> [] ; el(span, op, ","), el(span, "asm-index", draw(reg(Index))) ),
         ( { Scale == none } -> [] ; el(span, op, ","), el(span, "n asm-scale", esc(Scale)) ),
         el(span, op, ")") )).
disp(none) --> [].
disp(offset(N)) --> el(span, "n asm-disp", esc(N)).
disp(relative(Name, Addend)) -->
    el(span, "asm-disp", ( el(span, "asm-target", esc(Name)),
                          ( { Addend == [] } -> [] ; el(span, n, esc(Addend)) ) )).

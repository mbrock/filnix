/*  This module lowers a checked function to the Fil-C ABI before
    the AMD64 backend assigns slots and selects instructions.

    lower_function/4 reads two synchronized views: checked operations
    (proof/access pairs already fused) and ordinary operations for liveness.
    It never inserts an instruction into either view. Each abi(Actions)
    occupies its original closed instruction interval, including all its
    helper calls. Memory operations pass through unchanged.

    The product is a function with a frame, entry actions, lowered blocks,
    exception exit, public object and origins. Frames name payload slots,
    ordered roots and aliases, not native offsets. Fast words explicitly
    split pointers into address/lower; generic cells carry separate data
    and aux sources, including zero aux for scalars. registers/buffer(N)
    chooses the return protocol; AMD64 assigns registers and buffer bytes.

    The frame reserves a separate slot for each nonescaping local
    object. Its `stack_aux(Name)` roots immediately precede the setjmp
    slots. The origin tells the collector where these roots live.
    The `initialize_local(Name)` action clears the payload and auxiliary
    array and publishes the root without a safepoint. It produces
    neither a heap lower nor an address value.

    Each setjmp site needs a distinct result name because the frame
    uses that name for the snapshot and the runtime jump buffer.
    `returns_twice` invokes native setjmp in the current body and restores
    payloads without a safepoint before writing the full native int result.
    Setjmp disables sharing even for unreachable sites. Its snapshots
    contain every logical temporary/phi payload, never frame bookkeeping
    or jmpbuf payloads. Snapshot roots are stable from entry; jmpbuf roots
    are last and persist across nonlocal returns.

    Variadic entry promotes
    the incoming packet eagerly and passes an invocation-lived hidden
    pointer to the private body. `promote_incoming` uses the original
    packet size, then roots that pointer in the body before any further
    safepoint. See docs/setjmp.md and abi-findings.md.
*/
:- module(filc_abi, [lower_function/4, lower_function/5, lower_thunks/2, signature/3, never_signature/1]).
:- use_module(library(lists)).
:- use_module(library(assoc)).
:- use_module(library(pairs)).
:- use_module(library(ordsets)).
:- use_module(ir).
:- use_module(frame_slots).
:- use_module(lower_roots, [lowers_mode/1, derived_lowers/3]).
:- use_module(lowers_check, [check_lowers/4]).

%! lower_function(+Symbols, +FusedFunction, +LiveBlocks, -Product) is det.
%
%  Product is the ABI plan, abi_function/10, of the checked function
%  FusedFunction, whose checks are fused with their accesses
%  (filc_amd64's fused_blocks/5), LiveBlocks being the same blocks as
%  liveness reads them: its frame(Plain, Roots, Aliases), entry
%  actions, lowered blocks, exception exit, public object and origins
%  (this module's header). Symbols is the module's ir:module_symbols/2
%  (or the module itself). Calls and getters look their targets up in
%  it. The frame's pools are shared; lower_function/5 chooses.
lower_function(Module, Func, LiveBlocks, Product) :-
    lower_function(shared, Module, Func, LiveBlocks, Product).

%! lower_function(+Pools, +Symbols, +FusedFunction, +LiveBlocks, -Product) is det.
%
%  As lower_function/4, with the temporaries' slot pools shared or own
%  (frame_slots:temp_slots/9).
lower_function(Pools, Module, Func, LiveBlocks,
               abi_function(Name, Linkage, Ret, Sig, Frame, Entry, Blocks,
                            Exit, Object, Origins)) :-
    Func = func(Name, Linkage, Ret, Params, Blocks0),
    param_kinds(Params, Ks), signature(Ret, Ks, Sig),
    return_protocol(Ret, Return),
    body_params(Func, Params, BodyParams),
    frame(Pools, BodyParams, LiveBlocks, Return, Frame, Snapshots),
    % Two sites with the same result name would share a jmpbuf and
    % a snapshot. Sorting the sites for initialization removes duplicates.
    Snapshots = snapshots(Sites, Payload), sort(Sites, InitSites),
    length(Sites, NSites),
    (   length(InitSites, NSites) -> true
    ;   throw(nanofil_error('different setjmp sites need distinct result names'))
    ),
    % Shared lowers (docs/lowers.md) are validated, not trusted.
    (   lowers_mode(shared) -> check_lowers(Name, BodyParams, LiveBlocks, Frame) ; true ),
    Frame = frame(Plain, Roots, _), length(Roots, NRoots),
    findall(N, member(local(N, _), Plain), LocalNames), length(LocalNames, NLocals),
    fast_params(BodyParams, Incoming),
    Entry = [native_frame(Return), stack_check, save_thread, save_return(Return),
             zero_roots(NRoots), push_frame(c), receive(Return, Incoming),
             snapshots(InitSites, Payload)],
    Exit = [pop_frame, exception(Return)],
    maplist(lower_block(Module, Ret, Return, Snapshots), Blocks0, Blocks),
    public_object(Func, Return, Object),
    Origins = [origin(c, catches, NRoots, NSites, NLocals),
               origin(n, no_catch, NRoots, NSites, NLocals)].

%! signature(+Ret, +ParamKs, -Sig) is det.
%
%  Sig is Fil-C's fast-call signature number for a function returning
%  Ret (a class, void or tuple([K1, K2])) on parameters of classes
%  ParamKs: 1 + R + 133 * A, R and A the bijective base-11 encodings of
%  the return and argument word digits, independent of native
%  locations. More than 16 IR arguments have no fast signature, and
%  get never_signature/1. It names private bodies, pizlonatedFIP<Sig>_F.
signature(Ret, ParamKs, Sig) :-
    ret_kinds(Ret, RetKs),
    maplist(class_digit, RetKs, RetDigits),
    maplist(class_digit, ParamKs, ArgDigits),
    length(ArgDigits, NArgs),
    (   NArgs =< 16
    ->  bijective_value(RetDigits, R), bijective_value(ArgDigits, A),
        Sig is 1 + R + 133 * A
    ;   never_signature(Sig)
    ).

%! never_signature(-Sig) is det.
%
%  The backend counts IR arguments before it splits pointers into words.
%  Above 16 arguments it uses this marker for private names and sends
%  indirect calls straight to the generic entry. The public object has
%  signature zero, even when the function takes a fixed argument list.
never_signature(18446744073709551615).

class_digit(w, 0).
class_digit(l, 0).
class_digit(p, 7).
class_digit(s, 1).
class_digit(d, 2).
bijective_value([], 0).
bijective_value([D|Ds], V) :-
    bijective_value(Ds, V1), V is D + 1 + 11 * V1.

param_kinds(Ps, Ks) :- findall(K, member(param(K, _), Ps), Ks).
ret_kinds(void, []).
ret_kinds(data, []).        % its words go through the generic entry
ret_kinds(tuple(Ks), Ks).
ret_kinds(w, [w]).
ret_kinds(l, [l]).
ret_kinds(p, [p]).
ret_kinds(s, [s]).
ret_kinds(d, [d]).

% A buffer has one exception byte followed by N full payload/lower words.
return_protocol(Ret, Protocol) :-
    ret_kinds(Ret, Ks), foldl(return_words, Ks, 0, N),
    ( N > 2 -> Protocol = buffer(N) ; Protocol = registers ).
return_words(p, N0, N) :- N is N0 + 2.
return_words(w, N0, N) :- N is N0 + 1.
return_words(l, N0, N) :- N is N0 + 1.
% Float words return in %xmm0 and %xmm1, not in integer registers.
return_words(s, N, N).
return_words(d, N, N).

body_params(Func, Ps, Body) :-
    ( variadic_func(Func)
    -> append(Ps, [param(p, tmp(hidden(va_snapshot)))], Body)
    ; Body = Ps ).

frame(Pools, Params, Blocks, Return, frame(Plain, Roots, Aliases),
      snapshots(Sites, Payload)) :-
    findall(N-K, (member(param(K, tmp(N)), Params)
                ; member(block(_, Phis, Is, _), Blocks),
                  ( member(phi(tmp(N), K, _), Phis)
                  ; member(I, Is), inst_dest(I, N, K) )), Temps0),
    sort(Temps0, Temps),
    findall(N-K, (member(block(_, Phis, _, _), Blocks),
                  member(phi(tmp(N), K, _), Phis)), Shadows0),
    sort(Shadows0, Shadows),
    findall(shadow(N), member(N-_, Shadows), PayloadShadows),
    findall(D, (member(block(_, _, Is, _), Blocks),
                member(let(tmp(D), w, setjmp(_), _), Is)), Sites),
    temp_storage(Sites, Pools, Params, Blocks, Temps, Keys, Lowers, Aliases0),
    shadow_storage(Sites, Pools, Blocks, Temps0, Shadows, ShadowKeys, ShadowRoots,
                   ShadowAliases),
    append(Aliases0, ShadowAliases, Aliases),
    return_storage(Return, Extra),
    findall(tmp(hidden(setjmp_buf(D))), member(D, Sites), JPlain),
    local_objects(func(frame, local, void, Params, Blocks), Locals),
    findall(local(N, Size), member(N-Size, Locals), LocalStorage),
    findall(stack_aux(N), member(N-_, Locals), LocalRoots),
    append([Keys, ShadowKeys, [thread, aux], Extra, JPlain, LocalStorage], Plain),
    findall(lower(setjmp_snapshot(D)), member(D, Sites), SnapRoots),
    findall(lower(tmp(hidden(setjmp_buf(D)))), member(D, Sites), JRoots),
    % Explicit stack auxes are the final root group before jmpbufs,
    % as filc_function_origin_stack_aux_begin/end_index specifies.
    append([Lowers, ShadowRoots, SnapRoots, LocalRoots, JRoots], Roots),
    % Preserve the old assoc's canonical payload traversal order.
    findall(tmp(N), member(N-_, Temps), TempPayload),
    append(TempPayload, PayloadShadows, Payload0), sort(Payload0, Payload).

% shadow_storage(+Sites, +Pools, +Blocks, +Defs, +Shadows, -Keys, -Roots,
% -Aliases): the phi shadows' plain keys, root keys and aliases
% (docs/perf.md item 9). A shadow is stored and loaded only inside one
% edge's parallel copy (filc_amd64.pl's edge_moves//4, which checks that
% no safepoint is inside it), so in the allocating modes (pools not
% shared) of a function without setjmp sites, the i-th phi of class C in
% its block uses shadow_slot(C, i), C being int (w, l), p or float (s,
% d), and a pointer phi's lower the root lower(shadow_slot(p, i)). A
% temporary defined more than once (Defs, one N-K per definition) keeps
% a shadow of its own, as every phi does in the reference layout.
shadow_storage(Sites, Pools, Blocks, Defs, Shadows, Keys, Roots, Aliases) :-
    (   Sites == [], Pools \== shared
    ->  findall(N-x, member(N-_, Defs), Ds0), keysort(Ds0, Ds),
        group_pairs_by_key(Ds, Counted),
        findall(N, member(N-[_], Counted), Once0), sort(Once0, Once),
        findall(Ps, ( member(block(_, Phis, _, _), Blocks),
                      block_shadows(Phis, Once, Ps) ), PerBlock),
        append(PerBlock, Positions),
        findall(N, member(N-_-_, Positions), Placed0), sort(Placed0, Placed),
        findall(N-K, ( member(N-K, Shadows), \+ ord_memberchk(N, Placed) ), Own),
        foldl(class_count(PerBlock), [int, p, float], Counts, []),
        findall(shadow(N), member(N-_, Own), OwnKeys),
        findall(shadow_slot(C, I), ( member(C-M, Counts), Last is M-1,
                                     between(0, Last, I) ), SlotKeys),
        append(OwnKeys, SlotKeys, Keys),
        findall(lower(shadow(N)), member(N-p, Own), OwnRoots),
        ( memberchk(p-MP, Counts) -> true ; MP = 0 ),
        LastP is MP-1,
        findall(lower(shadow_slot(p, I)), between(0, LastP, I), SlotRoots),
        append(OwnRoots, SlotRoots, Roots),
        findall(A, ( member(N-C-I, Positions),
                     ( A = shadow(N)-shadow_slot(C, I)
                     ; C == p, A = lower(shadow(N))-lower(shadow_slot(p, I)) ) ),
                Aliases)
    ;   findall(shadow(N), member(N-_, Shadows), Keys),
        findall(lower(shadow(N)), member(N-p, Shadows), Roots),
        Aliases = []
    ).

% block_shadows(+Phis, +Once, -Positions): N-Class-Index for each phi of
% a block whose destination is defined once, numbered within its class.
block_shadows(Phis, Once, Positions) :-
    foldl(phi_position(Once), Phis, [int-0, p-0, float-0]-Positions, _-[]).

phi_position(Once, phi(tmp(N), K, _), Next0-Ps0, Next-Ps) :-
    (   ord_memberchk(N, Once), shadow_class(K, C)
    ->  nth0(J, Next0, C-I, Rest), nth0(J, Next, C-I1, Rest), I1 is I+1,
        Ps0 = [N-C-I|Ps]
    ;   Next = Next0, Ps0 = Ps
    ).

shadow_class(w, int).
shadow_class(l, int).
shadow_class(p, p).
shadow_class(s, float).
shadow_class(d, float).

% class_count(+PerBlock, +Class, -Counts0, -Counts): Class-M with M the
% largest number of Class phis a block shares, when M > 0.
class_count(PerBlock, C, [C-M|Cs], Cs) :-
    findall(L, ( member(Ps, PerBlock),
                 findall(x, member(_-C-_, Ps), Xs), length(Xs, L) ), Ls),
    max_list([0|Ls], M), M > 0, !.
class_count(_, _, Cs, Cs).

% Under --lowers=shared a derived flight's address has a slot of its
% own and its lower is its root's lowers[] entry (lower_roots.pl).
temp_storage([], Pools, Ps, Bs, Temps, Keys, Lowers, Aliases) :-
    (   lowers_mode(shared) -> derived_lowers(Ps, Bs, Derived) ; empty_assoc(Derived) ),
    temp_slots(Pools, Derived, Ps, Bs, Temps, Map, NS, NP, NW, NF, NA),
    storage_keys(scalar, NS, Scalars), storage_keys(float, NF, Floats),
    storage_keys(pointer, NP, Pointers), storage_keys(wide, NW, Wides),
    storage_keys(address, NA, Addresses),
    append([Scalars, Floats, Pointers, Addresses, Wides], Keys),
    maplist(storage_lower, Pointers, Lowers),
    assoc_to_list(Map, Pairs), foldl(storage_alias(Map, Derived), Pairs, Aliases, []).
temp_storage([_|_], _, _, _, Temps, _, _, _) :-
    memberchk(_-x, Temps), !,
    throw(nanofil_error('long double in a function that calls setjmp is not supported')).
temp_storage([_|_], _, _, _, Temps, Keys, Lowers, []) :-
    findall(tmp(N), member(N-_, Temps), Keys),
    findall(lower(tmp(N)), member(N-p, Temps), Lowers).
storage_keys(Pool, N, Keys) :-
    Last is N - 1, findall(storage(Pool, I), between(0, Last, I), Keys).
storage_lower(Key, lower(Key)).
storage_alias(_, _, N-storage(pointer,I),
              [tmp(N)-storage(pointer,I),lower(tmp(N))-lower(storage(pointer,I))|As], As) :- !.
storage_alias(Map, Derived, N-storage(address,I),
              [tmp(N)-storage(address,I),lower(tmp(N))-lower(storage(pointer,J))|As], As) :- !,
    get_assoc(N, Derived, R), get_assoc(R, Map, storage(pointer,J)).
storage_alias(_, _, N-storage(scalar,I), [tmp(N)-storage(scalar,I)|As], As) :- !.
storage_alias(_, _, N-storage(float,I), [tmp(N)-storage(float,I)|As], As) :- !.
storage_alias(_, _, N-storage(wide,I), [tmp(N)-storage(wide,I)|As], As).
return_storage(registers, []).
return_storage(buffer(_), [retbuf]).
inst_dest(let(tmp(N), K, _, _), N, K).
inst_dest(flight(tmp(N), _, _, _), N, p).
inst_dest(local_load(tmp(N), K, _, _, _), N, K).
inst_dest(call(result(tmp(N), K), _, _), N, K).
inst_dest(call(tuple(Tos), _, _), N, K) :- member(result(tmp(N), K), Tos).
inst_dest(uses(I, _), N, K) :- inst_dest(I, N, K).
inst_dest(asm_fixed(_, _, Outs), N, w) :- member(_-tmp(N), Outs).

% No physical locations: these are ordered words and their sources.
fast_params(Ps, Ts) :- foldl(fast_param, Ps, Ts, []).
% The cuts keep these per-word steps deterministic: a choicepoint per
% temporary or argument (9,000 in SQLite's sqlite3VdbeExec) would pin
% the trail and heap of the rest of the function's emission.
fast_param(param(p,T), [wf(l,T),wf(l,lower(T))|Ts], Ts) :- !.
fast_param(param(K,T), [wf(K,T)|Ts], Ts) :- K \== p.
fast_args(As, Ts) :- foldl(fast_arg, As, Ts, []).
fast_arg(arg(p,V), [wf(l,addr(V)),wf(l,lower(V))|Ts], Ts) :- !.
fast_arg(arg(K,V), [wf(K,val(K,V))|Ts], Ts) :- K \== p.

% Generic cells are one eightbyte per source value, not per fast word.
% Source names for adapters are abstract too: data(I), aux(I), snapshot.
generic_args(Args, Cells) :-
    findall(cell(I, B, V, Lower),
            (nth0(I, Args, arg(K,V)), value_lower(K,V,Lower), payload_class(K,B)), Cells).
payload_class(p,l).
payload_class(K,K) :- K \== p.
value_lower(p, V, lower(V)).
value_lower(K, _, none) :- K \== p.
generic_params(Ks, Ts) :-
    findall(wf(B, Source), (nth0(I,Ks,K), packet_word(K,I,B,Source)), Ts).
packet_word(p, I, l, data(I)).
packet_word(p, I, l, aux(I)).
packet_word(K, I, K, data(I)) :- K \== p.

result_tos(void, []).
result_tos(result(T,K), [result(T,K)]).
result_tos(tuple(Tos), Tos).
result_ret(void, void).
result_ret(result(_,K), K).
result_ret(tuple(Tos), tuple(Ks)) :-
    findall(K, member(result(_,K), Tos), Ks).
result_slots(Tos, Slots) :- foldl(result_slot, Tos, Slots, []).
result_slot(result(T,p), [T,lower(T)|Ss], Ss) :- !.
result_slot(result(T,K), [T|Ss], Ss) :- K \== p.

% Results name their channels explicitly. Scalar floating results are
% distinct from integer slots; the target must test the exception first.
% A tuple with a float word names each slot's class: typed(K-Slot).
fast_result(Res, result(Return, Channels)) :-
    result_ret(Res, Ret), return_protocol(Ret, Return),
    ( Res = result(T,K), memberchk(K,[s,d]) -> Channels = float(K,T)
    ; Res = tuple(Tos), float_tuple(Tos)
    -> foldl(typed_slot, Tos, Typed, []), Channels = typed(Typed)
    ; result_tos(Res,Tos), result_slots(Tos,Slots), Channels = slots(Slots) ).
float_tuple(Tos) :- member(result(_,K), Tos), memberchk(K, [s,d]), !.
typed_slot(result(T,p), [l-T,l-lower(T)|Ss], Ss) :- !.
typed_slot(result(T,K), [K-T|Ss], Ss).
generic_result(Res, receive_generic(Need, Cells)) :-
    result_tos(Res, Tos), length(Tos,N), Need is 8*N,
    findall(cell(I,K,T,Lower),
            (nth0(I,Tos,result(T,K)), value_lower(K,T,Lower)), Cells).

lower_block(Module, Ret, Return, Snapshots, block(L,Ps,Is0,J0), block(L,Ps,Is,J)) :-
    maplist(lower_inst(Module, Snapshots), Is0, Is),
    lower_jump(Ret, Return, J0, J).

lower_inst(Module, _, call(Res,global(F),Args), abi(Actions)) :- !,
    call_signature(Res, Args, Sig0), call_symbol_signature(Res, Args, Sig0, Sig),
    direct_target(Module,F,Sig,Target),
    fast_result(Res, Result), Result = result(Return,_), fast_args(Args,Words),
    Call = [origin(c), reserve_result(Return),
            invoke(Target, Return, Words), Result, release_result(Return)],
    (   small_copy(Module, F, Res, Args, Filter)
    ->  append([Filter|Call], [copy_join], Actions)
    ;   Actions = Call
    ).
lower_inst(_, _, fused(check_function,call(Res,P,Args)), abi(Actions)) :- !,
    call_signature(Res,Args,Sig), fast_result(Res,Result),
    Result = result(Return,_), fast_args(Args,Words),
    generic_args(Args,Cells), length(Args,N), Size is 8*N,
    generic_result(Res,GenericResult),
    Actions = [origin(c), reserve_result(Return),
               dispatch(P,Sig,Return,Words,Result,Size,Cells,GenericResult),
               release_result(Return)].
lower_inst(Module, _, let(tmp(D),p,copy,[global(S)]),
           abi([origin(c), getter(Target,c,D)])) :- !,
    getter_target(Module,S,Target).
lower_inst(_, snapshots(_,Keys), let(tmp(D),w,setjmp(Kind),[Buf,Mask]),
           abi([origin(c), returns_twice(D,KindNo,Buf,Mask,Keys)])) :- !,
    setjmp_kind(Kind,KindNo).
lower_inst(_, _, let(tmp(D),p,va_args,[const(Off)]),
           abi([snapshot_cursor(tmp(hidden(va_snapshot)),Off,D)])) :- !.
lower_inst(_, _, let(tmp(D),K,va_arg,[P]),
           abi([origin(c), consume_va(K,P,Size,D)])) :- !,
    % A long double's cell is 16 bytes at 16 (docs/float.md).
    ( K == x -> Size = 16 ; width_bytes(K,Size) ).
lower_inst(_, _, local_alloc(Name, _), abi([initialize_local(Name)])) :- !.
lower_inst(_, _, I, I).

% Returns are actions too: materialize before popping roots, then signal
% success in the appropriate exception channel. No safepoint intervenes.
% A data function (zreturn) leaves its words in the thread's call
% buffer and their byte count in %rdx, which its generic entry returns.
lower_jump(data, registers, ret(V), abi_return([return_data(V),pop_frame,success(registers)])) :- !.
lower_jump(K, Return, ret(V), abi_return([return_value(K,V),pop_frame,success(Return)])) :- !.
lower_jump(tuple(Ks), buffer(N), rets(Vs),
           abi_return([return_buffer(Words),success_buffer,pop_frame,native_return])) :- !,
    maplist(return_arg,Ks,Vs,Args), fast_args(Args,Words), length(Words,N).
lower_jump(tuple(Ks), registers, rets(Vs),
           abi_return([return_typed(Ks,Vs),pop_frame,success(registers)])) :-
    member(K, Ks), memberchk(K, [s,d]), !.
lower_jump(_, registers, rets(Vs),
           abi_return([return_registers(Vs),pop_frame,success(registers)])) :- !.
lower_jump(_, Return, ret, abi_return([pop_frame,success(Return)])) :- !.
lower_jump(_, _, J, J).
return_arg(K,V,arg(K,V)).

setjmp_kind(setjmp, 0).
setjmp_kind('_setjmp', 1).
setjmp_kind(sigsetjmp, 2).

call_signature(Res, Args, Sig) :-
    result_ret(Res,Ret), findall(K,member(arg(K,_),Args),Ks), signature(Ret,Ks,Sig).

% call_symbol_signature(+Res, +Args, +Sig0, -Sig): Sig names the weak
% thunk a direct call goes through. Every call of more than 16 arguments has
% the never signature, so its thunk is named never(R-A) by the whole
% word list instead: two such calls with different words (a variadic
% callee's, say) must not share one thunk and its packet size.
call_symbol_signature(Res, Args, Sig0, Sig) :-
    (   never_signature(Sig0)
    ->  result_ret(Res,Ret), findall(K,member(arg(K,_),Args),Ks),
        word_codes(Ret, Ks, Code), Sig = never(Code)
    ;   Sig = Sig0
    ).
word_codes(Ret, Ks, R-A) :-
    ret_kinds(Ret, RetKs),
    maplist(class_digit, RetKs, RDs), maplist(class_digit, Ks, ADs),
    bijective_value(RDs, R), bijective_value(ADs, A).
% small_copy(+Module, +F, +Res, +Args, -Filter): the call is a memcpy or
% memmove of a constant 1 to 16 bytes that the module does not define, so
% the emitter may put the inline filter of docs/perf.md item 7a in front
% of the unchanged call; Filter is copy_filter(Dst, Src, N, Res).
small_copy(Module, F, Res, [arg(p,D),arg(p,S),arg(l,const(N))],
           copy_filter(D,S,N,Res)) :-
    memberchk(F, [memcpy,memmove]),
    integer(N), N >= 1, N =< 16,
    ( Res == void -> true ; Res = result(_,p) ),
    \+ func_named(Module,F,_), \+ data_named(Module,F).

% A weak definition may be replaced by another object's, so the module's
% own calls and addresses of it go through its PLT getter, as an
% external symbol's do; a weak declaration's getter may be null.
direct_target(Module,F,_,implementation(F,Sig)) :-
    func_named(Module,F,Func), \+ variadic_named(Module,F),
    \+ weak_defined(Module,F), !,
    Func = func(_,_,Ret,Ps,_), param_kinds(Ps,Ks), signature(Ret,Ks,Sig).
direct_target(_,F,Sig,entry(F,Sig)).
getter_target(Symbols, S, Target) :-
    (   ( func_named(Symbols,S,_) ; data_named(Symbols,S) ),
        \+ weak_defined(Symbols,S)
    ->  Target = local_getter(S)
    ;   weak_declared(Symbols,S)
    ->  Target = weak_getter(S)
    ;   Target = external_getter(S)
    ).

% Adapter plans are consumed by public generic entries and weak thunks.
% The void generic result is one zero word, despite having no fast value.
adapter_return(data, adapter_result(registers,data,dynamic,packet([],[]))) :- !.
adapter_return(Ret, adapter_result(Return,Channel,Size,Packet)) :-
    return_protocol(Ret,Return), ret_kinds(Ret,Ks), length(Ks,N),
    Size is 8*max(1,N),
    ( Ks = [] -> Channel = void
    ; Ks = [K], memberchk(K,[s,d]) -> Channel = float(K)
    ; member(K, Ks), memberchk(K,[s,d]) -> Channel = typed(Ks)
    ; Channel = words ),
    generic_params(Ks, Words), findall(S,member(wf(_,S),Words),Copies),
    ( Ks = [] -> Zeros = [data(0),aux(0)]
    ; findall(aux(I),(nth0(I,Ks,K0),K0 \== p),Zeros) ),
    Packet = packet(Copies,Zeros).
public_object(Func, _, Object) :-
    Func = func(_,_,Ret,Ps,_), param_kinds(Ps,Ks),
    length(Ps,N), Need is 8*N, adapter_return(Ret,Result),
    ( variadic_func(Func)
    -> generic_params(Ks,Prefix),
       append(Prefix,[wf(l,snapshot),wf(l,snapshot)],Words),
       Object = generic_only(promote_incoming(Need,Words,Result))
    ; signature(Ret,Ks,Sig), generic_params(Ks,Words),
      ( never_signature(Sig) -> Object = generic_only(promote_incoming(Need,Words,Result))
      ; Object = fast_and_generic(Sig,adapt(Need,Words,Result)) ) ).

%! lower_thunks(+Module, -Thunks) is det.
%
%  Module needs one thunk per symbol and signature for direct calls
%  that cannot use a body directly. The linker can share weak thunks
%  across files. A variadic declaration keeps the thunk local even
%  when the getter is weak and needs a null check.
lower_thunks(Module, Thunks) :-
    Module = module(Items), module_symbols(Module, Symbols),
    findall(t(F,Sig,Ret,Ks),
            (member(func(_,_,_,_,Bs),Items),member(block(_,_,Is,_),Bs),
             member(call(Res,global(F),Args),Is),
             direct_target(Symbols,F,unused,Target), Target = entry(F,unused),
             result_ret(Res,Ret),findall(K,member(arg(K,_),Args),Ks),
             signature(Ret,Ks,Sig0), call_symbol_signature(Res,Args,Sig0,Sig)), Ts0),
    sort(Ts0,Ts1), one_per_symbol(Ts1,Ts),
    maplist(lower_thunk(Symbols,Items),Ts,Thunks).
one_per_symbol([], []).
one_per_symbol([T|Ts0], [T|Ts]) :-
    T = t(F,Sig,_,_), exclude(same_symbol(F,Sig),Ts0,Ts1), one_per_symbol(Ts1,Ts).
same_symbol(F,Sig,t(F,Sig,_,_)).
% Ref is weak if the callee is declared weak: its getter may be null;
% local if this module defines it with local linkage, so that the thunk
% is local too and never merges with another object's thunk for its own
% local function of the same name, as clang keeps such thunks local.
% Local data called directly is the same: its thunk calls this module's
% getter, whose function check traps, and another object's function d
% must not replace it.
lower_thunk(Symbols, Items, t(F,Sig,Ret,Ks),
            thunk(F,Ref,Sig,Words,Cells,ArgsSize,Result,Need)) :-
    (   memberchk(data(F,extern(variadic),_,[]),Items)
    ->  ( weak_declared(Symbols,F) -> Ref = local_weak ; Ref = local )
    ;   weak_declared(Symbols,F) -> Ref = weak
    ;   func_named(Symbols,F,func(_,local,_,_,_)) -> Ref = local
    ;   ir:data_item(Symbols,F,data(_,L,_,_)), memberchk(L,[local,ro(local),tls(local)])
    ->  Ref = local
    ;   Ref = strong
    ),
    findall(param(K,tmp(I)),nth0(I,Ks,K),Ps), fast_params(Ps,Words),
    thunk_cells(Ks,0,0,Cells),
    length(Ks,N), ArgsSize is 8*N,
    adapter_return(Ret,Result), ret_kinds(Ret,RKs), length(RKs,NR), Need is 8*NR.

% Native saves are indexed by flattened word, generic cells by value.
% These saves are not roots: until the callee's entry records them, an
% incoming capability is rooted only by its caller (abi-findings.md).
thunk_cells([], _, _, []).
thunk_cells([K|Ks], I, W, [cell(I,B,saved(W),Lower)|Cells]) :-
    payload_class(K,B),
    ( K == p -> L is W+1, Lower = saved(L), Next is W+2
    ; Lower = none, Next is W+1 ),
    I1 is I+1, thunk_cells(Ks,I1,Next,Cells).

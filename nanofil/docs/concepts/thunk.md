# thunk

**nanofil** · The compiler emits the same instructions in `filc_amd64:thunk//1` and [thunk_lines].

A thunk is a small function that calls another function on the caller's behalf. When nanofil compiles a call to a function in another file, it can emit a weak thunk. The linker can replace the thunk with a matching definition from the other file.

If the call reaches the thunk, the thunk saves the arguments and calls the function's [[getter]]. It reads the signature from the function object. If the signature matches the call, the thunk can use the fast entry. Otherwise it packs the arguments into cells, calls the generic entry and reads the result from the buffer.

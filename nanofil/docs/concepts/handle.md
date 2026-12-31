# runtime handle / handle

**nanofil** · [Special] in [Values.v](../../rocq/theories/core/Values.v)

When the C library calls `main`, its stack can still hold a pointer to a
thread object or a saved jump buffer. The program can copy that pointer,
but its [[capability]] grants no access to the object's bytes. The runtime
can use the object through operations specific to its kind.

The AMD64 proof tracks the kind and [[identity]] of each handle separately
from ordinary data objects. The startup check reads the header to verify
the kind and the empty bounds. The runtime must still attest that it issued
the handle. Matching bytes alone cannot establish that fact.

# fusion

**nanofil**

Fusion combines a [[check]] and the [[raw-access|raw access]] that uses
its result into one backend instruction. The backend can keep the
checked address in registers instead of giving it a slot in the
stack frame.

For example, the code for a fused store tests the pointer before it
writes the value. If the check fails, the machine branches to the
[[trap]] and skips the store.

In Rocq, [fused_step] selects the pair. The definition [pair_agrees]
relates the emitted code to the two steps in the IR.

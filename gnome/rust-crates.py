# Lays out the libc and rustix crates as Fil-C's glibc does, at any version.
#
# Fil-C's sys/epoll.h defines __EPOLL_PACKED as empty, so on x86_64
# `struct epoll_event` is 16 bytes with its data at offset 8, where a
# pointer stays aligned; the runtime converts it to the kernel's packed,
# 12-byte layout. The libc crate and rustix's libc backend declare the
# struct repr(packed) on x86_64, so every key that epoll_wait returns
# through them would come from the wrong bytes. Both crates write that
# packing as `#[cfg_attr(PREDICATE, repr(packed))]` just above the struct,
# and this script makes `target_arch = "x86_64"` false in that predicate.
# rustix's linux_raw backend talks to the kernel directly and keeps the
# kernel's packed layout.
#
#   rust-crates.py copy NAME MANIFEST_DIR DEST   rewritten copy at DEST
#   rust-crates.py in-place NAME DIR             rewrite DIR itself
#
# The script fails when a crate packs the struct in a way it does not
# recognize, so a new crate version cannot silently keep the packing.
import hashlib
import json
import os
import re
import shutil
import sys
import tempfile

X86_64 = re.compile(r'target_arch\s*=\s*"x86_64"')


def cfg_attrs(text):
    """Yields (start, end, predicate span) of each `#[cfg_attr(..., repr(packed))]`."""
    for m in re.finditer(r"#\[cfg_attr\(", text):
        depth, i = 1, m.end()
        while depth:
            depth += {"(": 1, ")": -1}.get(text[i], 0)
            i += 1
        inner = text[m.end() : i - 1]
        if re.search(r",\s*repr\(packed\)\s*,?\s*$", inner):
            yield m.start(), i, inner


def declaration(struct):
    return re.compile(r"^[ \t]*(?:pub(?:\([^)]*\))?\s+)?struct %s\b" % struct, re.M)


def attrs_before(text, struct):
    """The attribute block just above each declaration of STRUCT."""
    for m in declaration(struct).finditer(text):
        start = m.start()
        # Walk up over attributes, comments and blank lines. Reading upward,
        # an attribute's later lines close more parentheses than they open.
        lo, depth = text.rfind("\n", 0, start) + 1, 0
        while lo > 0:
            prev = text.rfind("\n", 0, lo - 1) + 1
            line = text[prev:lo].strip()
            if not line.startswith("//"):
                depth += line.count(")") - line.count("(")
            if not (depth > 0 or not line or line.startswith(("#[", "//"))):
                break
            lo = prev
        yield lo, start


def unpack(text, struct, keep=lambda pred: False):
    """Makes x86_64 false in the packing attributes above STRUCT."""
    changed = 0
    for lo, hi in list(attrs_before(text, struct)):
        for a, b, pred in reversed(list(cfg_attrs(text[lo:hi]))):
            if not X86_64.search(pred) or keep(pred):
                continue
            new = X86_64.sub("any()", text[lo + a : lo + b])
            text = text[: lo + a] + new + text[lo + b :]
            changed += 1
        if re.search(r"#\[repr\([^)]*packed", text[lo:hi]):
            sys.exit(f"rust-crates: {struct} has an unconditional repr(packed)")
    return text, changed


def rewrite(name, root):
    changed = []
    if name == "libc":
        files = [os.path.join(root, "src/unix/linux_like/mod.rs")]
        struct, keep = "epoll_event", lambda pred: False
    elif name == "rustix":
        files = [
            os.path.join(d, f)
            for d, _, fs in os.walk(os.path.join(root, "src"))
            for f in fs
            if f == "epoll.rs" and "linux_raw" not in d
        ]
        # rustix 1.x puts both backends' packing above one struct; the
        # one under not(libc) is linux_raw's.
        struct, keep = "Event", lambda pred: "not(libc)" in pred
    else:
        return changed
    for path in files:
        if not os.path.exists(path):
            continue
        with open(path) as f:
            text = f.read()
        if not declaration(struct).search(text):
            continue
        new, n = unpack(text, struct, keep)
        for lo, hi in attrs_before(new, struct):
            for _, _, pred in cfg_attrs(new[lo:hi]):
                if X86_64.search(pred) and not keep(pred):
                    sys.exit(f"rust-crates: {path}: {struct} is still packed on x86_64")
        if n:
            with open(path, "w") as f:
                f.write(new)
            changed.append(os.path.relpath(path, root))
    return changed


def main():
    mode, name = sys.argv[1], sys.argv[2]
    if mode == "copy":
        src, dest = sys.argv[3], sys.argv[4]
        if not os.path.isdir(dest):
            os.makedirs(os.path.dirname(dest), exist_ok=True)
            tmp = tempfile.mkdtemp(dir=os.path.dirname(dest))
            shutil.copytree(src, tmp, dirs_exist_ok=True, symlinks=True)
            for d, _, fs in os.walk(tmp):
                os.chmod(d, 0o755)
                for f in fs:
                    p = os.path.join(d, f)
                    if not os.path.islink(p):
                        os.chmod(p, 0o644)
            if not rewrite(name, tmp):
                shutil.rmtree(tmp)
                sys.exit(f"rust-crates: no epoll struct to unpack in {name} at {src}")
            try:
                os.rename(tmp, dest)
            except OSError:
                shutil.rmtree(tmp)  # another unit made it first
    elif mode == "in-place":
        root = sys.argv[3]
        changed = rewrite(name, root)
        if not changed:
            sys.exit(f"rust-crates: nothing to change in {root}")
        sums = os.path.join(root, ".cargo-checksum.json")
        if os.path.exists(sums):
            with open(sums) as f:
                data = json.load(f)
            for rel in changed:
                with open(os.path.join(root, rel), "rb") as f:
                    data["files"][rel] = hashlib.sha256(f.read()).hexdigest()
            with open(sums, "w") as f:
                json.dump(data, f)
    else:
        sys.exit(__doc__)


main()

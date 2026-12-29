"""Keep one copy of each build-tree header in an installed FTLC archive.

FTLC reads members in order and registers snapshots before it checks the
member's header hashes. Keep the first occurrence and all the hashes. Only
compact finished archives: removing or reordering members could otherwise
lose the first copy. Standalone objects keep their own snapshots.
"""

import os
from pathlib import Path
import struct
import sys
import tempfile


def compact_object(obj, headers):
    # Match FTLC 0.5.3's x86-64 object_file in src/os/linux/elf.cpp. Its only
    # sections are the null section, .ftlc.tu and the section name table.
    if not obj.startswith(b'\x7fELF\x02\x01') or obj[60:76] != b'\x03\0\x02\0ftlc-unit 1\n':
        return None
    shoff = struct.unpack_from('<Q', obj, 40)[0]
    if shoff + 192 != len(obj):
        return None
    off, size = struct.unpack_from('<QQ', obj, shoff + 64 + 24)
    names, length = struct.unpack_from('<QQ', obj, shoff + 128 + 24)
    # strip can reorder strings without changing section order.
    name = struct.unpack_from('<I', obj, shoff + 64)[0]
    if (off != 64 or names != off + size or names + length > shoff
            or not obj[names:names + length].startswith(b'.ftlc.tu\0', name)):
        return None

    # Values are length-prefixed and may themselves contain field names.
    out = bytearray()
    start = 0
    pos = 76
    pair = None
    while pos < names:
        end = obj.index(b'\n', pos, names)
        key, count = obj[pos:end].split()
        next_pos = end + 2 + int(count)
        if next_pos <= end + 1 or next_pos > names or obj[next_pos - 1] != 10:
            raise ValueError('invalid FTLC field length')
        if pair is not None and key != b'snapshot-text':
            return None
        if key == b'snapshot-path':
            pair = pos
            path = os.path.normpath(obj[end + 1:next_pos - 1])
        elif key == b'snapshot-text':
            if pair is None:
                return None
            text = obj[end + 1:next_pos - 1]
            if path in headers and headers[path] == text:
                out.extend(obj[start:pair])
                start = next_pos
            else:
                headers[path] = text
            pair = None
        pos = next_pos
    if not start:
        return obj
    out.extend(obj[start:names])
    new_names = len(out)
    out.extend(obj[names:names + length])
    out.extend(bytes(-len(out) % 8))
    new_shoff = len(out)
    out.extend(obj[shoff:])
    struct.pack_into('<Q', out, 40, new_shoff)
    struct.pack_into('<Q', out, new_shoff + 64 + 32, new_names - off)
    struct.pack_into('<Q', out, new_shoff + 128 + 24, new_names)
    return out


def compact(path):
    with path.open('rb') as src, tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        if src.read(8) != b'!<arch>\n':
            return
        headers = {}
        target = Path(tmp) / 'archive'
        with target.open('wb') as dst:
            dst.write(b'!<arch>\n')
            while header := src.read(60):
                if header[58:] != b'`\n':
                    return
                size = int(header[48:58])
                obj = src.read(size)
                if len(obj) != size:
                    return
                src.read(size % 2)
                name = header[:16].rstrip()
                # GNU ar stores long names separately. FTLC objects have no
                # ELF symbols, so never rewrite an index with member offsets.
                if name == b'/':
                    if obj != bytes(4):
                        return
                elif name != b'//':
                    obj = compact_object(obj, headers)
                    if obj is None:
                        return
                dst.write(header[:48] + b'%-10d' % len(obj) + b'`\n')
                dst.write(obj)
                if len(obj) % 2:
                    dst.write(b'\n')
            if dst.tell() >= src.tell():
                return
        target.chmod(path.stat().st_mode)
        target.replace(path)


for arg in sys.argv[1:]:
    compact(Path(arg))

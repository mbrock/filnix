"""Read Hello's RELRO bytes and every relocation that writes to the image."""
from pathlib import Path
import re
import struct
import subprocess


def require(ok, message):
    if not ok:
        raise ValueError(message)


def relro(image, *, library=False):
    """Read RELRO and record each relocated byte. Libraries also expose fixed getter code."""
    def records(fmt, pos, size):
        require(pos + size <= len(image), 'truncated ELF table')
        return list(struct.iter_unpack(fmt, image[pos:pos + size]))

    ident, kind, arch, _, _, ph, sh, _, _, ps, pn, ss, sn, _ = struct.unpack_from('<16sHHIQQQIHHHHHH', image)
    require(ident[:7] == b'\x7fELF\x02\x01\x01' and (kind, arch, ps, ss) == (3, 62, 56, 64), 'expected an AMD64 PIE')
    segments = records('<IIQQQQQQ', ph, pn * ps)
    sections = records('<IIQQQQIIQQ', sh, sn * ss)

    def position(addr, width):
        result, = [off + addr - v for tag, _, off, v, _, size, _, _ in segments
                   if tag == 1 and v <= addr and addr + width <= v + size and off + size <= len(image)]
        return result

    # Read every entry that the loader will process. This image uses two
    # RELA tables. Reject other formats rather than assuming their writes
    # cannot intersect the words below.
    dynamic, = [p for p in segments if p[0] == 2]
    require(position(dynamic[3], dynamic[5]) == dynamic[2], 'inconsistent PT_DYNAMIC')
    tags = {}
    for tag, val in records('<qQ', dynamic[2], dynamic[5]):
        if tag == 0:
            break
        if tag != 1:  # DT_NEEDED can repeat.
            require(tag not in tags, 'duplicate dynamic tag')
            tags[tag] = val
    else:
        raise ValueError('unterminated PT_DYNAMIC')
    # GNU ld emits DT_FLAGS with DF_BIND_NOW for an eagerly bound PIE.
    extra = {14, 30, 0x70000000, 0x70000001, 0x70000003, 0x6ffffffc, 0x6ffffffd} if library else {30}
    if not library and 30 in tags:
        require(tags[30] == 8, 'unexpected DT_FLAGS in executable')
    require(tags.keys() <= extra | {2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 23, 25, 26, 27, 28, 29,
                            0x6ffffef5, 0x6ffffff0, 0x6ffffff9, 0x6ffffffb, 0x6ffffffe, 0x6fffffff},
            'unsupported dynamic tag')
    require(tags[9] == 24 and tags[20] == 7, 'expected ELF64 RELA records')
    tables = [(tags[7], tags[8]), (tags[23], tags[2])]
    require(not any(s[1] in (9, 19) for s in sections), 'unexpected REL or RELR section')
    require(sorted((s[3], s[4], s[5], s[9]) for s in sections if s[1] == 4) ==
            sorted((a, position(a, size), size, 24) for a, size in tables), 'inconsistent relocation sections')
    dynsym, = [s for s in sections if s[1] == 11]
    require(dynsym[9] == tags[11] == 24 and dynsym[3] == tags[6], 'inconsistent dynamic symbols')
    writes = {}
    for table, (a, size) in enumerate(tables):
        entries = records('<QQq', position(a, size), size)
        if table == 0:
            require(tags[0x6ffffff9] <= len(entries), 'invalid relative relocation count')
        for index, (dst, info, addend) in enumerate(entries):
            # RELATIVE, GLOB_DAT and JUMP_SLOT each replace eight bytes.
            expected = 7 if table else 8 if index < tags[0x6ffffff9] else 6
            symbol, typ = divmod(info, 1 << 32)
            # The pinned libraries also write absolute addresses and TLS words.
            if library and expected == 6 and typ in (1, 16, 17, 18):
                valid = symbol < dynsym[5] // 24
            else:
                valid = typ == expected and (symbol == 0 if typ == 8 else 0 < symbol < dynsym[5] // 24)
            require(valid, f'unsupported relocation at {dst:#x}')
            position(dst, 8)
            for byte in range(dst, dst + 8):
                require(byte not in writes, 'overlapping relocations')
                writes[byte] = (dst, typ, addend)

    region, = [p for p in segments if p[0] == 0x6474e552]

    def read(a, width):
        require(width > 0 and region[3] <= a and a + width <= region[3] + region[5], 'outside RELRO')
        off = position(a, width)
        return int.from_bytes(image[off:off + width], 'little')

    def code(a, width):
        require(any(p[0] == 1 and p[1] & 1 and p[3] <= a and a + width <= p[3] + p[5]
                    for p in segments), 'expected executable address')
        require(all(b not in writes for b in range(a, a + width)), 'relocated getter code')
        off = position(a, width)
        return image[off:off + width]

    return (read, writes, code) if library else (read, writes)


def library_entries(exe, keys):
    """Follow the imported getters in Hello's pinned direct dependencies."""
    dynamic = subprocess.check_output(['readelf', '-dW', exe], text=True)
    runpath, = re.findall(r'\(RUNPATH\).*?\[(.*?)\]', dynamic)
    dirs = [Path(d) for d in runpath.split(':')]
    require(all(d.is_absolute() for d in dirs), 'expected pinned search path')
    found = {}
    for soname in re.findall(r'\(NEEDED\).*?\[(.*?)\]', dynamic):
        path = next(d / soname for d in dirs if (d / soname).is_file())
        symbols = subprocess.check_output(['nm', '-D', '--defined-only', path], text=True)
        getters = [(int(a, 16), k) for a, k in re.findall(
            r'^([0-9a-f]+) [TW] pizlonated_([^@\s]+)(?:@@\S+)?$', symbols, re.M) if k in keys]
        if not getters:
            continue
        require(soname in ('libc.so.6666', 'libpizlo.so'), f'unexpected provider: {soname}')
        read, writes, code = relro(path.read_bytes(), library=True)
        def relative(word):
            read(word, 8)
            require(word in writes, f'missing relocation at {word:#x}')
            target = writes[word][2]
            require(all(writes.get(b) == (word, 8, target) for b in range(word, word + 8)),
                    f'expected a relative word at {word:#x}')
            return target

        for a, k in getters:
            require(k not in found, f'ambiguous library getter: {k}')
            if code(a, 1) == b'\xe9':
                a += 5 + struct.unpack('<i', code(a + 1, 4))[0]
            body = code(a, 11)
            require(body[:3] == b'\x48\x8d\x05' and body[7:] == b'\x48\x89\xc2\xc3', f'unknown getter: {k}')
            base = a + 7 + struct.unpack_from('<i', body, 3)[0]
            require(relative(base - 16) == base and relative(base - 8) == base + (0x83 << 48),
                    f'bad function header: {k}')
            tag = read(base + 16, 8)
            require(all(b not in writes for b in range(base + 16, base + 24)), f'relocated signature: {k}')
            target = relative(base if tag else base + 8)
            code(target, 1)
            found[k] = soname, base, tag, target
    require(found.keys() == keys, f'missing library getters: {keys - found.keys()}')
    return found

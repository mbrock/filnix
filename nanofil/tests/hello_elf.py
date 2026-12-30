"""Read Hello's RELRO bytes and every relocation that writes to the image."""
import struct


def require(ok, message):
    if not ok:
        raise ValueError(message)


def relro(image):
    """Return an unsigned little-endian reader and (target, type, addend) for each relocated byte."""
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
    require(tags.keys() <= {2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 23, 25, 26, 27, 28, 29,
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
            require(typ == expected and (symbol == 0 if typ == 8 else 0 < symbol < dynsym[5] // 24),
                    f'unsupported relocation at {dst:#x}')
            position(dst, 8)
            for byte in range(dst, dst + 8):
                require(byte not in writes, 'overlapping relocations')
                writes[byte] = (dst, typ, addend)

    region, = [p for p in segments if p[0] == 0x6474e552]

    def read(a, width):
        require(width > 0 and region[3] <= a and a + width <= region[3] + region[5], 'outside RELRO')
        off = position(a, width)
        return int.from_bytes(image[off:off + width], 'little')

    return read, writes

"""Reproduce the Zig experiment at https://filnix.org/ftlc/#dependencies.

Run python3 zig-probe.py on x86-64 Linux with GNU objdump and Zig
0.18.0-dev.2087+e861c5192 on PATH. Zig's internal protocol can change.
We send `update` to one compiler process, not `hot_update`. Each row
compares the new executable with the one immediately before it.
"""

from pathlib import Path
import struct
import subprocess
import tempfile


def generated_callers(report):
    # std.zig.Server.Message.TimeReport, followed by file and decl records.
    header = struct.Struct('<4I9Q4I')
    *_, llvm_bytes, file_count, decl_count, flags = header.unpack_from(report)
    if flags & 1:
        raise RuntimeError('Expected native code generation')
    offset = header.size + llvm_bytes
    files = []
    for _ in range(file_count):
        end = report.index(b'\0', offset)
        files.append(report[offset:end])
        offset = end + 1

    count = 0
    record = struct.Struct('<IIQQQ')
    for _ in range(decl_count):
        end = report.index(b'\0', offset)
        name = report[offset:end]
        file, _, _, codegen_ns, _ = record.unpack_from(report, end + 1)
        offset = end + 1 + record.size
        if files[file].endswith(b'main.zig') and name.startswith(b'effect') and codegen_ns:
            count += 1
    if offset != len(report):
        raise RuntimeError('Unexpected Zig time report format')
    return count


def update(compiler, root):
    compiler.stdin.write(struct.pack('<II', 1, 0))  # Client.Message.Tag.update
    compiler.stdin.flush()
    while True:
        tag, size = struct.unpack('<II', compiler.stdout.read(8))
        data = compiler.stdout.read(size)
        if tag == 0:  # zig_version
            print('Zig', data.decode())
        elif tag == 2:  # emit_digest
            exe = root / '.zig-cache/o' / data[1:].hex() / 'main'
        elif tag == 11:  # time_report
            report = data
        elif tag == 1:  # error_bundle ends an update, even on success
            if struct.unpack_from('<I', data)[0]:
                raise RuntimeError(data)
            return exe, generated_callers(report)


def text_section(exe):
    headers = subprocess.check_output(['objdump', '-h', exe], text=True)
    row = next(line.split() for line in headers.splitlines() if ' .text ' in line)
    with exe.open('rb') as f:
        f.seek(int(row[5], 16))
        return f.read(int(row[2], 16))


edits = [  # name, ordinary, inline, constant, comptime, expected exit status
    ('First build', 32, 2, 10, 4, 48),
    ('Ordinary return', 33, 2, 10, 4, 49),
    ('Same constant', 33, 2, '5 + 5', 4, 49),
    ('New constant', 33, 2, '5 + 6', 4, 50),
    ('New inline result', 33, 3, '5 + 6', 4, 51),
    ('Same inline result', 33, '1 + 2', '5 + 6', 4, 51),
    ('Same comptime result', 33, '1 + 2', '5 + 6', '2 + 2', 51),
    ('New comptime result', 33, '1 + 2', '5 + 6', '2 + 3', 52),
]

with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    (root / 'main.zig').write_text(
        'const t = @import("tuning.zig");\n'
        'pub fn main() u8 { return effect0(); }\n'
        'export fn unrelated() u8 { return 61; }\n' + ''.join(
            f'export fn effect{i}() u8 {{ return t.runtime() +% t.bonus() '
            f'+% t.duration +% (comptime t.colour()) +% {i % 251}; }}\n' for i in range(1000)))
    command = ['zig', 'build-exe', 'main.zig', '-ODebug', '-fno-llvm',
               '-fincremental', '--listen=-', '--time-report', '--cache-dir', '.zig-cache']
    with subprocess.Popen(command, cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as zig:
        previous = None
        print('Edit                 Callers    Changed .text bytes')
        for name, runtime, bonus, duration, colour, expected in edits:
            (root / 'tuning.zig').write_text(
                f'pub noinline fn runtime() u8 {{ return {runtime}; }}\n'
                f'pub inline fn bonus() u8 {{ return {bonus}; }}\n'
                f'pub const duration: u8 = {duration};\n'
                f'pub fn colour() u8 {{ return {colour}; }}\n')
            exe, count = update(zig, root)
            result = subprocess.run([exe]).returncode
            if result != expected:
                raise RuntimeError(f'{name}: expected {expected}, got {result}')
            text = text_section(exe)
            changed = '-'
            if previous is not None:
                changed = abs(len(text) - len(previous)) + sum(a != b for a, b in zip(previous, text))
            print(f'{name:20} {count:7} {changed:22}')
            previous = text
        zig.stdin.write(struct.pack('<II', 0, 0))  # exit

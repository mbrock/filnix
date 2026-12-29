"""Compare the checked sbase tools with the same sources built by upstream FTLC."""

import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def measure(name, args, data, expected):
    samples = {tools / "libexec/native": [], tools / "bin": []}
    for trial in range(11):
        for directory in reversed(samples) if trial % 2 else samples:
            with tempfile.TemporaryDirectory() as work:
                start = time.perf_counter()
                result = subprocess.run(
                    [directory / name, *args], input=data, stdout=subprocess.PIPE,
                    cwd=work, check=True, timeout=30,
                )
                samples[directory].append((time.perf_counter() - start) * 1000)
                if result.stdout != expected:
                    raise ValueError(f"{directory / name} produced unexpected output")
                if name == "split":
                    size = 512 * 1024
                    parts = sorted(Path(work).iterdir())
                    if len(parts) != 8 or any(
                        part.read_bytes() != data[i * size : (i + 1) * size]
                        for i, part in enumerate(parts)
                    ):
                        raise ValueError(f"{directory / name} produced incorrect chunks")
    native, checked = map(statistics.median, samples.values())
    print(f"{name:6} {native:9.2f} {checked:10.2f} {checked / native:7.2f}x")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: bench.py PATH-TO-FTLC-PTR-SBASE")
    tools = Path(sys.argv[1]).resolve()
    lines = b"".join(b"%06d:" % i + b"x" * 56 + b"\n" for i in range(65536))
    edges = b"".join(b"%04d %04d\n" % (i, i + 1) for i in range(1100))
    print("       native ms checked ms    ratio")
    measure("head", ["-n", "65536"], lines + b"excluded\n", lines)
    measure("split", ["-b", "512K", "-", "chunk"], lines, b"")
    measure("seq", ["100000"], b"", b"".join(b"%d\n" % i for i in range(1, 100001)))
    measure("tsort", [], edges, b"".join(b"%04d\n" % i for i in range(1101)))
    text = "Héλlo\u2003World\t123\n" * 32768
    measure("wc", ["-lwm"], text.encode(), b"32768 98304 524288\n")
    measure("tr", ["[:lower:]", "[:upper:]"], text.encode(), text.upper().encode())

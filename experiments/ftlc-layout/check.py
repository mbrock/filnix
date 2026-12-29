"""Compile one FTLC object, then test it with two different collectors."""

import os
import re
import resource
import signal
import statistics
import subprocess
import tempfile
import time
from pathlib import Path


def compiler(package, name):
    out = subprocess.check_output(
        ["nix", "build", "--no-link", "--print-out-paths", f".#{package}"], text=True
    )
    return Path(out.strip()) / "bin" / name


def check(programs):
    for exe, (status, message) in programs.items():
        env = os.environ.copy()
        if exe.name == "small":
            env["REPORT_GC"] = "1"
        elif exe.name == "fugc":
            env.update(FUGC_VERIFY="1", FUGC_SCRIBBLE="1")
        subprocess.run([exe, "live", "caller"], env=env, check=True, timeout=30)
        for count in (3, 4):
            p = subprocess.run([exe] + ["stale"] * count, env=env, stderr=subprocess.PIPE,
                               text=True, timeout=30)
            if p.returncode != status or message not in p.stderr:
                raise RuntimeError(f"{exe.name} argc={count + 1}: {p.returncode}: {p.stderr}")


def measure(programs, args, trials):
    samples = {exe: [] for exe in programs}
    for trial in range(trials + 1):
        for exe in reversed(programs) if trial % 2 else programs:
            start = time.perf_counter()
            subprocess.run([exe, *args], check=True)
            if trial:
                samples[exe].append((time.perf_counter() - start) * 1000)
    return {exe: statistics.median(times) for exe, times in samples.items()}


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    src = Path(__file__).resolve().parent
    direct = compiler("ftlc-filc", "ftlc-filc")
    clang = compiler("filcc-staging", "clang")
    ptr = compiler("ftlc-ptr", "ftlc")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        obj = work / "list.o"
        small, fugc, private = work / "small", work / "fugc", work / "private"
        subprocess.run([direct, "-c", src / "list.c", "-o", obj], check=True)
        subprocess.run(["cc", "-O3", src / "small.c", obj, "-o", small], check=True)
        subprocess.run([clang, "-Wl,--as-needed", obj, "-o", fugc], check=True)
        subprocess.run([ptr, "-O3", "--pizlo-stack", "-DPRIVATE_HEAP", src / "list.c",
                        "-o", private], check=True)
        programs = {
            small: (70, "access through redirected lower"),
            fugc: (-signal.SIGTRAP, "cannot read pointer to free object"),
            private: (-signal.SIGILL, ""),
        }
        check(programs)
        run = subprocess.run([small, "list"], env=dict(os.environ, REPORT_GC="1"),
                             stderr=subprocess.PIPE, text=True, check=True, timeout=30)
        swept = re.search(r"swept=(\d+)", run.stderr)
        if not swept or int(swept[1]) < 1_000_000:
            raise RuntimeError(f"small collector retained too many nodes: {run.stderr}")
        print(run.stderr.strip())
        startup = measure(programs, [], 31)
        lists = measure(programs, ["list"], 11)
        print("runtime    startup ms   lists ms   ELF bytes")
        for exe in programs:
            print(f"{exe.name:10} {startup[exe]:10.3f} {lists[exe]:10.2f} {exe.stat().st_size:11}")

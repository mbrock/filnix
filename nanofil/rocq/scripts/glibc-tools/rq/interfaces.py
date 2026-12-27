"""Build just the interfaces imported by an rq session, using Rocq's dependency rules."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
import heapq
import hashlib
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time


# Default warning policy for the in-process worker and interface builds.
SESSION_FLAGS = ("-q", "-w", "-rewrite-rw")

PROJECT_FILES = ("_RocqProject", "_CoqProject")


def resolve_cache_dir(cache_dir=None):
    """Directory for cached rq artifacts (interfaces and worker symlink)."""
    if cache_dir:
        return Path(cache_dir).expanduser().resolve()
    env = os.environ.get("RQ_CACHE") or os.environ.get("PE_CACHE")
    if env:
        return Path(env).expanduser().resolve()
    xdg = os.environ.get("XDG_CACHE_HOME")
    base = Path(xdg).expanduser() if xdg else (Path.home() / ".cache")
    return (base / "rq").resolve()


def find_rocq_project(start, stop_at=None):
    """Search upward from directory [start] for _RocqProject or _CoqProject."""
    cur = Path(start).resolve()
    stop = Path(stop_at).resolve() if stop_at else None
    while True:
        for name in PROJECT_FILES:
            cand = cur / name
            if cand.is_file():
                return cand
        if stop is not None and cur == stop:
            return None
        if (cur / ".git").exists():
            return None
        if cur.parent == cur:
            return None
        cur = cur.parent


def parse_rocq_project(project_path):
    """Parse -R, -Q, -I and -arg directives from a _RocqProject/_CoqProject file.

    Returns (mappings, extra_flags) where each mapping is (flag, resolved_dir, logical).
    """
    project_path = Path(project_path).resolve()
    base = project_path.parent
    tokens = []
    for raw_line in project_path.read_text(encoding="utf-8", errors="replace").splitlines():
        tokens.extend(shlex.split(raw_line, comments=True))
    mappings = []
    extra_flags = []
    i = 0
    n = len(tokens)
    while i < n:
        tok = tokens[i]
        if tok in ("-R", "-Q") and i + 2 < n:
            phys = (base / tokens[i + 1]).resolve()
            logical = tokens[i + 2]
            mappings.append((tok, phys, logical))
            i += 3
        elif tok == "-I" and i + 1 < n:
            extra_flags.extend(["-I", str((base / tokens[i + 1]).resolve())])
            i += 2
        elif tok == "-arg" and i + 1 < n:
            extra_flags.extend(shlex.split(tokens[i + 1]))
            i += 2
        else:
            i += 1
    return mappings, extra_flags


def owning_mapping(file, mappings):
    """Return (index, flag, root, logical) for the deepest mapped root containing [file]."""
    file = Path(file).resolve()
    best = None
    for idx, (flag, root, logical) in enumerate(mappings):
        r = Path(root).resolve()
        if file.is_relative_to(r):
            if best is None or len(r.parts) > len(best[2].parts):
                best = (idx, flag, r, logical)
    if best is None:
        roots = ", ".join(f"{f} {r} {n or '\"\"'}" for f, r, n in mappings) or "(none)"
        raise ValueError(f"{file} is not inside any mapped directory ({roots})")
    return best


def _safe_slot(logical, idx, used):
    cand = logical if (logical and re.fullmatch(r"[A-Za-z0-9_.-]+", logical)) else f"m{idx}"
    if cand in used:
        cand = f"m{idx}_{cand}"
    used.add(cand)
    return cand


def _logical_parent(rel_vos, mirror_namespaces):
    parts = Path(rel_vos).parts
    slot = parts[0]
    prefix = mirror_namespaces.get(slot, slot)
    sub = list(parts[1:-1])
    full = ([prefix] if prefix else []) + sub
    return ".".join(full)


def _has_nested_project(rel_parent, root):
    cur = root
    for part in rel_parent.parts:
        cur = cur / part
        if any((cur / pf).is_file() for pf in PROJECT_FILES):
            return True
    return False


def dependency_rules(work, dep_flags, sources, target):
    """Keep the one-process fast path, but tolerate unrelated unfinished files."""
    def scan(files):
        return subprocess.run(["rocq", "dep", "-vos", *dep_flags, *files],
                              cwd=work, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

    def rules(result):
        # Immutable store trees ship full .vo files. Their paths are part of the cache key.
        return [re.sub(r"(/nix/store/[^ ]+)\.vos(?= |$)", r"\1.vo", line)
                for line in result.stdout.splitlines() if line.split(" ", 1)[0].endswith(".vos")]

    all_files = scan(sources)
    if not all_files.returncode:
        return rules(all_files)

    # The dependency lexer can fail on a sibling between edits. Discard its
    # partial output and walk just the target's imports in batches. Scan even
    # imports with a cached .vos so errors and new dependencies still surface.
    pending = {str(target)}
    seen = set()
    result = []
    while pending:
        batch = scan(sorted(pending))
        if batch.returncode:
            raise ValueError(batch.stderr.strip() or "rocq dep failed for an imported file")
        seen.update(pending)
        pending.clear()
        for rule in rules(batch):
            result.append(rule)
            for name in shlex.split(rule.partition(":")[2]):
                if name.endswith(".vos"):
                    source = str(Path(name).with_suffix(".v"))
                    if source not in seen:
                        pending.add(source)
    return result


class ImportEdited(Exception):
    """A source changed between starting Rocq and publishing its object."""


def source_stamp(path):
    try:
        info = path.stat()
    except FileNotFoundError:
        return None
    return info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns


def build_imports(work, rules, target, compile_flags, mirror_namespaces, lock):
    # Make decides freshness, including loaded source files and external objects.
    # Keep both the direct interfaces and the sources read by each compile.
    makefile = "\n".join(["%.vos: %.v", "\t@$@ : $(filter %.vos %.v,$^)", *rules, ""])
    plan = subprocess.run(["make", "-ns", "-j1", "--no-print-directory", "-f", "-", str(target)],
                          cwd=work, input=makefile, check=True,
                          stdout=subprocess.PIPE, text=True)
    graph = {}
    for line in plan.stdout.splitlines():
        name, _, inputs = line.partition(" :")
        graph[name] = inputs.split()
    if not graph:
        return

    # Make prints prerequisites before dependents. Walking its plan backwards
    # gives each job the length of the longest unfinished chain it can unblock.
    users = {name: [] for name in graph}
    remaining = dict.fromkeys(graph, 0)
    depth = dict.fromkeys(graph, 1)
    for name in reversed(graph):
        for dep in graph[name]:
            if dep in graph:
                users[dep].append(name)
                remaining[name] += 1
                depth[dep] = max(depth[dep], depth[name] + 1)

    def compile_one(name):
        dest = work / name
        log = work / (name + ".log")
        # A concurrent save can be older than the object a compiler produces
        # from the previous source. Make would then reuse that object forever.
        inputs = {work / f: source_stamp(work / f) for f in graph[name] if f.endswith(".v")}
        # Publish only complete objects. Inherit the build lock in case rq
        # exits while a compiler is still using this mirror.
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            staged = Path(tmp) / dest.name
            logical_parent = _logical_parent(name, mirror_namespaces)
            args = ["rocq", "c", "-q", "-vos", *compile_flags, "-Q", tmp, logical_parent,
                    "-o", str(staged), str(Path(name).with_suffix(".v"))]
            with log.open("wb") as stream:
                result = subprocess.run(args, cwd=work, stdout=stream, stderr=subprocess.STDOUT,
                                        pass_fds=(lock.fileno(),))
            for path, before in inputs.items():
                if source_stamp(path) != before:
                    dest.unlink(missing_ok=True)
                    raise ImportEdited(path.relative_to(work))
            if result.returncode:
                sys.stderr.write(log.read_text(errors="replace"))
                result.check_returncode()
            staged.replace(dest)

    try:
        jobs = int(os.getenv("RQ_JOBS", "8"))
        if jobs < 1:
            raise ValueError()
    except ValueError:
        raise OSError("RQ_JOBS must be a positive integer") from None
    ready = [(-depth[name], name) for name in graph if not remaining[name]]
    heapq.heapify(ready)
    active = {}
    start = time.monotonic()
    report = start + 15
    with ThreadPoolExecutor(max_workers=min(jobs, len(graph))) as pool:
        while ready or active:
            while ready and len(active) < jobs:
                _, name = heapq.heappop(ready)
                active[pool.submit(compile_one, name)] = name
            done, _ = wait(active, timeout=max(0, report - time.monotonic()),
                           return_when=FIRST_COMPLETED)
            for task in done:
                name = active.pop(task)
                task.result()
                for user in users[name]:
                    remaining[user] -= 1
                    if not remaining[user]:
                        heapq.heappush(ready, (-depth[user], user))
            now = time.monotonic()
            if now >= report and active:
                print(f"rq: building imports for {target.stem}.v ({now - start:.0f}s); "
                      f"compiling {next(iter(active.values()))}", file=sys.stderr, flush=True)
                report = now + 15


def prepare(file, mappings, extra_flags=(), cache_dir=None):
    """Mirror mutable loadpath roots and build stale .vos imports for [file].

    [mappings] is an ordered sequence of (flag, root_dir, logical_name) tuples
    where flag is '-R' or '-Q'. Returns (worker_flags, target_source_path).
    """
    file = Path(file).resolve()
    norm = [(flag, Path(root).resolve(), logical) for flag, root, logical in mappings]
    owner_idx, _, owner_root, _ = owning_mapping(file, norm)
    extra_flags = tuple(extra_flags)

    # Keep interfaces separate from full objects and from other toolchains.
    binary = shutil.which("rocq")
    if binary is None:
        raise FileNotFoundError("rocq is missing from PATH")
    compiler = Path(binary).resolve()
    identity = (
        tuple((f, str(r), n) for f, r, n in norm),
        extra_flags,
        str(compiler),
        os.environ.get("ROCQPATH", ""),
    )
    key = hashlib.sha256(os.fsencode(repr(identity))).hexdigest()[:24]
    cache = resolve_cache_dir(cache_dir) / "rq-interfaces"
    work = cache / key
    work.mkdir(parents=True, exist_ok=True)

    dep_flags = []
    compile_flags = []
    worker_flags = [*SESSION_FLAGS, *extra_flags]
    sources = []
    mirror_namespaces = {}
    used_slots = set()
    all_roots = [r for _, r, _ in norm]
    target_rel = None
    target_source = str(file)

    with (work / "build.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print(f"rq: waiting for the interface build in {work}", file=sys.stderr)
            fcntl.flock(lock, fcntl.LOCK_EX)

        for idx, (flag, root, logical) in enumerate(norm):
            if root.is_relative_to("/nix/store"):
                dep_flags.extend([flag, str(root), logical])
                compile_flags.extend([flag, str(root), logical])
                worker_flags.extend([flag, str(root), logical])
                continue

            slot = _safe_slot(logical, idx, used_slots)
            mirror_namespaces[slot] = logical
            mirror = work / slot
            mirror.mkdir(exist_ok=True)
            dep_flags.extend([flag, slot, logical])
            compile_flags.extend([flag, slot, logical])
            worker_flags.extend([flag, str(mirror), logical])

            more_specific = [r for j, r in enumerate(all_roots) if j != idx and r.is_relative_to(root)]
            if idx == owner_idx:
                rel_target = file.relative_to(root)
                target_rel = Path(slot) / rel_target
                target_source = str(mirror / rel_target)

            seen_dests = set()
            for src in root.rglob("*.v"):
                if src.is_relative_to(cache):
                    continue
                if any(part.startswith(".") or part == "_build" for part in src.relative_to(root).parts):
                    continue
                if any(src.is_relative_to(other) for other in more_specific):
                    continue
                rel = src.relative_to(root)
                if src != file and _has_nested_project(rel.parent, root):
                    continue
                dest = mirror / rel
                seen_dests.add(dest)
                if dest.is_symlink():
                    try:
                        if dest.readlink() != src:
                            dest.unlink()
                            dest.symlink_to(src)
                    except OSError:
                        dest.unlink(missing_ok=True)
                        dest.symlink_to(src)
                elif not dest.exists():
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.symlink_to(src)
                sources.append(str(dest.relative_to(work)))

            for dest in list(mirror.rglob("*.v")):
                if dest not in seen_dests or not dest.exists():
                    dest.unlink(missing_ok=True)
                    dest.with_suffix(".vos").unlink(missing_ok=True)

        compile_flags.extend(extra_flags)
        if sources and target_rel is not None:
            target = target_rel.with_suffix(".required_vos")
            for attempt in range(3):
                rules = dependency_rules(work, dep_flags, sources, target_rel)
                try:
                    build_imports(work, rules, target, compile_flags, mirror_namespaces, lock)
                    break
                except ImportEdited as edit:
                    if attempt == 2:
                        raise ValueError(f"{edit} kept changing during compilation") from edit
                    # The edit may have changed the set of imported modules.
                    print(f"rq: {edit} changed during compilation, rebuilding imports", file=sys.stderr)

    return worker_flags, target_source

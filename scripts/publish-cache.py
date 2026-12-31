#!/usr/bin/env python3
"""Publish observed campaign outputs without joining the build/controller loop."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import contextlib
import fcntl
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import time
import urllib.error
import urllib.request

STORE_PATH = re.compile(r"/nix/store/[0-9a-z]{32}-[^/\s]+\Z")
# Release artifacts that no machine substitutes: the NixOS disk images and
# the container tarballs (scripts/r2-cache-outputs.txt). Gigabytes each,
# they would push the closures machines do substitute out of Cachix, so
# they go to the R2 cache at cache.filnix.org (and the local one) instead.
# Their references go to Cachix in their place (the AMI's NixOS system is
# not a root of its own).
R2_ONLY = re.compile(r"/nix/store/[0-9a-z]{32}-filnix-(nixos-image|nixos-ami|[a-z0-9_-]+\.tar\.gz)\Z")


def discover_native(url):
    # Query the owning process; DuckDB cannot be opened by another reader
    # while the campaign is recording. This feed includes verified root
    # outputs only; copying them publishes their complete reference closures.
    with urllib.request.urlopen(url, timeout=30) as response:
        paths = json.load(response)["paths"]
    if not isinstance(paths, list) or any(
        not isinstance(p, str) or not STORE_PATH.fullmatch(p) or p.endswith(".drv")
        for p in paths
    ):
        raise ValueError("invalid output path in native campaign observations")
    return sorted(set(paths))


def discover(database, campaign):
    # A failed batch can contain successful dependencies. Only positive output
    # evidence qualifies; merely entering a build/check phase does not.
    with contextlib.closing(sqlite3.connect(
        f"file:{database}?mode=ro", uri=True, timeout=10
    )) as db:
        if not db.execute("SELECT 1 FROM campaigns WHERE id=?", (campaign,)).fetchone():
            raise ValueError(f"unknown campaign: {campaign}")
        rows = db.execute("""
            SELECT d.outputs FROM derivations d WHERE d.available=1 AND (
                EXISTS (SELECT 1 FROM candidates c
                        WHERE c.drv=d.drv AND c.campaign=?) OR
                EXISTS (SELECT 1 FROM activities a JOIN attempts t ON t.id=a.attempt
                        WHERE a.drv=d.drv AND t.campaign=?))
            """, (campaign, campaign))
        paths = {p for (outputs,) in rows for p in json.loads(outputs).values() if p}
    if any(not STORE_PATH.fullmatch(p) or p.endswith(".drv") for p in paths):
        raise ValueError("invalid output path in campaign observations")
    return sorted(paths)


UPSTREAM = "https://cache.nixos.org"


def narinfo_exists(cache, path):
    request = urllib.request.Request(
        f"{cache}/{path.removeprefix('/nix/store/').split('-', 1)[0]}.narinfo",
        method="HEAD", headers={"User-Agent": "filnix-publish-cache"})
    try:
        with urllib.request.urlopen(request, timeout=30):
            return True
    except urllib.error.HTTPError as error:
        if error.code == 404:
            return False
        return None
    except (OSError, ValueError):
        # Rate limits, timeouts: unknown, so neither lost nor checked.
        return None


def references(path):
    return subprocess.run(["nix-store", "--query", "--references", path], check=True,
                          text=True, stdout=subprocess.PIPE).stdout.split()


def store_closure(root):
    return subprocess.run(["nix-store", "--query", "--requisites", root], check=True,
                          text=True, stdout=subprocess.PIPE).stdout.split()


def verify(db, config, rotation, closure_paths, now, max_age=7 * 86400,
           current_age=14 * 86400, exists=narinfo_exists, requisites=store_closure):
    """Clear the receipts of roots that Cachix has lost.

    A receipt records only that a push once succeeded; Cachix may evict
    paths later. Each run checks the narinfos of the `rotation` least
    recently checked published roots, and `closure_paths` of the least
    recently checked paths in the closures of the current roots: every extra
    root named in the last current_age seconds, such as main's toolchain,
    staging toolchain, baseline and toplevels, which machines and CI
    substitute. A path missing from Cachix and cache.nixos.org clears the
    receipt of its root, so the next push re-sends the closure. Rotated
    roots published more than max_age ago are only counted: on 2026-11-06
    Cachix had lost nearly all of the 46k older ones, and re-sending them
    would exceed the cache and evict the closures that matter."""
    cache = config.get("url", f"https://{config['cache']}.cachix.org")

    def present(path):
        found = exists(cache, path)
        return found if found is not False else exists(UPSTREAM, path)

    candidates = (r[0] for r in db.execute("""SELECT path FROM outputs
        WHERE published IS NOT NULL ORDER BY checked NULLS FIRST, path"""))
    roots = list(itertools.islice((p for p in candidates if not R2_ONLY.fullmatch(p)),
                                  rotation))
    owners = {}
    with db:
        db.execute("DELETE FROM current_roots WHERE seen<?", (now - current_age,))
    for (root,) in db.execute("SELECT path FROM current_roots ORDER BY path"):
        try:
            for path in requisites(root):
                owners.setdefault(path, root)
        except (OSError, subprocess.SubprocessError) as exc:
            print(json.dumps({"verify": root, "error": str(exc)}), flush=True)
    last = dict(db.execute("SELECT path,checked FROM closure_checks"))
    paths = sorted(owners, key=lambda p: (last.get(p, 0), p))[:closure_paths]
    with ThreadPoolExecutor(16) as pool:
        found = dict(zip(roots + paths, pool.map(present, roots + paths)))
    published = dict(db.execute("SELECT path,published FROM outputs WHERE published IS NOT NULL"))
    gone = [p for p in roots if found[p] is False]
    old = [p for p in gone if now - published[p] > max_age]
    lost = sorted((set(gone) - set(old)) |
                  {owners[p] for p in paths if found[p] is False and owners[p] in published})
    with db:
        # Unknown answers count as checked too, or one path that keeps
        # failing would hold the front of the rotation; it comes round again.
        db.executemany("UPDATE outputs SET checked=? WHERE path=?", [(now, p) for p in roots])
        db.executemany("INSERT OR REPLACE INTO closure_checks VALUES(?,?)",
                       [(p, now) for p in paths])
        db.executemany("UPDATE outputs SET published=NULL WHERE path=?", [(p,) for p in lost])
    print(json.dumps({"verify": len(roots) + len(paths),
                      "missing": sum(found[p] is False for p in roots + paths),
                      "unknown": sum(found[p] is None for p in roots + paths),
                      "old_roots_lost": len(old), "republish": lost[:20]}), flush=True)
    return lost


def s3(config, *args):
    """Run an R2 S3 API call with the aws CLI and the systemd credential."""
    credentials = Path(os.environ["CREDENTIALS_DIRECTORY"]) / "r2-credentials"
    out = subprocess.run(["aws", "--endpoint-url", config["endpoint"], "--region", "auto",
                          "--output", "json", "s3api", *args], check=True, text=True,
                         stdout=subprocess.PIPE,
                         env=dict(os.environ, AWS_SHARED_CREDENTIALS_FILE=str(credentials))).stdout
    return json.loads(out) if out.strip() else None


def fetch_narinfo(config, digest, now):
    """Return a narinfo from the public R2 cache, or None if it has none.

    The query string keeps Cloudflare's edge from answering with a 404 it
    cached before the upload."""
    request = urllib.request.Request(f"{config.get('url', 'https://cache.filnix.org')}/{digest}.narinfo?prune={int(now)}",
                                     headers={"User-Agent": "filnix-publish-cache"})
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            return response.read().decode()
    except urllib.error.HTTPError as error:
        if error.code == 404:
            return None
        raise


def recent_roots(db, now, keep_named, keep_published):
    roots = {p for (p,) in db.execute("SELECT path FROM current_roots WHERE seen>=?",
                                      (now - keep_named,))}
    roots |= {p for (p,) in db.execute("SELECT path FROM outputs WHERE published>=?",
                                       (now - keep_published,))}
    return roots


def cache_closure(roots, fetch):
    keep, nars, missing = set(), set(), set()
    required = set()
    frontier = {Path(p).name[:32] for p in roots}
    while frontier:
        with ThreadPoolExecutor(16) as pool:
            infos = dict(zip(frontier, pool.map(fetch, frontier)))
        frontier = set()
        for digest, info in infos.items():
            if info is None:
                missing.add(digest)
                continue
            keep.add(digest)
            fields = dict(line.split(':', 1) for line in info.splitlines() if ':' in line)
            url = fields.get('URL', '').strip()
            if not re.fullmatch(r'nar/[\w.-]+\.nar(?:\.\w+)?', url) or 'References' not in fields:
                raise RuntimeError(f"invalid narinfo {digest}; not pruning")
            nars.add(url)
            for ref in fields['References'].split():
                if not STORE_PATH.fullmatch('/nix/store/' + ref):
                    raise RuntimeError(f"invalid reference in {digest}; not pruning")
                frontier.add(ref[:32])
        # A missing root can also be a dependency, even in the same batch.
        required |= frontier
        if missing & required:
            raise RuntimeError("cache lacks a referenced narinfo; not pruning")
        frontier -= keep
    return keep, nars


def prune(db, config, now, keep_named=3 * 86400, keep_published=86400,
          fetch=fetch_narinfo, call=s3):
    """R2 retains receipts. Only --republish-root brings back a pruned image."""
    roots = recent_roots(db, now, keep_named, keep_published)
    keep, nars = cache_closure(roots, lambda d: fetch(config, d, now))
    # A named image may not yet be visible through the public endpoint.
    keep.update(Path(p).name[:32] for p in roots)
    keys = call(config, "list-objects-v2", "--bucket", config["bucket"],
                "--query", "Contents[].Key") or []
    doomed = [k for k in keys if (k.endswith(".narinfo") and k.removesuffix(".narinfo") not in keep)
              or (k.startswith("nar/") and k not in nars)]
    for i in range(0, len(doomed), 1000):
        call(config, "delete-objects", "--bucket", config["bucket"], "--delete",
             json.dumps({"Objects": [{"Key": k} for k in doomed[i:i + 1000]], "Quiet": True}))
    print(json.dumps({"prune_roots": len(roots), "kept_paths": len(keep),
                      "deleted": len(doomed)}), flush=True)
    return doomed


LOCAL_RETENTION = 30 * 86400


def prune_local(db, directory, main, now, dry_run):
    """Keep main's rooted outputs and 30 days of explicit requests and uploads."""
    roots = recent_roots(db, now, LOCAL_RETENTION, LOCAL_RETENTION) | main
    nar = directory / 'nar'
    if nar.is_symlink() or not nar.is_dir():
        raise RuntimeError('invalid local nar directory; not pruning')

    def fetch(digest):
        try:
            return (directory / (digest + '.narinfo')).read_text()
        except FileNotFoundError:
            return None  # main can name outputs never copied here

    keep, nars = cache_closure(roots, fetch)
    if not keep or any(not (directory / key).is_file() for key in nars):
        raise RuntimeError('empty or incomplete local closure; not pruning')
    doomed = [p for p in directory.glob('*.narinfo') if p.stem not in keep and p.is_file()]
    infos = len(doomed)
    doomed.extend(p for p in nar.iterdir() if 'nar/' + p.name not in nars and p.is_file())
    expired = [(p,) for (p,) in db.execute('SELECT path FROM outputs WHERE published IS NOT NULL')
               if Path(p).name[:32] not in keep]
    if any(p in roots for (p,) in expired):
        raise RuntimeError('local cache lacks a published root; not pruning')
    summary = dict(prune_roots=sum(Path(p).name[:32] in keep for p in roots),
                   kept_paths=len(keep), narinfos=infos, files=len(doomed),
                   bytes=sum(p.stat().st_size for p in doomed), expired=len(expired), dry_run=dry_run)
    if not dry_run:
        # Forget receipts before unlinking, so interruption cannot leave false
        # successes. The cumulative campaign feed must not resurrect old builds.
        with db:
            db.execute('CREATE TABLE IF NOT EXISTS pruned (path TEXT PRIMARY KEY)')
            db.executemany('INSERT OR IGNORE INTO pruned VALUES(?)', expired)
            db.executemany('DELETE FROM outputs WHERE path=?', expired)
            db.executemany('INSERT OR REPLACE INTO current_roots VALUES(?,?)',
                           [(p, now) for p in main])
        for p in doomed:  # withdraw narinfos before removing their payloads
            p.unlink()
    print(json.dumps(summary), flush=True)
    return doomed


def connect(path):
    db = sqlite3.connect(path, timeout=10)
    db.row_factory = sqlite3.Row
    db.executescript("""
        PRAGMA journal_mode=WAL;
        PRAGMA synchronous=FULL;
        CREATE TABLE IF NOT EXISTS destination (identity TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS outputs (
            path TEXT PRIMARY KEY, discovered REAL NOT NULL,
            published REAL, attempts INTEGER NOT NULL DEFAULT 0,
            retry_after REAL NOT NULL DEFAULT 0, error TEXT);
        -- Keyed by store path: filcc and filcc-staging share a name.
        CREATE TABLE IF NOT EXISTS current_roots (path TEXT PRIMARY KEY, seen REAL NOT NULL);
        DROP TABLE IF EXISTS current;
        CREATE TABLE IF NOT EXISTS closure_checks (path TEXT PRIMARY KEY, checked REAL);
        CREATE TABLE IF NOT EXISTS pruned (path TEXT PRIMARY KEY);
    """)
    if "checked" not in {r[1] for r in db.execute("PRAGMA table_info(outputs)")}:
        db.execute("ALTER TABLE outputs ADD COLUMN checked REAL")
    return db


def enqueue(db, paths, now, explicit=()):
    with db:
        db.executemany('DELETE FROM pruned WHERE path=?', [(p,) for p in explicit])
        db.executemany("""INSERT OR IGNORE INTO outputs(path,discovered)
                          SELECT ?1,?2 WHERE NOT EXISTS (SELECT 1 FROM pruned WHERE path=?1)""",
                       [(p, now) for p in paths])


def record(db, paths, error, now):
    with db:
        for path in paths:
            if error is None:
                db.execute("""UPDATE outputs SET published=?,attempts=attempts+1,
                              error=NULL,retry_after=0 WHERE path=?""", (now, path))
            else:
                attempts = db.execute("SELECT attempts FROM outputs WHERE path=?",
                                      (path,)).fetchone()[0]
                delay = min(3600, 60 * 2 ** min(attempts, 6))
                db.execute("""UPDATE outputs SET attempts=attempts+1,error=?,
                              retry_after=? WHERE path=?""", (error, now + delay, path))


def report(db):
    result = dict(db.execute("""SELECT count(*) AS discovered,
        count(published) AS published,
        count(*)-count(published) AS pending,
        coalesce(sum(CASE WHEN error IS NOT NULL THEN 1 ELSE 0 END),0) AS retrying
        FROM outputs""").fetchone())
    result["errors"] = [dict(r) for r in db.execute("""SELECT path,attempts,error,retry_after
        FROM outputs WHERE error IS NOT NULL ORDER BY retry_after LIMIT 5""")]
    return result


def command(config, target):
    if target == "local":
        # Nix copies the complete reference closure and signs each narinfo.
        destination = Path(config["directory"]).as_uri()
        destination += ("?compression=zstd&compression-level=3"
                        "&parallel-compression=true&secret-key=" + config["secret_key"])
        return ["nix", "copy", "--stdin", "--to", destination]
    if target == "r2":
        # Nix copies the closure too, since a binary cache refuses a path
        # whose references it lacks; only the images have more than one
        # path. Nix signs each narinfo; the bucket-scoped S3 key is a
        # systemd credential.
        credentials = Path(os.environ["CREDENTIALS_DIRECTORY"]) / "r2-credentials"
        destination = (f"s3://{config['bucket']}?endpoint={config['endpoint']}&region=auto"
                       "&compression=zstd&multipart-upload=true&secret-key=" + config["secret_key"])
        return ["env", f"AWS_SHARED_CREDENTIALS_FILE={credentials}",
                "nix", "copy", "--stdin", "--to", destination]
    return ["cachix", "--config", str(Path(os.environ["CREDENTIALS_DIRECTORY"]) / "cachix.dhall"),
            "push", "--jobs", "4", "--num-concurrent-chunks", "2", config["cache"]]


def publish(db, config, target, count, run=subprocess.run):
    now = time.time()
    rows = db.execute("""SELECT path,attempts FROM outputs
        WHERE published IS NULL AND retry_after<=?
        ORDER BY attempts,discovered,path LIMIT ?""", (now, count)).fetchall()
    # Retry failed batches one root at a time so a missing path cannot keep
    # otherwise publishable neighbors permanently behind it.
    paths = [r["path"] for r in (rows[:1] if rows and rows[0]["attempts"] else rows)]
    if not paths:
        return False
    try:
        if target == "local":
            directory = Path(config["directory"])
            directory.mkdir(parents=True, exist_ok=True)
            if shutil.disk_usage(directory).free < config.get("min_free_bytes", 100 * 1024**3):
                raise RuntimeError("local cache paused: less than reserved free disk space")
        # A timeout/termination never records success. Copies are idempotent,
        # including when killed after upload but before committing the receipt.
        run(command(config, target), input="\n".join(paths) + "\n", text=True,
            check=True, timeout=config.get("timeout", 1800))
    except (OSError, RuntimeError, subprocess.SubprocessError) as exc:
        record(db, paths, str(exc), time.time())
        print(json.dumps({"target": target, "failed_roots": len(paths), "error": str(exc)}), flush=True)
    else:
        record(db, paths, None, time.time())
        print(json.dumps({"target": target, "published_roots": len(paths)}), flush=True)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=["local", "r2", "cachix"])
    parser.add_argument("--config", default="/etc/filnix-cache/config.json")
    parser.add_argument("--status", action="store_true")
    parser.add_argument("--batch-size", type=int, default=64)
    parser.add_argument("--batches", type=int, default=8)
    # Campaign outputs never reference the compiler at run time, so their
    # closures omit it. The deployed application names the toolchain here.
    parser.add_argument("--extra-root", action="append", default=[],
                        help="store path to publish in addition to campaign outputs; "
                        "the newest one of each name has its closure verified in Cachix")
    parser.add_argument("--republish-root", action="append", default=[],
                        help="enqueue a confirmed missing root/closure again, clearing only "
                        "that root's receipt and retry delay in this destination")
    parser.add_argument("--verify-roots", type=int, default=50,
                        help="published roots whose Cachix narinfo each run checks")
    parser.add_argument("--verify-paths", type=int, default=800,
                        help="paths of the extra roots' closures each run checks")
    parser.add_argument("--prune", action="store_true",
                        help="prune local instead of publishing, or R2 after publishing")
    parser.add_argument("--dry-run", action="store_true", help="preview local --prune")
    args = parser.parse_args()
    if args.batch_size < 1 or args.batches < 1:
        parser.error("batch sizes must be positive")
    args.extra_root += args.republish_root
    for root in args.extra_root:
        if not STORE_PATH.fullmatch(root) or root.endswith(".drv"):
            parser.error(f"invalid extra root: {root}")
    if args.target == "cachix" and any(R2_ONLY.fullmatch(p) for p in args.republish_root):
        parser.error("disk images and container tarballs cannot be republished to Cachix")
    if args.prune and args.target == "cachix":
        parser.error("--prune is for local or r2")
    local_prune = args.target == 'local' and args.prune
    if args.dry_run and not local_prune:
        parser.error("--dry-run requires local --prune")
    if local_prune and (args.republish_root or args.status):
        parser.error("local --prune cannot republish or show status")
    if args.target == "r2" and not all(R2_ONLY.fullmatch(p) for p in args.republish_root):
        parser.error("only disk images and container tarballs are republished to R2")
    config = json.loads(Path(args.config).read_text())
    state = Path(config["state"])
    if args.status:
        with contextlib.closing(sqlite3.connect(
            f"file:{state / (args.target + '.sqlite')}?mode=ro", uri=True
        )) as db:
            db.row_factory = sqlite3.Row
            print(json.dumps({"target": args.target, **report(db)}), flush=True)
        return
    if not local_prune:
        state.mkdir(parents=True, exist_ok=True)
    with (state / f"{args.target}.lock").open('r' if local_prune else 'a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX if local_prune else fcntl.LOCK_EX | fcntl.LOCK_NB)
        database = state / f"{args.target}.sqlite"
        mode = 'ro' if args.dry_run else 'rw'
        with contextlib.closing(sqlite3.connect(f'file:{database}?mode={mode}', uri=True)
                                if local_prune else connect(database)) as db:
            identity = json.dumps(config[args.target], sort_keys=True)
            previous = db.execute("SELECT identity FROM destination").fetchone()
            if (previous and previous[0] != identity) or (local_prune and not previous):
                raise ValueError("cache destination changed; use a fresh publisher state directory")
            if local_prune:
                # watch-main-cache.py roots the available outputs of main here.
                main = {os.readlink(p) for p in (state / 'main-roots').glob('*/out*')}
                prune_local(db, Path(config['local']['directory']), main | set(args.extra_root),
                            time.time(), args.dry_run)
                return
            if not previous:
                with db:
                    db.execute("INSERT INTO destination VALUES(?)", (identity,))
            paths = (discover_native(config["native_outputs_url"])
                     if "native_outputs_url" in config else
                     discover(Path(config["experiment"]) / "experiment.sqlite", config["campaign"]))
            paths = set(paths) | set(args.extra_root)
            if args.target == "r2":
                # The feed keeps artifacts this host has since collected.
                paths = {p for p in paths if R2_ONLY.fullmatch(p) and os.path.exists(p)}
            if args.target == "cachix":
                skipped = {p for p in paths if R2_ONLY.fullmatch(p)}
                paths -= skipped
                for p in skipped:
                    try:
                        paths |= set(references(p)) - {p}
                    except (OSError, subprocess.SubprocessError) as exc:
                        print(json.dumps({"references": p, "error": str(exc)}), flush=True)
                with db:
                    db.executemany("DELETE FROM outputs WHERE path=? AND published IS NULL",
                                   [(p,) for p in skipped])
            enqueue(db, sorted(paths), time.time(), args.extra_root)
            with db:
                db.executemany("""UPDATE outputs SET published=NULL, attempts=0,
                    retry_after=0, error=NULL WHERE path=?""",
                               [(p,) for p in args.republish_root])
                # Every extra root is current until it goes unnamed for
                # a while: Cachix verifies its closure, and R2 keeps it.
                db.executemany("INSERT OR REPLACE INTO current_roots VALUES(?,?)",
                               [(p, time.time()) for p in args.extra_root
                                if args.target == 'local' or bool(R2_ONLY.fullmatch(p)) == (args.target == "r2")])
            if args.target == "cachix":
                verify(db, config["cachix"], args.verify_roots, args.verify_paths, time.time())
            for _ in range(args.batches):
                if not publish(db, config[args.target], args.target, args.batch_size):
                    break
            if args.prune:
                prune(db, config["r2"], time.time())
            print(json.dumps({"target": args.target, **report(db)}), flush=True)


if __name__ == "__main__":
    main()

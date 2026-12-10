#!/usr/bin/env python3
"""Keep everything main advertises in the public caches.

The publisher verifies only the roots it is told are current, and
scripts/ship names only the outputs it found missing when it pushed. This
names all of them. It evaluates the outputs listed in scripts/ci-outputs.txt
at the head of main, using that revision's own ci-cache-check, and hands
them to the publisher. Every output this host has becomes a current Cachix
root, so each publisher run checks its closure for evictions, and main's
disk images and container tarballs are the roots R2 keeps when this run
prunes it. An output whose closure is missing now is republished to the
cache that should hold it: Cachix, or R2 for the images and tarballs.
Each output this host has is also a GC root here until main stops naming
it, because Cachix evicts paths and only a local copy can put them back.
Nothing is built. An advertised output this host does not have is reported, and the
run fails, until the campaign builds it.

    watch-main-cache.py PUBLISHER [--flake github:mbrock/filnix/main]
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time

ROOTS = "/var/lib/filnix-cache/main-roots"

R2_ONLY = re.compile(r"/nix/store/[0-9a-z]{32}-filnix-(nixos-image|nixos-ami|[a-z0-9_-]+\.tar\.gz)\Z")


def nix(*args):
    return subprocess.run(["nix", "--extra-experimental-features", "nix-command flakes", *args],
                          check=True, text=True, stdout=subprocess.PIPE).stdout


def plan(report, exists=os.path.exists):
    """Split ci-cache-check's JSON report into publisher arguments."""
    current, images, cachix, r2, unavailable = set(), set(), set(), set(), set()
    for row in report:
        for output in row["outputs"]:
            path = output["path"]
            if R2_ONLY.fullmatch(path):
                images.add(path)
            if not exists(path):
                if output["missing"]:
                    unavailable.add(path)
                continue
            if not R2_ONLY.fullmatch(path):
                current.add(path)
            if output["missing"]:
                (r2 if R2_ONLY.fullmatch(path) else cachix).add(path)
    return sorted(current), sorted(images), sorted(cachix), sorted(r2), sorted(unavailable)


def keep(rev, paths, roots=ROOTS):
    """Root main's outputs on this host, and drop the roots of older revisions.

    An indirect root names the link's location, so each revision gets its own
    directory rather than a renamed one."""
    directory = os.path.join(roots, rev)
    os.makedirs(directory, exist_ok=True)
    if paths:
        subprocess.run(["nix-store", "--realise", "--add-root", os.path.join(directory, "out"),
                        *paths], check=True, stdout=subprocess.DEVNULL)
    for name in os.listdir(roots):
        if name != rev:
            shutil.rmtree(os.path.join(roots, name))


def publish(publisher, target, *arguments):
    # The publisher's own timer may hold its lock; queued roots are durable.
    for _ in range(40):
        if subprocess.run([publisher, target, "--batches", "32", *arguments]).returncode == 0:
            return
        time.sleep(15)
    raise SystemExit(f"could not queue roots for {target}")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("publisher")
    parser.add_argument("--flake", default="github:mbrock/filnix/main")
    args = parser.parse_args()
    source = json.loads(nix("flake", "prefetch", "--refresh", "--json", args.flake))
    rev = source["locked"]["rev"]
    flake = f"github:mbrock/filnix/{rev}"
    check = os.path.join(source["storePath"], "scripts/ci-cache-check.py")
    result = subprocess.run([sys.executable, check, "--flake", flake, "--json"],
                            text=True, stdout=subprocess.PIPE)
    if result.returncode not in (0, 1):
        raise SystemExit(f"ci-cache-check failed with {result.returncode}")
    current, images, cachix, r2, unavailable = plan(json.loads(result.stdout))
    flags = lambda flag, paths: [a for p in paths for a in (flag, p)]
    print(json.dumps({"rev": rev, "current": len(current),
                      "republish_cachix": cachix, "republish_r2": r2,
                      "unavailable": unavailable}), flush=True)
    keep(rev, sorted(set(current) | {p for p in images if os.path.exists(p)}))
    # Pruning keeps what main names in the same run.
    publish(args.publisher, "r2", "--prune", *flags("--extra-root", images),
            *flags("--republish-root", r2))
    publish(args.publisher, "cachix", *flags("--extra-root", sorted(set(current) - set(cachix))),
            *flags("--republish-root", cachix))
    if unavailable:
        raise SystemExit("main advertises outputs this host has not built: " + " ".join(unavailable))


if __name__ == "__main__":
    main()

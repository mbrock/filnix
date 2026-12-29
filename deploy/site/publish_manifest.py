#!/usr/bin/env python3
"""Publish a complete site to R2 as content-addressed blobs + release manifest.

Stores unique file bodies under blobs/<sha256>, writes a single immutable
releases/<sha>/manifest.json mapping canonical paths to [sha256, size, type],
verifies every referenced blob and the manifest, and atomically replaces
current.json. Only blobs absent from R2 are uploaded.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from datetime import datetime, timezone
import hashlib
import json
import mimetypes
import os
from pathlib import Path
import subprocess
from time import monotonic

WORKERS = 32


CONTENT_TYPES = {
    ".html": "text/html; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".js": "text/javascript; charset=utf-8",
    ".mjs": "text/javascript; charset=utf-8",
    ".json": "application/json; charset=utf-8",
    ".xml": "application/xml; charset=utf-8",
    ".txt": "text/plain; charset=utf-8",
    ".md": "text/markdown; charset=utf-8",
    ".svg": "image/svg+xml",
    ".png": "image/png",
    ".jpg": "image/jpeg",
    ".jpeg": "image/jpeg",
    ".webp": "image/webp",
    ".ico": "image/x-icon",
    ".woff2": "font/woff2",
    ".wasm": "application/wasm",
    ".pdf": "application/pdf",
    ".v": "text/plain; charset=utf-8",
    ".pl": "text/plain; charset=utf-8",
    ".nix": "text/plain; charset=utf-8",
    ".c": "text/plain; charset=utf-8",
    ".h": "text/plain; charset=utf-8",
    ".tsv": "text/tab-separated-values; charset=utf-8",
}


def content_type_for(path: Path) -> str:
    ext = path.suffix.lower()
    if ext in CONTENT_TYPES:
        return CONTENT_TYPES[ext]
    guessed, _ = mimetypes.guess_type(path.name)
    if guessed:
        if guessed.startswith("text/") and "charset=" not in guessed:
            return f"{guessed}; charset=utf-8"
        return guessed
    return "application/octet-stream"


def sha256_file(path: Path) -> tuple[str, int]:
    h = hashlib.sha256()
    size = 0
    with path.open("rb") as fh:
        while chunk := fh.read(1 << 20):
            h.update(chunk)
            size += len(chunk)
    return h.hexdigest(), size


def object_size(s3, bucket, key):
    try:
        return s3.head_object(Bucket=bucket, Key=key)["ContentLength"]
    except s3.exceptions.ClientError as exc:
        if exc.response["ResponseMetadata"]["HTTPStatusCode"] != 404:
            raise
        return None


def scan_site(site: Path) -> tuple[dict[str, list], dict[str, tuple[Path, int]]]:
    """Return (manifest_files, unique_blobs[sha256 -> (path, size)])."""
    files: dict[str, list] = {}
    blobs: dict[str, tuple[Path, int]] = {}
    for p in sorted(site.rglob("*")):
        if not p.is_file():
            continue
        rel = "/" + p.relative_to(site).as_posix()
        digest, size = sha256_file(p)
        files[rel] = [digest, size, content_type_for(p)]
        blobs.setdefault(digest, (p, size))
    return files, blobs


def publish(site: Path, sha: str, bucket: str, s3,
            skip_live_check: bool = False) -> bool:
    if not (len(sha) == 40 and all(c in "0123456789abcdef" for c in sha)):
        raise SystemExit(f"Invalid commit SHA: {sha}")
    commit_file = site / "commit.txt"
    if not commit_file.is_file() or commit_file.read_text().strip() != sha:
        raise SystemExit("Site commit.txt does not match release SHA; not publishing")

    # Never replace a newer or identical live release.
    if not skip_live_check and object_size(s3, bucket, "current.json") is not None:
        live = json.load(s3.get_object(Bucket=bucket, Key="current.json")["Body"])["sha"]
        if not (len(live) == 40 and all(c in "0123456789abcdef" for c in live)):
            raise SystemExit("Invalid live SHA in current.json")
        repo = os.environ["GITHUB_REPOSITORY"]
        status = subprocess.run(
            ["gh", "api", f"repos/{repo}/compare/{live}...{sha}", "--jq", ".status"],
            check=True, capture_output=True, text=True,
        ).stdout.strip()
        if status in ("behind", "identical"):
            print(f"Keeping newer or identical live release {live}")
            return False

    files, blobs = scan_site(site)
    total_bytes = sum(entry[1] for entry in files.values())
    unique_bytes = sum(sz for _, sz in blobs.values())
    print(f"This release: {len(files)} paths ({total_bytes:,} bytes), "
          f"{len(blobs)} unique blobs ({unique_bytes:,} bytes)", flush=True)

    # Retention shares the promotion lock, so a verified blob cannot disappear
    # while we upload its neighbours. Never enumerate historical releases.
    def ensure_blob(digest):
        path, size = blobs[digest]
        key = f"blobs/{digest}"
        if object_size(s3, bucket, key) == size:
            return False
        with path.open("rb") as body:
            s3.put_object(Bucket=bucket, Key=key, Body=body, ContentLength=size)
        if object_size(s3, bucket, key) != size:
            raise SystemExit(f"Missing or mismatched blob {key}; not promoting")
        return True

    start = monotonic()
    with ThreadPoolExecutor(max_workers=WORKERS) as pool:
        uploaded = [h for h, changed in zip(blobs, pool.map(ensure_blob, blobs)) if changed]
    upload_bytes = sum(blobs[h][1] for h in uploaded)
    print(f"Delta upload: {len(uploaded)} new blobs ({upload_bytes:,} bytes), "
          f"{len(blobs) - len(uploaded)} reused from R2", flush=True)
    print(f"Verified {len(blobs)} blobs in R2 in {monotonic() - start:.1f}s", flush=True)

    manifest = {
        "version": 1,
        "sha": sha,
        "created": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "files": files,
    }
    manifest_key = f"releases/{sha}/manifest.json"
    data = json.dumps(manifest, separators=(",", ":")).encode()
    s3.put_object(Bucket=bucket, Key=manifest_key, Body=data, ContentType="application/json")
    if s3.get_object(Bucket=bucket, Key=manifest_key)["Body"].read() != data:
        raise SystemExit("Uploaded manifest verification failed; not promoting")
    s3.put_object(Bucket=bucket, Key="current.json", Body=(json.dumps({"sha": sha}) + "\n").encode(),
                  ContentType="application/json", CacheControl="no-store")
    print(f"Promoted manifest release {sha} ({len(data):,} byte manifest)")
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", type=Path)
    parser.add_argument("sha")
    parser.add_argument("--bucket", default="filnix-site")
    parser.add_argument("--endpoint-url", required=True)
    parser.add_argument("--skip-live-check", action="store_true")
    args = parser.parse_args()
    from botocore.config import Config
    from botocore.session import get_session

    config = Config(max_pool_connections=WORKERS, request_checksum_calculation="when_required",
                    retries={"mode": "standard", "total_max_attempts": 5})
    with closing(get_session().create_client("s3", endpoint_url=args.endpoint_url, config=config)) as s3:
        promoted = publish(args.site, args.sha, args.bucket, s3, args.skip_live_check)
    gh_out = os.environ.get("GITHUB_OUTPUT")
    if gh_out:
        with open(gh_out, "a", encoding="utf-8") as fh:
            fh.write(f"promoted={'true' if promoted else 'false'}\n")
    if promoted:
        summary = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with open(summary, "a", encoding="utf-8") as fh:
                fh.write(f"Published https://filnix.org/ (release {args.sha})\n")
        print(f"@@site-live {datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')} {args.sha}")


if __name__ == "__main__":
    main()

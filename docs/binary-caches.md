# Publishing campaign builds

The campaign publishes successful outputs to two public caches:

- **Cachix:** `https://filc.cachix.org`, with standard dependencies also available
  from `https://cache.nixos.org`. Run `cachix use filc` to configure a client.
- **R2:** `https://cache.filnix.org`, a signed Nix binary cache in the
  Cloudflare R2 bucket `filnix-cache`, served by R2's custom domain. It holds
  only the disk images and container tarballs, each with its closure.

The R2 cache's public key is:

```text
cache.filnix.org-1:kNu33mt/bFhv8y8r/3bby7u6RhqRl0m2lQZwYZnGel4=
```

To use it, add these settings to a client's `nix.conf`:

```ini
extra-substituters = https://cache.filnix.org
extra-trusted-public-keys = cache.filnix.org-1:kNu33mt/bFhv8y8r/3bby7u6RhqRl0m2lQZwYZnGel4=
```

The publisher keeps a signed file cache under `/var/www/filnix-cache` on swa.
Caddy is inactive, so it does not serve `https://nix.swa.sh/cache/` today.
CI and releases use the public caches above.

Each day `filnix-cache-prune.timer` keeps the closures of main's outputs
present here and of roots named or published in the last 30 days. This
leaves a month for retries and older checkouts. The campaign feed includes
past builds, so the publisher remembers which roots it retired separately
from successful uploads. Use `--extra-root` to request one again.
Run `sudo -u filnix-cache /opt/filnix-cache/bin/filnix-publish-cache local --prune --dry-run`
to preview the next deletion. A missing dependency stops the prune.

Cache presence establishes output
availability; it does not establish tests passed or comprehensive POSIX
cancellation support. Source revisions, compiler choices, profiles, and test
evidence remain in the campaign records.

Disk images and container tarballs (`scripts/r2-cache-outputs.txt`: the
NixOS qcow2 and AMI image, the `*-docker` archives) go to the R2 cache
instead of Cachix. No machine substitutes them, and at gigabytes each they
evicted the toolchain and the NixOS closures from Cachix's free plan on
2026-11-06. Their dependencies, the toplevels and packages, still go to
Cachix as well. Release and CI workflows add `https://cache.filnix.org` as a
substituter for them, and `scripts/ci-cache-check.py` looks for those
outputs there.

## Site generated artifacts

The site workflow publishes `site.rocqPages` and `site.prologPages` to
`filc.cachix.org` from trusted `main` builds, using a cache-scoped write
credential. Other branches can read the public cache without that
credential. Consumers request the exact Nix output paths, not a mutable
bundle of the latest generated pages.

Unrelated site Markdown edits preserve these outputs. Rocq and Prolog
sources, the concept text and the renderers invalidate them. A cache miss,
including eviction, redraws the required version (under a minute) rather
than silently displaying stale pages. These outputs are not an
additional toolchain pre-push gate.

The Prolog pages also survive edits to unrelated `docs/`, `pages/` and Nix
files. They still depend on Prolog sources, renderer modules/assets,
concepts and Rocq cross-file indexes. The nanofil documents remain inputs:
the renderer draws six of them, reads saved guide outputs, and checks links
to the others. Changing those inputs invalidates the exact cached pages.

## Automatic publication

A receipt records only that a push once succeeded, and Cachix evicts paths
later (in November 2026 it had lost nearly every root older than a week).
So each Cachix run also checks narinfos. It checks the 50 least recently
checked published roots, and the 800 least recently checked paths of the
closures of the current roots. A root is current while something has named
it with `--extra-root` in the last two weeks; current roots are tracked by
store path, so the toolchain and the staging toolchain, which share a name,
are both watched. A path that
neither Cachix nor cache.nixos.org has clears the receipt of its root, and
the normal queue pushes its closure again. Lost roots published more than a
week ago are only counted (`old_roots_lost`): re-sending all of them would
not fit the cache.

`filnix-cache-main.timer` names the current roots. Every half hour it
evaluates the outputs in `scripts/ci-outputs.txt` at the head of main, with
that revision's `scripts/ci-cache-check.py`, and passes every output swa has
to the Cachix publisher as an extra root. An output whose closure is missing
from its cache now is republished, to R2 for the disk images and container
tarballs and to Cachix for everything else. It builds nothing: an advertised
output swa does not have fails the unit until the campaign builds it.

The same run prunes R2. It keeps every image or tarball that main named in
the last three days, which covers main and its recent revisions, and every
one uploaded in the last day, which covers outputs published ahead of a
push. It keeps each kept root's whole closure by walking narinfo
references, and deletes every other narinfo and NAR in the bucket. If a
kept closure is incomplete in the bucket, the prune deletes nothing. A
pruned output keeps its receipt, so the publisher does not upload it again
unless main advertises it once more and the watcher republishes it.

`filnix-cache@local.timer`, `filnix-cache@r2.timer` and `filnix-cache@cachix.timer`
independently run the publisher, initially on activation and again one minute after each run finishes.
Each run discovers outputs from the configured campaign and submits at most
eight batches of 64 roots. Pending backfill continues on subsequent runs.

The canonical native campaign is selected with
`"native_outputs_url": "http://127.0.0.1:8778/api/outputs"` in
`/etc/filnix-cache/config.json`. The publisher queries the single database owner
over HTTP rather than opening the live DuckDB file. This feed includes only
verified outputs of complete successful root requests, with their full reference
closures copied by Nix/Cachix. It does not independently discover successful
dependencies of failed roots. Destination receipts, credentials, signing keys,
retry behavior, and timers are shared with the previous publisher deployment.

Legacy SQLite discovery reads the campaign database without writing it. It includes realized
selected packages and realized dependencies actually observed in that campaign,
including successful dependencies from a batch with errors. Merely starting a
build or entering a check phase does not qualify an output. Aliases and repeated
observations are deduplicated by store path. Each upload includes the root's
reference closure, following the ordinary
[Cachix closure workflow](https://docs.cachix.org/pushing).

The deployed application also publishes the `filcc` toolchain of the revision
it was built from. Campaign outputs reference the Fil-C runtime libraries but
not the compiler, so their closures alone would leave `filc0` and the compiler
wrappers out of the caches. Redeploy the publisher after a compiler update.

This covers subsequent builds recorded by this campaign automatically. It does
not watch the entire host store or automatically publish unrelated ad hoc
builds. The existing `push-baseline` and `push-pkg` commands remain available
for explicit Cachix publication outside the campaign.

For either cache, `filnix-publish-cache TARGET --extra-root /nix/store/OUTPUT`
explicitly adds an ad hoc output to the same durable queue. Run it with the
publisher's service identity; Cachix also needs its systemd-loaded credential.
For a root whose closure is confirmed missing now, use `--republish-root`
instead: it clears only that destination's receipt and retry delay for the
named root and queues its closure again. Ordinary `--extra-root` preserves
receipts. `scripts/ship` uses targeted retries for consumer-cache misses;
it does not clear unrelated receipts or audit independent R2 or local-cache losses.
Install an updated publisher package on swa before using this option;
shipping detects an older publisher and stops rather than pushing uncached.

Each target keeps its own durable SQLite receipts under `/var/lib/filnix-cache`.
Only a successful upload records publication. Upload failures and timeouts
retain the work with exponential retry delays, capped at one hour. Failed
batches retry one root at a time so an unavailable path cannot permanently hold
up its neighbors. A crash between upload and receipt commit safely repeats the
idempotent copy. Destination configuration changes require a fresh receipt
state directory rather than silently reusing receipts for another cache.

The publisher runs as `filnix-cache`, with read access to campaign observations.
Cachix credentials are loaded by systemd only for the Cachix unit. The signing
key stays in the publisher's private state directory. Neither secret is in Git,
the Nix store, or the public cache directory.

Each service has a two-CPU quota, a 4 GiB memory limit, and lower CPU/I/O priority.
Local publication checks a 100 GiB free-space reserve before each batch. Cache
uploads have no role in build success, test evidence, or scheduling. Keeping
network operations outside the build loop follows the
[Nix post-build hook guidance](https://nix.dev/guides/recipes/post-build-hook.html).
No change to the Nix daemon or shared compiler derivations is necessary.

## Continuous integration

There are two readiness levels:

- **Foundation / push gate:** `scripts/ship-outputs.txt` lists `filcc`,
  `filcc-staging` (nanofil, its checks and the site's playground need it) and
  `baseline`, with the site's `site-swipl`. The baseline retains every output of the curated packages in
  `shells/baseline.nix`, including Bash, Perl, Python, build tools, shared
  libraries and development headers. Publishing the complete closures means
  a toolchain update does not make ordinary consumers rebuild LLVM or these
  foundational packages.
- **Distribution / campaign:** `scripts/ci-outputs.txt` retains the wider
  PHP, BIND, staging, tarball and image output list. This is not a push gate.
  The campaign builds these first, followed by the broader port set.

Two things publish them:

- `scripts/ship`, which agents and people use to push to `main`. On swa it
  checks the candidate revision first, builds only attributes with incomplete
  closures, queues only their missing outputs with both publishers, waits for
  consumer-cache availability, and then pushes. Cachix gets targeted retries
  for those roots even if an old success receipt exists; the local publisher
  gets ordinary idempotent submissions. A complete cache hit needs no build
  or publisher access. Hosts with SSH/sudo access may publish through swa;
  other hosts stop on a miss rather than silently pushing without publication.
- Campaign manifests (`experiments/campaign-next/world.nix`), which start with
  the wider distribution list ahead of the package roots. See the
  [operations workflow](port-campaign-operations.md).

`scripts/ci-outputs.txt` also includes the release and staging `aarch64-linux`
toolchains. The x86 campaign only admits x86 roots; build ARM64 roots on Squire
and copy their complete closures to swa for publication with `--extra-root` to
both targets. Calling `scripts/ci-cache-check.py` without attributes (as
required by the release workflow) checks ARM64 closure availability from an x86
runner without executing ARM64 binaries.

swa's `/etc/nix/machines` also routes `aarch64-linux` builds to Squire
(`89.58.38.197`), with one concurrent derivation and the `big-parallel`,
`benchmark` and `nixos-test` features. The daemon uses
`/root/.ssh/squire_builder`; its public key on Squire is restricted to
`nix-daemon --stdio`. ARM64 is excluded from swa's local `extra-platforms`
so these builds use the native remote builder. Existing x86 builders remain
configured. For large compiler builds, use `--cores 10` to leave headroom.

GitHub Actions never compiles Fil-C. `.github/workflows/cache.yml` runs on
pushes, pull requests and daily:

- The core job checks `scripts/ship-outputs.txt`. `scripts/ci-cache-check.py`
  walks the closures through
  narinfo lookups on Cachix and cache.nixos.org, and fails naming any path
  neither has. It downloads nothing and runs locally too.
- It substitutes the cached `filcc` and checks that it stops an
  out-of-bounds write.
- A distribution readiness job checks the complete closures of the five
  artifacts used by the optional tarball/image job. Missing artifacts are
  reported as pending and skip that job, not as a failed foundation update.
  Evaluation errors and failed artifact tests still fail CI.
- When ready, with `max-jobs = 0`, it substitutes the tarballs and images,
  tests the tarballs in Debian and Alpine containers, and uploads both PHP
  tarballs as workflow artifacts. On `main` it pushes the images to
  `ghcr.io/mbrock/filnix-php` with their version tags. Only the default,
  patched PHP also gets `latest`; vulnerable 8.4.25 is for isolated
  reproductions only (see [PHP](php.md)).

Rerun the workflow after the campaign publishes pending artifacts (the daily
run also rechecks readiness). A skipped distribution job is not a claim that
the artifacts passed. Calling `scripts/ci-cache-check.py` without attributes still
checks the full distribution list, as required by the release workflow.

### Strict main and publish-only repair

The gate is **consumer availability through Cachix + cache.nixos.org**,
not independently complete copies in both filnix caches. It covers complete
closures of all four foundation attributes, including `filcc-staging`.
Pushes whose changes lie only where those outputs never read (`nanofil/`
except `nanofil/web/play/swipl.nix`, `docs/`, `pages/`, `.github/`,
Markdown; `foundations_unaffected` in `scripts/git-hooks/lib.sh`) skip the
check. Fresh narinfo queries, not upload receipts, establish readiness.
Missing paths fail main pushes; evaluation/network errors are errors, not
pending publication. The pre-push hook checks the committed tip in a clean
worktree and is strict for destination `refs/heads/main`; feature branches
can carry unpublished candidates. Local hooks guard accidental pushes, not
deliberate bypasses; do not use Git's `--no-verify` to evade them.

`scripts/ship --no-publish` skips publication but still requires complete
caches. There is no uncached-main override. To repair a revision already
pushed, or publish a candidate without landing it, use
`scripts/ship --publish-only --rev REV`. This reads the manifest and evaluates
outputs at REV, builds/publishes only incomplete outputs, and changes no refs.
Repeating it on a cache hit performs no foundation build or publication.
`scripts/ci-cache-check.py --json --flake FLAKE ATTR...` exposes the output
paths and each output's missing closure paths; exit codes remain 0 ready,
1 missing, and 2 evaluation/checker failure.

`scripts/release` tags `origin/main` as `vYYYY.MM.DD` once it is cached, and
`.github/workflows/release.yml` publishes a GitHub release with the PHP
tarball, the image as a docker-archive, the `/opt/fil` and filroot tarballs
and their SHA-256 sums, and pushes the image as `PHPVERSION-TAG`.

## Status and recovery

```sh
sudo /opt/filnix-cache/bin/filnix-publish-cache local --status
sudo /opt/filnix-cache/bin/filnix-publish-cache cachix --status
systemctl list-timers --all 'filnix-cache*'
journalctl -u filnix-cache@local -u filnix-cache@cachix -f
```

Status reports discovered roots, published roots, pending roots, and retry
errors. Counts exclude additional paths uploaded recursively. Receipts mean the
copy command completed successfully; they are not continuous remote audits.
Deletion or cache retention changes require verification and resubmission.

```sh
sudo systemctl stop filnix-cache@{local,r2,cachix}.timer
# Stop the services too if an active upload must be interrupted.
sudo systemctl stop filnix-cache@{local,r2,cachix}.service
sudo systemctl enable --now filnix-cache@{local,r2,cachix}.timer
```

Retain `/var/lib/filnix-cache/{secret-key,public-key}` and
`/var/lib/filnix-cache/{r2-secret-key,r2-public-key}` with the caches. Do not
regenerate the key pairs when updating the publisher. The installer preserves
existing keys and configuration. Credential rotation uses the installer with
the replacement private Cachix config; active runs finish with their loaded
credential, and the next run loads the replacement.

## Installation

The publisher is independently packaged; building it does not evaluate Fil-C:

```sh
nix build --impure -f deploy/cache/default.nix --out-link result-cache-publisher
sudo deploy/cache/install "$(readlink -f result-cache-publisher)" \
  native /path/to/private/cachix.dhall
```

The R2 target also needs `/etc/filnix-cache/r2-credentials` (root, mode 0600):
an AWS credentials file whose `[default]` key is an R2 API token limited to
object read and write in the `filnix-cache` bucket. The access key ID is the
token's ID and the secret is the SHA-256 of its value. systemd hands it to the
`r2` unit as a credential.

`native` reads the campaign service's output feed; the ID of a campaign in
the archived SQLite runner reads that campaign instead. Review
`/etc/filnix-cache/config.json`, then enable `filnix-cache@{local,r2,cachix}.timer`,
`filnix-cache-main.timer` and `filnix-cache-prune.timer`.
`deploy/experiment/install` does not modify
these units.

The local cache is under `/var/www/filnix-cache`. The application is selected by
`/opt/filnix-cache` and pinned through a Nix GC root. The campaign separately
roots realized outputs while the publication backfill runs.

## Verification

The initial rollout published all eight outputs of SDL3, SDL2 compatibility,
CAVA, and WirePlumber. Their combined reference closure contains 65 paths.
All 65 are in the self-hosted cache; Cachix supplies 63 and the official NixOS
cache supplies the other two. Metadata comparisons check NAR hash, size, and
references against the local store.

Download into a fresh store, with builds disabled, to verify actual availability
without accidentally reusing this server's installed packages:

```sh
nix build --store 'local?root=/var/tmp/filnix-cache-check' --no-link --max-jobs 0 \
  --option substituters 'https://filc.cachix.org https://cache.nixos.org' \
  /nix/store/OUTPUT
nix store verify --store 'local?root=/var/tmp/filnix-cache-check' \
  --recursive --sigs-needed 1 /nix/store/OUTPUT
```

For the self-hosted cache, use its URL and pass its public key with
`--option extra-trusted-public-keys` to both commands. Both independent restore
checks passed for the entire initial cohort, including content and signature
verification. `tests/test_cache_publication.py` covers discovery boundaries,
partial batch success, durable deduplication, independent destinations,
retry isolation, timeouts, and the disk reserve.

## Moving to a new campaign

Native campaigns keep the same output-feed URL when their recording is rolled
over. No publisher configuration change is needed; receipts from previous
campaigns remain and outstanding uploads drain normally.

For the archived SQLite runner, after importing a new campaign, change only `campaign` in
`/etc/filnix-cache/config.json` to its ID using an atomic file replacement.
The destination settings and receipt databases stay unchanged: receipts are
keyed by store path and cache destination, and pending uploads from the old
campaign continue to drain. An upload already running finishes with its loaded
configuration; the next timer run discovers the new campaign. Verify the
newly observed outputs appear in both receipt databases.

---
name: updating-ftlc
description: Checks upstream ftlc releases and rebases Filnix compiler variants. Use for the release watch or an ftlc version bump.
---

# Updating ftlc

Run `git fetch origin main`. Compare `gh api repos/rysana-os/ftlc/releases/latest --jq 'select(.draft == false and .prerelease == false) | .tag_name'` with `version` in `git show origin/main:packages/ftlc.nix`. Compare three numeric components as integers. Report missing or malformed data. If the release is equal or older, report both versions in one line and stop before editing or building.

1. Start from clean, current `origin/main`. Read the latest checked ftlc coverage scoreboard and its linked parity report. Record the union of their package names and current main's coverage, including tests and collector restrictions. Resolve display names to Nix attributes. Run the same checks on unchanged main for missing or disputed results.
2. Verify the release tag, then update the shared `version` and `fetchFromGitHub` hash in `packages/ftlc.nix`. Use `nix store prefetch-file --unpack --json https://github.com/rysana-os/ftlc/archive/refs/tags/VERSION.tar.gz` with the numeric tag. Check for other active pins.
3. Each derivation sets the order in which its patches apply. If a patch conflicts, apply it to its old base and use a three-way merge to carry the changes forward. After reviewing each resolution, regenerate the patch against its new base. Check that the full stack applies to fresh source with `patch -p1 -F0`.
   - The checked compiler applies `compiler/ftlc/checked/ptr.patch` before `cxx.patch`. Check the additional patches in `flake/{ftlc,fil-ftlc}.nix` and the recipes in `ftlc-ports/`.
   - The hosted compiler splits the build to limit memory use. Preserve that split in `ports/overlay.nix` and `ports/patch/ftlc.patch`. Keep the external callbacks in `experiments/ftlc-nanofil/frontend.patch`.
4. Run `nix build -L --no-link .#ftlc .#pkgsFtlc.ftlc .#ftlc-ptr .#ftlc-tools .#pkgsFilc.ftlc .#ftlc-filc` and `nix build --impure --no-link -f experiments/ftlc-nanofil`. Exercise `ftlc -fchecked-pointers` with both collectors on a valid program and an expected trap.
5. Build the recorded matrix with `nix build -L --no-link --keep-going .#SET.ATTR ...` for `pkgsFtlc`, `pkgsFtlcChecked` and `pkgsFtlcCheckedSmall`. Run the scoreboard's runtime tests where builds alone do not cover them. Compare each build and test by package and collector. A gain elsewhere cannot offset a loss.

On any regression or incomplete verification, stop without pushing. Report the tag, failing target, baseline, observed result and reproducer. Otherwise fetch main again. If the pin moved, restart the comparison. Rebase and repeat affected checks for concurrent changes before shipping the scoped commit with `scripts/ship` when authorized. Report the commit and coverage changes.

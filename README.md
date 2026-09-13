# HotSpots — complete Lean formalization

**100% complete: 204/204 proof units verified.**

`Showcase.lean` contains `HotSpots.main`, proving both original conclusions.
The final local audit confirmed that it compiles without `sorry` and depends
only on `propext`, `Classical.choice`, and `Quot.sound`. All original definitions
and the exact theorem statement were preserved.

`Showcase_Checked.lean` also passed a fresh Lean 4.33.0 compilation and an
axiom audit of all 16,166 HotSpots declarations on lemma.farm. Its exact
statement and definitions are preserved. See the
[verification report and reproduction instructions](verification/VERIFIED.md).

## Contents

- `Showcase.lean`: final theorem.
- `HotSpots.lean` and `HotSpots/`: all project Lean modules.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: exact build configuration.
- `verification/`: support axiom checker, main axiom report, completed proof ledger,
  and original final-audit receipt.
- `blueprint/` and the root `.tex` files: written mathematical proof and selected route.
- `handoff_tools/setup_local.py`: setup for this archive, without project Git history.
- `verify_package.py` and `MANIFEST.sha256`: archive integrity check.

The archive excludes `.lake/`, downloaded dependencies, compiled artifacts,
project Git history, temporary files, and historical build logs. The tiny Lake
configuration files are intentionally included because they are needed to build.

## Setup and build

Extract the archive to a writable directory (on Windows, a short path such as
`C:/HotSpots` is convenient). Install Python 3.10+, Git, and elan, then open a
terminal in the extracted project directory. Internet access and disk space for
Lean and Mathlib are required: the source archive contains neither installation.

Run these commands sequentially:

```text
python verify_package.py
python handoff_tools/setup_local.py
python verification/local_check.py build Showcase
python verification/local_check.py lean verification/formalization/CheckFoundations.lean
python verification/local_check.py lean verification/StatementAudit.lean
```

Use `python3` on systems where that is the Python command, or `py -3` on Windows.
Setup installs Lean 4.33.0 and every exact revision in the manifest, including
Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`, and downloads its compiled cache.
It does not need a GitHub account or this project's Git history. If the cache
download is unavailable, rerun setup with `--skip-cache`; building can then
compile the pinned dependencies. Do not run `lake update` or change the pins.
The first project build compiles the included source modules; subsequent builds
reuse unchanged `.olean` files.

The support audit rejects any forbidden axiom. The final command prints the
axioms of `HotSpots.main`; the expected list is exactly `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`.

## Provenance

See `verification/FINAL_AUDIT.md` and the accompanying saved receipt. The receipt
records the original working directory and the complete audited file hashes;
some historical audit-helper paths in it are not included in this source-only
distribution. `MANIFEST.sha256` records the actual files supplied here.

The written blueprint predates the completed Lean implementation; its historical
remarks about unfinished formalization are superseded by the final audit.
The main entry point and current Lean sources are authoritative.

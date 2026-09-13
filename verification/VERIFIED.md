# Showcase_Checked.lean — verified on lemma.farm

**All checks passed on 2026-09-13T15:52:39.879318+00:00.**

The exact theorem statement in `Showcase_Checked.lean`, with the original
formal definitions, was checked by Lean 4.33.0. Its proof depends only on
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or additional
mathematical axioms. The axiom audit covered all 16,166 HotSpots declarations,
including `HotSpots.main` imported from `Showcase_Checked.lean`.

Remote project: `/home/lukas/HotSpotsVerification` on `lemma.farm`.

Compiler: `Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)`.

## What changed

`Showcase_Checked.lean` now imports the existing `HotSpots` library, uses its
unchanged definitions, and proves the original theorem using the existing
lower-conclusion and upper-limit theorems. There are no new hypotheses or
weakened conclusions. The verification script compared the theorem type and
all original definitions with the saved input file before compiling.

The original input is retained as
`verification/Showcase_Checked.original.lean.txt`. The supporting proof library
and pinned build configuration were preserved.

## Verification results

| Check | Exit code | Seconds |
| --- | --- | --- |
| build | 0 | 2186.58 |
| checked-compile | 0 | 3.67 |
| checked-axioms | 0 | 4.68 |
| original-statement-audit | 0 | 3.45 |

`checked-compile` used `-DwarningAsError=true` and wrote
`.lake/build/lib/lean/Showcase_Checked.olean`. The compilation output is:

```text
'HotSpots.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The exhaustive axiom check reported:

```text
'HotSpots.main' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 16166 HotSpots declarations including main: only propext, Classical.choice, Quot.sound.
```

## Dependencies and reproduction

No Mathlib was downloaded. All nine dependencies were reused through symbolic
links to clean existing checkouts under `/home/lukas/TsirelsonNew/.lake/packages`,
at exactly the revisions pinned in `lake-manifest.json`. The Mathlib revision is
`db584cd6d46c92f209a44c0f1c829460d327499d`.

To repeat the verification on the server:

```sh
cd /home/lukas/HotSpotsVerification
python3 verification/run_verification.py
```

The script validates the pinned environment, passes `--no-cache` to Lake,
compiles the checked file, rejects additional axioms, and saves a new receipt.

`Showcase_Checked.lean` and `Showcase.lean` are alternative entry points for
`HotSpots.main`; import one entry point in a consumer file.

## Evidence files

- `verification/remote-receipt.json`: command results and source hashes.
- `verification/remote-logs/`: complete build, compilation, and axiom-check logs.
- `verification/reused-dependencies.json`: existing dependency paths.
- `verification/CheckShowcase.lean`: exhaustive axiom checker.
- `verification/run_verification.py`: reproduction script.

Checked source SHA-256:
`55a2c4dde8273a1eba6215adc2eed99c4558b1cba360bf493d117ae44e18401e`.

Checked `.olean` SHA-256:
`4f7f36d967677d3726958072aa30f1bf0b799176191ff4f2f1ead26765d61c43`.

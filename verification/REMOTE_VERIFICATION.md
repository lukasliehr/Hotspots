# Remote verification

Project: `/home/lukas/HotSpotsVerification` on `lemma.farm`.

`Showcase_Checked.lean` imports the unchanged definitions and support library
from `HotSpots` and states the original theorem with its existing proof.
The original checked file is preserved in
`verification/Showcase_Checked.original.lean.txt`.

## Reproduce

From the project directory, run:

```sh
python3 verification/run_verification.py
```

This verifies the pinned toolchain and all dependency revisions, checks that
the original definitions and exact theorem type have been preserved, builds
`Showcase`, compiles `Showcase_Checked.lean` with warnings as errors, and checks
the axioms of all HotSpots declarations including `HotSpots.main` imported from
`Showcase_Checked`. It also runs the original statement audit.

The checked file and `Showcase.lean` are alternative entry points defining the
same declaration `HotSpots.main`; import one entry point in a consumer file.

All dependency directories are symbolic links to existing checkouts under
`/home/lukas/TsirelsonNew/.lake/packages`. The exact paths are recorded in
`verification/reused-dependencies.json`. The build passes `--no-cache` and
performs no dependency installation or update. Keep those shared checkouts
available at their pinned revisions.

## Results

Consult `verification/remote-receipt.json`: `complete` is set to `true` only
after all compilation and axiom checks succeed. Individual compiler outputs
are in `verification/remote-logs/`.

The accepted axiom list is `propext`, `Classical.choice`, and `Quot.sound`.
Any additional axiom, including `sorryAx`, makes `CheckShowcase.lean` fail.
This establishes verification of the Lean statement with its formal definitions.

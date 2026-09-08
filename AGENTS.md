# Formalization workflow

- Preserve the original definitions and both conclusions of `HotSpots.main`.
- Compile Lean only via SSH as `lukas@lemma.farm`, in `/home/lukas/HotSpots`.
  Use `verification/remote_check.py`; do not compile locally or update dependencies.
- Follow the selected proof route and report only complete, remotely audited
  proof units as progress. Partial results do not increase the percentage.
- Keep the README minimal and clean, with the current verified progress in bold.

## GitHub checkpoints

The user authorized publishing this folder to
`https://github.com/lukasliehr/Hotspots` and updating it whenever audited
progress increases by at least five percentage points since the last push.

- The publication branch is `main`; the local working branch may differ.
- Read `verification/formalization/publication.json` for the last published
  proof-unit count and the next threshold.
- After a full successful remote audit, update the ledger and README. When
  the threshold is reached, commit the current verified checkpoint, advance
  the publication record, and push `HEAD:main` without requesting permission.
- Verify that the remote branch matches the pushed commit. Never force-push.
- Push the final completed theorem even if the last interval is under five points.

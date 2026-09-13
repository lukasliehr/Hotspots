# Formalization workflow

- Preserve the original definitions and both conclusions of `HotSpots.main`.
- Compile Lean only via SSH as `lukas@lemma.farm`, in
  `/home/lukas/HotSpotsVerification`. Use `verification/run_verification.py`;
  do not compile locally or update dependencies. Reuse the existing pinned
  Mathlib checkout through the dependency links in that remote project.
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

## Verified entry point

- `Showcase_Checked.lean` is the verified entry point; its original statement
  and definitions are preserved. See `verification/VERIFIED.md` and
  `verification/remote-receipt.json` for the successful remote checks.
- Older handoff documents and work logs are historical; the verified sources
  and latest verification report take precedence for the current project state.

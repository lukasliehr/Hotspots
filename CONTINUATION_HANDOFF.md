# Active formalization continuation

The user resumed the task on 9 September 2026 and requested continuation
until the formalization is complete. Do not stop at a partial checkpoint.

**Verified progress: 60.3% — 123/204 selected proof units.**

- Completed unit: `lem:finite-box-extension-embedding`, in 76 modules.
- Full remote audit: 2026-09-08T21:02:06.579388+00:00.
- Root build: 9,714 jobs; axiom audit: all 9,568 support declarations passed.
- Original definitions and exact type of both `HotSpots.main` conclusions
  are unchanged. Main still has its original `sorry` and reports `sorryAx`.
- The previous account-pause errors are fixed. All extension modules are now
  root-imported and fully audited. See `FINITE_EXTENSION_WORK.md` in
  `verification/formalization/` and the exact receipt in `route-progress.json`.

Next selected unit: `lem:neumann-boundary-h2`, canonical proof
`blueprint/proofs/detailed_proofs.tex:8928`, followed by
`prop:neumann-elliptic-finite-regularity`. Keep general C1 uniformly elliptic
matrix coefficients, vector data G in H1, full H1 tests meeting the physical
flat boundary, and dimension one. Construct the actual tangential difference
test and energy estimate, then recover the normal second derivative from the
distributional equation. Do not assume the estimates or regularity conclusion.

Read `AGENTS.md`. Compile only through `verification/remote_check.py` via
SSH `lukas@lemma.farm`, in `/home/lukas/HotSpots`. Preserve Lean4.33.0 and
Mathlib db584cd6d46c92f209a44c0f1c829460d327499d. Read remote AGENTS.md.
One build/check at a time; follow the exact process to exit before another
sync. Freeze all Lean sources during a full audit. No local compilation,
dependency updates, new axioms or proof holes. No subagents unless requested.

Commands:

```sh
python3 verification/remote_check.py build HotSpots.Foundations.SomeModule
python3 verification/formalization/check_foundations.py
python3 verification/formalization/progress.py
```

The first is a template. The last is bookkeeping, not proof verification.
Count only complete selected units after a full audit. Update minimal README,
ledger and status together. Before changing more Lean sources, commit the
123-unit audited checkpoint if it is not already committed.

Publication: last published113, next threshold124/204(60.8%). After unit124's
full audit, update publication.json to124/next135, commit, push HEAD:main and
verify remote SHA; no new permission required. Never force-push. Repo:
https://github.com/lukasliehr/Hotspots, localbranchformalization, remotemain.
Working push: `git -c http.version=HTTP/1.1 -c http.postBuffer=157286400 push -u origin HEAD:main`.
Push final theorem even if the final interval is under five points.

Historical detailed context is preserved in
`verification/formalization/CHECKPOINT_122_CONTEXT.md` and
`verification/formalization/ACCOUNT_PAUSE_123_CONTEXT.md`; their paused-state
instructions are superseded by this active continuation. The latter records
useful Lean pitfalls and the API map. Its source inventory is historical.

Later obligations still include constructing `WeightedSobolev.SmoothHeatPremise`.
`RegularLevelGraph` currently returns ContDiffAt infinity at a point; do not
silently treat it as infinity-smoothness on one fixed neighborhood. Use
finite-order shrinking or strengthen the actual implicit-function result.

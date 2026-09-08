# Active formalization continuation

The user resumed the task on 9 September 2026 and requested continuation
until the formalization is complete. Do not stop at a partial checkpoint.

**Verified progress: 60.8% — 124/204 selected proof units.**

- Completed unit: `lem:neumann-boundary-h2`, in 60 new modules.
- Full remote audit: 2026-09-08T21:48:26.331822+00:00.
- Root build: 9,774 jobs; axiom audit: all 10,109 support declarations passed.
- Original definitions and exact type of both `HotSpots.main` conclusions
  are unchanged. Main still has its original `sorry` and reports `sorryAx`.
- BoundaryH2Estimate.lean and InteriorH2Estimate.lean construct actual order-two
  weak arrays with the original H1/L2 norm estimates. The boundary theorem
  retains general bounded C1 uniformly elliptic matrix coefficients, H1 vector
  data and full H1 tests meeting the flat face. Dimension one is included.
- See `verification/formalization/BOUNDARY_H2_WORK.md` and route-progress.json
  for the module map, exact argument and audit receipt.

Next selected unit: `prop:neumann-elliptic-finite-regularity`, canonical proof
`blueprint/proofs/detailed_proofs.tex:9007`, followed by
`thm:actual-neumann-finite-smooth-realization`. Higher-order boundary induction
must differentiate the full-test weak equation tangentially, extend the
resulting test identity by actual density, construct the final pure normal
derivative from the distribution equation, and track the required Sobolev
norms. Then transport the actual smooth weighted Neumann equation through
constructed graph charts, use a finite cover, and prove the finite
spectral-power bounds. Do not replace these constructions with premises.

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
ledger and status together. Before changing more Lean sources, finish publishing the
124-unit audited checkpoint if it is not already committed and pushed.

Publication: this 124-unit checkpoint advances the last-published count to124
and next threshold to135/204(66.2%). Commit the audited checkpoint, push
HEAD:main and verify the remote SHA; no new permission required. Do not count
the publication as successful until the push and SHA check pass. Never force
push. Repo: https://github.com/lukasliehr/Hotspots, localbranchformalization,
remotemain. Working push:
`git -c http.version=HTTP/1.1 -c http.postBuffer=157286400 push -u origin HEAD:main`.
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

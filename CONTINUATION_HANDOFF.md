# Active formalization continuation

The user resumed the task on 9 September 2026 and requested continuation
until the formalization is complete. Do not stop at a partial checkpoint.

**Verified progress: 61.3% — 125/204 selected proof units.**

- Completed unit: `prop:neumann-elliptic-finite-regularity`, in 67 new modules.
- Full remote audit: 2026-09-08T22:34:36.078137+00:00.
- Root build: 9,841 jobs; axiom audit: all 10,661 support declarations passed.
- Original definitions and exact type of both `HotSpots.main` conclusions
  are unchanged. Main still has its original `sorry` and reports `sorryAx`.
- `LocalWeightEllipticRegularity.lean` contains both global conclusions:
  `local_weight_neumann_finite_estimate` and
  `local_weight_finite_spectral_estimate`. They retain smoothness and strict
  positivity of the weight only near the closure. All actual chart geometry,
  coefficient bounds, full-test equations, higher-order normal recovery,
  array assembly and finite spectral powers have been constructed.
- See `verification/formalization/ELLIPTIC_REGULARITY_WORK.md` and
  route-progress.json for the module map, exact argument and audit receipt.

Next selected unit: `thm:actual-neumann-finite-smooth-realization`, canonical
proof `blueprint/proofs/detailed_proofs.tex:9087`, followed by
`cor:actual-neumann-gradient-discharge`. Construct every finite space/time
regularity of the actual spectral heat on positive strips, finite-order
extensions, the classical interior PDE and the zero normal boundary flux.
Use finite spectral sums, the proved elliptic bounds, Parseval tails and
bounded extension operators. Derive normal flux from the actual all-tests
identity by rectangular integration; do not assume boundary compatibility.
Eventually construct `WeightedSobolev.SmoothHeatPremise`. That C4 premise is
weaker than the full unit126 statement, so prove all finite orders first.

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
ledger and status together. Checkpoint 124 is committed and published as
`0c86cacbb305b25b78533b3b4959eef70af2002a`; remote main was verified to match.

Publication: last published124, next threshold135/204(66.2%).
Published SHA: `0c86cacbb305b25b78533b3b4959eef70af2002a`, verified on GitHub main.
At the next threshold, commit the full audited checkpoint, push HEAD:main and
verify its remote SHA; no new permission required. Never force push.
Repo: https://github.com/lukasliehr/Hotspots, localbranchformalization, remotemain.
Working push: `git -c http.version=HTTP/1.1 -c http.postBuffer=157286400 push -u origin HEAD:main`.
Push final theorem even if the final interval is under five points.

Completed higher-order work is described in
`verification/formalization/ELLIPTIC_REGULARITY_WORK.md`.

Historical detailed context is preserved in
`verification/formalization/CHECKPOINT_122_CONTEXT.md` and
`verification/formalization/ACCOUNT_PAUSE_123_CONTEXT.md`; their paused-state
instructions are superseded by this active continuation. The latter records
useful Lean pitfalls and the API map. Its source inventory is historical.

The former infinity-smooth implicit-neighborhood gap is resolved in
`SmoothLocalInverse.lean` and `RegularLevelSmoothNeighborhood.lean`; the
actual graph charts use those results. Do not revert to the weaker old
pointwise implicit-function statement.

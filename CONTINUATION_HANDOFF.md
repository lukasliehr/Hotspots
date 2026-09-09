# Paused handoff — 9 September 2026

The user requested a clean pause and handoff, then explicitly requested:
**“push the latest work including the newest handoff to GH”**. Proof work
remains paused. The publication request includes the unfinished work below;
it does not complete another proof unit. Resume proof work when asked.

**Verified progress: 61.3% — 125/204 selected proof units.**

## Start here after resuming

1. Read `AGENTS.md`, this file, and
   [HEAT_REALIZATION_WORK.md](verification/formalization/HEAT_REALIZATION_WORK.md).
   The work notes contain the exact errors, module map, remaining mathematical
   obligations, useful APIs and Lean pitfalls.
2. Inspect `git status --short` and `git log -3 --oneline`. Local branch:
   `formalization`. Pause commit `aae8553` is an **unaudited WIP snapshot**,
   distinct from the audited checkpoint below.
3. Next selected unit: **126**, `thm:actual-neumann-finite-smooth-realization`,
   canonical proof `blueprint/proofs/detailed_proofs.tex:9087–9168`. Then
   `cor:actual-neumann-gradient-discharge` (127).
4. First repair and remotely check `ClassicalDivergence.lean`, then check
   `SpectralClassicalWeakHeat.lean` for the first time. No check session remains
   active. No proof work or compilation was done during this pause.

## Last fully audited checkpoint

- Local commit: `28c4275511066b2b3b37602e121b3837d86f6467`
  (`Verify all finite weighted Neumann elliptic estimates`).
- Completed unit: `prop:neumann-elliptic-finite-regularity`, in 67 new modules.
- Full remote audit: **2026-09-08T22:34:36.078137+00:00**.
- Root build: **9,841 jobs**. All **10,661 support declarations** passed the
  axiom audit, using only `propext`, `Classical.choice`, and `Quot.sound`.
- Receipt: `verification/formalization/checkpoint-125-audit.log`;
  `checked-state.json`, `build.log`, and `foundations-axioms.log` record the
  full audit. At this pause all saved source hashes were checked again:
  **no previously audited source was changed or missing**.
- Original definitions and the exact type of both `HotSpots.main` conclusions
  are unchanged. Main retains its original `sorry` / `sorryAx`.
  **The full formalization is not complete.**
- `LocalWeightEllipticRegularity.lean` contains
  `local_weight_neumann_finite_estimate` and
  `local_weight_finite_spectral_estimate`. The weight need only be smooth and
  strictly positive near the closure. Actual charts, ellipticity, full-test
  transport, higher normal recovery, global assembly and finite spectral
  powers are constructed. See `verification/formalization/ELLIPTIC_REGULARITY_WORK.md`
  and `route-progress.json` for the complete map and evidence.

## Unfinished work preserved

There are **23 new Lean modules, 1,288 source lines**, for unit 126, saved in
the published pause snapshot and listed in
`verification/formalization/heat-pause-inventory.json`. None is imported by
`HotSpots.lean` yet. Targeted builds passed for 21 of these modules, directly
or as dependencies. This is **not** a completed unit or full audit. Earlier
successful targeted logs were overwritten between runs; the work notes record
those session results, and the final failure log is preserved.

- `LocalWeightHeatCk.lean`: every finite joint C^K order and every L2 input
  have an actual positive-time extension representing the original spectral
  heat. Its targeted dependency build passed (9,102 jobs).
- `SpectralArrayNeumann.lean`: the actual all-H1-test Neumann equation passes
  from finite heat sums to their array limits. Targeted build passed
  (9,090 jobs). No classical boundary condition was assumed.
- `ClassicalDivergence.lean`: **last targeted build failed**, exit 1. An
  untyped coordinate basis defaults to scalar ℕ; there are also integral and
  simplification errors. Full output: `verification/formalization/heat-last-check.log`.
- `SpectralClassicalWeakHeat.lean`: written, **not checked yet**.

Remaining conclusions include the classical PDE, zero normal boundary flux,
compatible closure representatives, bounded-input bounds and connection to
actual `neumannHeat`. `SmoothHeatPremise` is only C4 and is weaker than the
complete all-finite-order unit; proving that premise alone does not finish 126.

The saved full-audit inventory predates these 23 files. It certifies checkpoint
125, **not the full current WIP tree**. README and ledger remain at 125/204.
Do not refresh progress or claim a new audit from targeted checks.

## Remote verification rules

Read local `AGENTS.md` and remote `/home/lukas/AGENTS.md`. Compile only through
`verification/remote_check.py`, via SSH `lukas@lemma.farm`, in
`/home/lukas/HotSpots`. Do not compile locally or update dependencies. Keep
Lean 4.33.0 and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.

Run one build/check at a time; follow its exact process to exit before another
sync. Freeze the entire Lean inventory, including creation of files, during a
full audit. Preserve definitions and both conclusions of the main theorem.
Do not introduce axioms, `sorry`, `admit`, or assumed analytic results in place
of required constructions. Do not spawn subagents unless requested.

Run these as separate sequential checks after the relevant fixes:

```sh
python3 verification/remote_check.py build HotSpots.Foundations.ClassicalDivergence
python3 verification/remote_check.py build HotSpots.Foundations.SpectralClassicalWeakHeat
```

Once the complete unit is finished and root imports are integrated:

```sh
python3 verification/formalization/check_foundations.py
python3 verification/formalization/progress.py
```

The last command is bookkeeping, not proof verification. Count only complete
selected units after a full successful remote audit, then update the ledger,
minimal README and implementation status together.

## Publication and account transfer

Repository: <https://github.com/lukasliehr/Hotspots>. Publication branch is
`main`; local branch is `formalization`.

- This publication includes audited checkpoint **125**, commit
  `28c4275511066b2b3b37602e121b3837d86f6467`, unfinished pause snapshot
  `aae8553`, and this updated handoff. It follows the user's explicit request
  to publish now, before the usual five-percentage-point threshold.
- The previous GitHub main was `0c86cacbb305b25b78533b3b4959eef70af2002a`
  (checkpoint 124). Read the latest main commit with `git ls-remote origin
  refs/heads/main`; the publication procedure verifies it against local HEAD.
- `verification/formalization/publication.json` records **125** completed
  units published and the next automatic threshold **136/204 (66.7%)**.
  The unit-126 WIP does not increase verified coverage.
- The next account can use this folder or clone GitHub `main` to obtain the
  pause snapshot and newest handoff. Remote compilation still requires the
  authorized SSH access described above.
- At the threshold, commit the audited checkpoint, advance the publication
  record, push `HEAD:main`, and verify the remote SHA. Existing authorization
  covers this; never force-push or change Git identity. Push the final
  completed theorem even if the final interval is under five percentage points.

Previously working push command:

```sh
git -c http.version=HTTP/1.1 -c http.postBuffer=157286400 push -u origin HEAD:main
```

Historical notes `CHECKPOINT_122_CONTEXT.md` and `ACCOUNT_PAUSE_123_CONTEXT.md`
under the verification directory contain useful APIs, but their statuses and
inventories are historical. The former infinity-smooth implicit-neighborhood
gap is resolved in `SmoothLocalInverse.lean` and
`RegularLevelSmoothNeighborhood.lean`; retain those actual chart results.

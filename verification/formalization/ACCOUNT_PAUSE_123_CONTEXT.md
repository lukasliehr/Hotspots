# Codex account continuation handoff

The user paused this task to switch Codex accounts. Do not resume in the old
task. When the user gives this file to the next agent and asks to continue,
resume the existing implementation until both original conclusions of
`HotSpots.main` are fully proved and remotely audited.

Workspace: `/Users/mymac/Desktop/HotSpots-autoformalization`.
This is the current handoff. `blueprint/ACCOUNT_HANDOFF.md`, `START_HERE.md`
and the original packaging manifest contain historical preparation-stage
instructions; their references to “100%” do not mean Lean verification.

## Exact state at pause

**Verified progress: 59.8% — 122/204 selected proof units.**

- Last fully audited unit: `lem:local-weak-difference-quotients` (unit 122).
- Full audit: `2026-09-08T19:34:52.666239+00:00`.
- `lake build HotSpots Showcase` passed, 9,638 jobs.
- All 8,843 support declarations passed the axiom closure audit, allowing
  only `propext`, `Classical.choice`, and `Quot.sound`.
- Audited commit: `e12d59558b58f0b5600adfb17cef510925b01ff1`.
- Local branch: `formalization`; publication branch: `main`.
- `Showcase.lean` still contains its original `sorry`; `HotSpots.main`
  still reports `sorryAx`. Both final conclusions remain unfinished.
- Original definitions, theorem statement and dependencies are unchanged.
- There are **73 uncommitted, untracked Lean modules** for unit 123.
  Their source hashes are in
  `verification/formalization/CONTINUATION_SOURCE_INVENTORY.json`.
- The new modules are not yet imported through `HotSpots.lean`; no full
  audit or progress increment has occurred for unit 123.
- The last targeted remote process exited with code 1. **No build/check
  launched by this task remains running.** Do not try to resume old tool
  session IDs from a new account.
- No checkpoint commit or GitHub push was made for this unfinished unit.

The files are in this local working folder. Reuse this folder when changing
accounts; a fresh GitHub clone will not contain these uncommitted sources.

## First action for the next agent

Read `AGENTS.md`, this file, and
`verification/formalization/FINITE_EXTENSION_WORK.md`. The latter catalogs
all the ongoing construction. The previous 122-unit historical context was
preserved in `verification/formalization/CHECKPOINT_122_CONTEXT.md`; the
canonical semantic receipts remain in `route-progress.json`.

The final targeted command was:

```sh
python3 verification/remote_check.py build HotSpots.Foundations.FiniteDomainCkExtension
```

It successfully built `FiniteChartAssembly` (17 seconds), then failed in
`HotSpots/Foundations/FiniteBoxChartCover.lean:74`:

```text
Type mismatch: After simplification, term he has type
  ∀ᵐ x ∂volume.restrict (D ∩ C.patch i),
    scalarMap ... (u i) (T.symm x) = f x
but is expected to have type
  (fun x => scalarMap ... (u i) (T.symm x))
    =ᵐ[volume.restrict (D ∩ C.patch i)] f
```

The exact final output is saved in
`verification/formalization/account-handoff-last-check.log`.
This is an elaboration/instance mismatch; analogous failures were solved
with `simpa only [...] using! he` or a `filter_upwards [he]` pointwise proof.
**No fix was applied after the pause request.**

Fix that theorem, rerun the command above, and handle any errors in
`FiniteDomainCkExtension`, which has not yet reached compilation. No proof
holes were inserted. Do not discard or rebuild the substantial existing work.

## Binding workflow

- Preserve exact `HotSpots/Definitions.lean` and both conclusions/the exact
  type of `Showcase.lean` `HotSpots.main`. No weaker replacements.
- Compile Lean **only** via SSH as `lukas@lemma.farm`, in `/home/lukas/HotSpots`,
  using `verification/remote_check.py`. No local Lean compilation.
- Preserve Lean 4.33.0 and Mathlib
  `db584cd6d46c92f209a44c0f1c829460d327499d`. Do not update dependencies,
  install toolchains, or clean shared caches. Read `/home/lukas/AGENTS.md`
  on the shared server before resuming remote work.
- Run one build/check at a time, following the exact process to terminal
  exit before another source sync. Local edits during a targeted build are
  allowed, but **freeze all Lean files, including new files, during a full audit**.
- No new `sorry`, `admit`, axioms, or support imports of `Showcase`.
- No subagents unless the user or applicable instructions explicitly asks.
- Use `rg` / `rg --files` to find APIs and paths; avoid guessing filenames.
- Only complete selected units after a full successful audit increase the
  percentage. Helpers and targeted checks do not count as completed units.
- README stays minimal with the current verified progress in bold.

Commands:

```sh
python3 verification/remote_check.py build HotSpots.Foundations.FiniteDomainCkExtension
python3 verification/remote_check.py lean verification/formalization/CheckFoundations.lean
python3 verification/formalization/check_foundations.py
python3 verification/formalization/progress.py
```

The last command validates bookkeeping and saved source hashes; it is not a
proof checker. It is expected to reject a changed inventory until a new full
audit is saved. Read-only SSH searches in the pinned Mathlib checkout are fine:
`/home/lukas/HotSpots/.lake/packages/mathlib/Mathlib/`.

## Active mathematical obligation

Unit 123: `lem:finite-box-extension-embedding`.
Canonical proof: `blueprint/proofs/detailed_proofs.tex:8847`.
Exact acceptance contract: `blueprint/proofs/proof-step-plan.json` (records use `id`).

1. Construct local smooth density by positive normal translation followed by
   a smaller-radius mollifier, simultaneously through every finite weak order.
2. Solve the finite Vandermonde reflection system; match jets through order
   m-1, remove every interface distribution through m, bound the actual L2
   operator, pass by completeness and compactly localize.
3. Use repeated coordinate scalar FTC and Cauchy-Schwarz for H^(d+k) to C^k.
   Uniform limits of derivatives must be actual derivatives. Do not import
   a domain Sobolev embedding or assume high-order traces.
4. Construct a finite smooth partition and bounded linear local extensions,
   separately for every finite order, with a unique closure representative.

Parts 1–3 have targeted checks. The final finite-chart assembly is being
finished. The work record gives the complete module map; important final APIs:

- `Rectangles.halfBox_compact_extension` / `fullBox_compact_extension`:
  actual `WeakArray.CompactExtensionData`, independent fixed compact support.
- `WeakArray.compact_array_ck_limit`: actual ContDiff k representative,
  root a.e. identification and uniform bounds for every `iteratedPartial`
  through k, from a global compactly supported H^(d+k) array.
- `WeakArray.CkExtensionData D S k m`: actual linear value map, ContDiff k,
  a.e. agreement on S, compact support, and all derivative uniform bounds;
  m defaults to d+k. `higherOrder` uses bounded finite truncation.
- `Rectangles.halfBox_ck_extension_of_order` / `fullBox_ck_extension_of_order`:
  the literal box result for every m >= d+k.
- `HotSpots.exists_finite_smooth_partition`: actual finite smooth compact
  test functions subordinate to bounded open sets, sum one on a compact set.
- `VolumePullback.hasOrder_scalar` / `arrayMap`: actual finite weak pullback
  for smooth volume preserving homeomorphisms on bounded open sets, using
  weak first chain rule, finite products/sums and sequential closed graph.
- `SmoothVolumeChart`: geometric homeomorphism, smoothness and volume
  preservation in both directions. Array transport is proved from these.
- `CompactExtensionData.in_chart` / `local_chart`: actual compact extension
  in physical coordinates. The latter accepts the original local box array.
- `WeakArray.compact_operator_ck`: bounded linear C^k realization of any
  fixed-support CLM into global H^(d+k), from any normed input space.
- `WeakArray.chartAssembly`: finite sum of actual chart extensions multiplied
  by the partition. Its a.e. identity, compact support and C^k realization
  all passed the last targeted check.
- `FiniteBoxChartCover`: finite half/interior-box data in smooth volume charts,
  radii, cover, source inclusion and smaller-chart geometry. It constructs
  the local extension family, not an assumed extension interface.
- `FiniteBoxChartCover.Represents`: the local array roots agree a.e. with
  the original scalar composed with each coordinate chart.
- `FiniteDomainCkExtension` (not yet checked): `exists_ck_extension` constructs
  a bounded linear map on the PiLp family of local arrays;
  `CkExtension.closure_unique` proves uniqueness on closure;
  `localize` / `global_ck_extension` give the global H^(d+k) input variant.

Before counting unit 123, review whether the finite chart hypotheses have
been instantiated sufficiently for the canonical statement. Convenience
constructors currently cover identity, graph shear, inverse and composition.
Translation and orthogonal constructors have not yet been added; they can use
`Homeomorph.addRight`, `measurePreserving_add_right`, and
`LinearIsometryEquiv.measurePreserving`. Locally smooth graph functions can
be localized using `LocalSmoothCoefficient.exists_smooth_extension`.
Do not declare completion merely because a chart-cover interface compiles.

## Important Lean lessons

- `simpa ... using!` often resolves Pi/Lp coercion-instance diamonds.
- For a.e. chains, use `filter_upwards` and pointwise Eq.trans when
  `.trans` is mistakenly inferred as ordinary equality of zeros.
- Avoid rewriting a measure or domain inside a huge expression with dependent
  Lp classes. Transfer raw a.e. identities with restriction/pullback lemmas.
- `SmoothVolumeChart.symm` sometimes needs explicit unfolding before simp
  recognizes `Homeomorph.apply_symm_apply`.
- `CkRealization` on `ChartArrays` needed explicit `(X := ChartArrays U (d+k))`,
  `(d := d)` and `(k := k)`. `FiniteChartAssembly` has increased typeclass and
  total heartbeat limits. Its complete targeted compilation now succeeds.
- Supply the actual CLM in `norm_nonneg`; `_` can choose an incompatible norm.
- `inner_gradient_left` has implicit arguments; do not add placeholders.
- `ContinuousLinearMap.adjoint_inner_left` applies directly when adjoint
  is in the first argument; do not swap inner arguments beforehand.
- `Sobolev.Test` fields are `toFun`, `smooth`, `compact`, `supported`.
- Smooth partition smoothness is `(ρ i).contMDiff.contDiff` and
  `sum_finsupport'` takes x explicitly.
- `TendstoUniformly.continuous` takes Frequently Continuous, not Eventually.
- Avoid broad rewrites of fully constructed weights/large operator terms.
  Explicit operator-application lemmas and pointwise equalities are much faster.
- Raw audit logs can contain trailing whitespace; preserve them and check
  source/doc diffs separately.

## After unit 123 is actually complete

1. Check all new modules and their combined import closure remotely.
2. Add the necessary new root imports to `HotSpots.lean`; ensure every new
   support module is reachable. Run the no-hole/source checks.
3. Freeze every Lean source and run `check_foundations.py` to completion.
4. Read the actual audit timestamp, declaration count and jobs from its logs.
5. Add the exact semantic receipt and file list to `route-progress.json`;
   update minimal README, IMPLEMENTATION_STATUS and this handoff together.
6. Run `progress.py`, inspect source/doc changes, commit the audited checkpoint.
7. At 123/204 (60.3%), no publication push is due yet. Continue to unit 124.

Next selected units are `lem:neumann-boundary-h2` and
`prop:neumann-elliptic-finite-regularity`. Preserve full boundary H1 tests and
vector data G in H1 for the H2 estimate; include dimension one and recover
the pure normal second derivative from the actual distributional equation.

Later caveats: `WeightedSobolev.SmoothHeatPremise` is still an explicit actual
finite-C4 spectral heat realization hypothesis that must be discharged.
`RegularLevelGraph.regular_level_graph` / `SmoothInnerExhaustion.local_graph`
currently give ContDiffAt infinity at a point. Do not silently treat this as
smoothness on one uniform neighborhood for all orders; finite-order shrinking
or a strengthened implicit-function construction may be needed.

## Authorized GitHub checkpoints

Read `verification/formalization/publication.json` before publishing.
The user authorized `https://github.com/lukasliehr/Hotspots`, remote `origin`,
publication branch `main`, whenever fully audited progress increases by at
least five percentage points. No fresh permission is needed.

- Last published: 113/204, commit
  `f9ac0862670049306f066241bfb095ae757d3bb1` (remote SHA was verified).
- Next threshold: **124/204 (60.8%)**.
- After that full audit, update publication record to 124 and next threshold
  135, update ledger/docs, commit, push HEAD:main, verify remote SHA.
- Never force-push or change Git identity/configuration.
- Push the final completed theorem even if its interval is under five points.

Working HTTPS invocation:

```sh
git -c http.version=HTTP/1.1 -c http.postBuffer=157286400 push -u origin HEAD:main
git ls-remote origin refs/heads/main
```

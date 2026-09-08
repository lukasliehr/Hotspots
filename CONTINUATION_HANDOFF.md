# Continuation handoff — 8 September 2026

The user stopped formalization and requested this handoff. No further Lean
implementation was performed after that request. Resume when instructed.

## Verified checkpoint

**Progress: 43.1% — 88 of 204 selected proof units verified.**

- Latest completed unit: `lem:cylinder-entrance-zero`.
- Full remote audit completed at `2026-09-08T08:14:36.335776+00:00`.
- `lake build HotSpots Showcase` succeeded (9,266 jobs).
- All 5,610 support declarations passed the axiom audit; only `propext`,
  `Classical.choice`, and `Quot.sound` are allowed there.
- Original definitions and the exact type of `HotSpots.main` are unchanged.
  Definitions now live in `HotSpots/Definitions.lean`.
- **The final proof in `Showcase.lean` still contains its original `sorry`.**
  Its audit still reports `sorryAx`. The final theorem is not proved.
- No build was running at handoff. There are no pending proof experiments.
- The 88-unit checkpoint is saved in the same commit as this handoff; use
  `git log -1` to identify it. Its parent is `e1cfb34` (87 units).

Read `IMPLEMENTATION_STATUS.md` for the accumulated results and
`verification/formalization/route-progress.json` for the precise semantic
coverage. The percentage counts complete required conclusions, not effort,
helper lemmas, or a fraction of the final theorem's difficulty.

## Working rules and verification

Local workspace: `/Users/mymac/Desktop/HotSpots-autoformalization`.
Read `AGENTS.md` first. The user's active formalization instructions supersede
historical preparation-only instructions in the original handoff documents.

**Compile Lean only remotely**, using SSH `lukas@lemma.farm`, in
`/home/lukas/HotSpots`. The Lake binary is `/home/lukas/.elan/bin/lake`.
Use the existing wrapper from the local workspace:

```sh
python3 verification/remote_check.py build HotSpots.Foundations.SomeModule
python3 verification/remote_check.py lean verification/formalization/SomeCheck.lean
python3 verification/formalization/check_foundations.py
python3 verification/formalization/progress.py
```

The first two commands are templates: substitute an existing module or check.
`check_foundations.py` performs the complete remote build, support axiom audit,
and original statement/definition checks. `progress.py` verifies the saved
source hashes and reports the ledger; it is not a proof checker.

- Lean is pinned to 4.33.0 and Mathlib to
  `db584cd6d46c92f209a44c0f1c829460d327499d`.
- Do not compile locally, install/update dependencies, or clear shared remote
  caches. Preserve the remote `.lake` arrangement. The server is shared;
  follow `/home/lukas/AGENTS.md` and avoid unnecessary heavy work.
- Run only one Lean build/check at a time. Follow its exact process session
  to terminal completion before syncing or starting another.
- Freeze **all Lean sources, including new files**, throughout a full audit.
  During a targeted build, local edits are possible, but do not sync them
  until that build terminates.
- Support modules must never import `Showcase`. Introduce no `sorry`, `admit`,
  axioms, or weakened replacement definitions. Preserve both conclusions of
  the original main theorem.
- Search existing files/APIs with `rg --files` and `rg` before implementing
  helpers. This repository already has a substantial support library.
- Do not spawn subagents unless the user or applicable instructions request it.
- After a full successful audit, update the semantic ledger, minimal README,
  and implementation status, then commit sources and audit evidence together.
  Partial helpers do not increase the count. Source changes invalidate the
  saved audit until checked again.

Audit evidence is in `verification/formalization/checked-state.json`,
`build.log`, `foundations-axioms.log`, and the statement audit logs. The current
88-unit metadata has already been updated and `progress.py` passed. Creating
this document requires no new Lean audit.

The remote sync does not delete unrelated old remote files. Unimported scratch
files such as `verification/formalization/CheckSlabSignature.lean` and an older
`CylinderSlabFubini.lean` may remain remotely; neither is part of the current
local library. Do not mistake those for current source or clear shared caches.

## GitHub publication

The user authorized commits and publishing to
<https://github.com/lukasliehr/Hotspots> whenever verified progress increases
by at least **five percentage points** since the last publication.

- Remote: `origin`; publication branch: `main`.
- Local branch: `formalization`, tracking `origin/main`.
- Last verified published commit:
  `74aaed4e014e82fc594724fb2ab2281acf68ad94`, at **80/204 (39.2%)**.
- Current 88-unit checkpoint is local. **Next publication: 91/204 (44.6%).**
  Ninety units do not reach the threshold.
- `verification/formalization/publication.json` is the publication ledger.
- At the threshold: full audit, update README and publication record, commit,
  push `HEAD:main`, and verify the remote SHA. Never force-push. Also publish
  final completion even if the last interval is below five points.
- The initial normal HTTPS push failed with HTTP 400. This per-command
  workaround succeeded; do not persist Git configuration changes:

```sh
git -c http.version=HTTP/1.1 -c http.postBuffer=157286400 push -u origin HEAD:main
git ls-remote origin refs/heads/main
```

Keep the README minimal, clean, and with the current progress in bold. Git may
warn about an automatically selected identity; do not change the user's Git
identity/configuration just to silence that warning.

## Mathematical route and next work

The canonical proof is `blueprint/proofs/detailed_proofs.tex`. Read exact
acceptance conditions in `blueprint/proofs/proof-step-plan.json` (records use
the key `id`, not `label`). Also consult `blueprint/proofs/ready-route.json`,
`blueprint/READY_ROUTE.md`, `blueprint/CONTRACTS.md`, and
`blueprint/READINESS_RECHECK.md`. Historical draft integration scripts can
overwrite current preparation; do not run them as a continuation workflow.

The next ledger dependencies, in order, are:

1. `prop:wing-comparison-explicit`
2. `lem:wing-barrier-explicit`
3. `prop:wing-mass-energy`

These three complete units would reach the next publication threshold. Do not
count them until all their required conclusions are proved and audited.

### Mixed comparison

See the proof near line 5534. On an actual pure Gaussian wing, a weak
supersolution with nonnegative entrance trace and spectral parameter below
`ell` is nonnegative almost everywhere. Use its actual negative part as a
zero-entrance test. Truncation identities and the already proved Gaussian gap
force the negative part's squared norm to vanish. Transfer through the
positive weight to the original volume measure. No boundary regularity is
needed for this step.

Likely first missing bridge: trace composition/truncation on arbitrary slabs.
The canonical cylinder already has `Cylinder.trace_comp` and
`trace_negativePart` in `CylinderTraceComposition.lean`.
`SlabTrace.lean` defines `slabTrace` by composition with `toCanonical` and
`weightedSlabTrace` by composition with `toBaseGraph`. Transport the a.e.
composition using `CylinderSlab.lean` (`toCanonical_scalar`,
`toCanonical_gradient`, `shift_congr_ae`, `point_add_shift`), then apply the
canonical trace theorem. `CylinderWeightedTrace.lean` has the analogous
canonical weighted composition results.

Search `WeightedTruncation.lean`, `TruncationTests.lean`,
`WeakTruncation.lean`, and `ShiftedTruncationTests.lean` for actual negative-part
graph membership and exact cross-energy/scalar identities.
`CylinderMixedTruncation.lean` covers canonical trace kernels; check its
hypotheses before applying it to an arbitrary slab or nonnegative trace.

### Wing barrier

See the proof near lines 5558–5596. With entrance `a = C / sqrt(ell)`, choose
the linear barrier `b(z) = 1 + beta*z/sqrt(ell)`. Under the source's exact
conditions (`0 <= mu <= L`, `beta*C >= 2*(L+1)`, `ell > L`, and
`beta*Lm/sqrt(ell) <= 1`), its fiber integration-by-parts residual is positive.
Retain the nonnegative terminal trace contribution. The new zero-extension
theorem supplies the restricted eigenfunction identity against all entrance-
zero tests. Apply mixed comparison to `H*b + F` and `H*b - F`, then use actual
reflection for the left wing. The contract also requires the stated closure
bound for continuous representatives; discharge that upgrade explicitly.

### Wing mass and energy

See the proof from line 5600. Required constants are `K = 2*C + 12` and
`J = C^2 + 12*C + 2`. Bound wing mass by
`K/sqrt(ell) * T(F) + J/ell * axial_wing_energy`, where `T` is the sum of the
weighted attaching traces. On each actual AC fiber, split at `a`, bound the
transition by the attaching value and derivative energy, subtract the value
at `a` on the pure tail, then apply the Gaussian gap and tail estimate.
Integrate fibers and reflect. Identify the attaching trace from the actual
full-domain section, rather than postulating an independent representative.
Prove the contract's core trace estimate with constants `2/A` and `8*A` and
the weight ratio. Finally use the already proved positive normalization limit
to obtain vanishing wing norm under bounded normalized norm and energy.
Reuse `IntervalBounds.lean`, `IntervalEndpointFormula.lean`,
`SlabMeasureSplit.lean`, and `SlabIntegration.lean`.

## Latest implementation and reusable APIs

All modules below are under `HotSpots/Foundations/`. Read exact signatures in
the files; this is an index, not a substitute for their hypotheses.

The seven modules added for unit 88 are imported through
`HotSpots.Foundations.SlabEntranceZero` in `HotSpots.lean`:

| Module | Main content |
| --- | --- |
| `SlabZeroExtension.lean` | `zeroRightExtension` via actual gluing of `(0,u)`; scalar/gradient values on both sides; exact restriction; raw weak-pair `zero_extension_of_weak_pair` |
| `WeightedDomainRestriction.lean` | `WeightedSobolev.restrictTo W V hUK`, actual continuous graph restriction for arbitrary weights; component a.e. identities and exact base restriction |
| `WeightedSlabSplit.lean` | `leftSlabWeight`, `rightSlabWeight`; exact weighted measure/integral split and integral reduction when the left part vanishes |
| `WeightedSlabZeroExtension.lean` | `weightedZeroRightExtension`, both component identities on both slabs, and exact restriction recovery |
| `SlabZeroExtensionEnergy.lean` | `zeroExtension_scalar_pairing`, `zeroExtension_energy_pairing`, scalar squared norm, energy, and graph norm preservation |
| `SlabRestrictedEigenTests.lean` | `restricted_eigenfunction_zero_entrance_tests` and `weak_eigenfunction_restricted_tests`; no entrance condition on the eigenfunction |
| `SlabEntranceZero.lean` | `Cylinder.actual_zero_entrance_extension` constructs the actual restricted weight and packages all extension and test conclusions |

The pairing/test APIs take an abstract right weight `V` and a proved equality
`hV : V.measure = (rightSlabWeight hac.le W).measure`. Keep this abstraction:
unfolding the actual weight throughout intermediate proofs was very expensive.

Unit 87 (`e1cfb34`) supplies the Gaussian gap:

- `IntervalMixedDriftGap.lean`: `classical_mixed_ge_drift` and
  `mixed_ground_ge_drift`, using the positive mixed ground and linear test.
- `AnchoredGaussianGap.lean`: `Wing.anchored_gaussian_weak_gap` and
  `anchored_gaussian_ac_gap`, exact coefficient `ell/r` and hence `ell`.
  Only zero entrance is imposed; no terminal derivative condition on tests.
- `SlabZeroEntranceSections.lean`: actual zero-entrance traces give weak
  sections with `ZeroLeft` almost everywhere, including weighted graphs.
- `GaussianSlabGap.lean`: `Wing.gaussian_slab_gap` integrates those sections
  against the actual Gaussian density and bounds by full gradient energy.
- `WingGaussianGap.lean`: actual `pureRightWeight`, its density,
  `pureRight_gap`, and `uniform_pureRight_gap`.
- `WingActualGaussianGap.lean`: `actual_pureRight_gap` instantiates the
  constructed shifted core extension and a threshold independent of `ell`.

Earlier recent packages:

- `WingPotentialGeometry`, `WingGeometry`, `WingShiftedExtension`: actual
  convex Lipschitz symmetric wing potential, core agreement, denominator in
  `[1/2,1]`, admissible positive `m`, fixed pure-wing threshold, and the
  constructed global core extension shifted above one.
- `GaussianWingTail`: exact Gaussian tail bound with constant three and the
  entrance exponential factor.
- `WingMass`, `WingMassAsymptotics`: actual positive finite normalizers,
  `0 <= Z_ell - Z_0 <= 6*volume(B)/sqrt(ell)`, and `Z_ell -> Z_0 > 0`.
- `CoreMixedDetector`, `CoreParityGap`, `CoreSpectralDischarge`: actual
  detector, mixed-value convergence, eventual simple first positive full
  eigenvalue, odd normalized ground and strict signs, and potential regularity.
- `CoreConvexExtension`: actual finite global convex Lipschitz even extension
  with exact closed-core agreement, constructed by compact minimization.

Many general Sobolev, compact spectral, heat, variance, trace, and truncation
foundations are already present. The remaining boundary regularity and final
assembly are substantial; do not infer completion from the large library.

## Lean pitfalls encountered

- Keep weights abstract and instantiate actual weights at the final theorem.
  Prefer exact `calc` chains to broad `rw` through graph norms and energies.
- Check arithmetic orientation before expensive elaboration: an assumption
  producing `a + 4 < L + 4` may not match `4 + a < 4 + L`. Use a specifically
  typed `by linarith` proof instead of allowing huge weight definitions to
  unfold in an impossible definitional-equality search.
- `V.ae_iff.mpr h` followed by `.trans` can resolve to `Eq.trans` after
  unfolding. Prefer a typed `EventuallyEq` or
  `V.absolutelyContinuous.ae_eq h`.
- `MemLp.integrable_mul` may leave a `Pi.mul` function. Use an explicit
  `change Integrable (fun z => f z * g z) ... at hi` before integral rewrites.
- `toBaseGraph_scalar_ae` is interval-specific. For a general weighted graph
  use `W.toBase_ae` with an explicit type, or `scalar_toBaseGraph_ae` and
  `subset_ae` with the correct measure.
- Section hypotheses occurring only inside proofs need `include`.
- Explicit coordinate identities avoid `convert` unfolding linear and
  measurable equivalence coercions. Use `Cylinder.point_coordinate` after
  rewriting axial arithmetic.
- A scoped `maxHeartbeats 800000` was needed in heavy pairing files; the
  targeted energy module built remotely in about 13 seconds. Check types and
  unfolding before increasing limits.
- Use `Real.continuous_exp.comp`, `RCLike.inner_apply`, and `Real.toNNReal`.
  Do not assume `Continuous.exp`, `Real.inner_eq_mul`, `NNReal.ofReal`, or
  `LipschitzWith.add_const/sub_const` are available in the pinned library.

## First actions when resuming

Read this handoff and `AGENTS.md`, inspect `git status`, and run the local
`progress.py` hash check. Then inspect the first next contract and existing
trace/truncation APIs. There is no need to repeat the last full audit before
making a new change if the saved sources still match. Continue from the
88-unit checkpoint, preserving the verification and publication rules above.

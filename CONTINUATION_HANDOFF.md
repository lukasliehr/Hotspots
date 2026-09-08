# Continuation checkpoint — 8 September 2026

The active user request is to continue until the full original Lean theorem
is verified. This checkpoint records ongoing work; it is not a stop request.

## Verified checkpoint

**Progress: 44.6% — 91 of 204 selected proof units verified.**

- Latest complete unit: `prop:wing-mass-energy`.
- Full remote audit: `2026-09-08T09:43:08.386826+00:00`.
- `lake build HotSpots Showcase` passed (9,297 jobs).
- All 5,786 support declarations passed the axiom audit, allowing only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Original definitions and the exact type of `HotSpots.main` are unchanged.
- **`Showcase.lean` still contains the original `sorry`; its audit reports
  `sorryAx`. Both final conclusions remain to be proved.**
- No build or unverified Lean experiment was pending when this checkpoint
  was written. Use `git log -1` to identify the checkpoint commit.

Read `AGENTS.md`, `IMPLEMENTATION_STATUS.md`, and
`verification/formalization/route-progress.json`. The canonical proof and
exact acceptance conditions are in `blueprint/proofs/detailed_proofs.tex`
and `blueprint/proofs/proof-step-plan.json` (records use `id`).

## Working rules

Compile Lean only remotely via SSH `lukas@lemma.farm`, in
`/home/lukas/HotSpots`, with the existing local wrapper:

```sh
python3 verification/remote_check.py build HotSpots.Foundations.SomeModule
python3 verification/remote_check.py lean verification/formalization/SomeCheck.lean
python3 verification/formalization/check_foundations.py
python3 verification/formalization/progress.py
```

The first two are templates. The full checker builds both roots, checks the
original definitions and target, and audits all imported support declarations.
`progress.py` checks saved hashes and bookkeeping; it is not a proof checker.

- Preserve Lean 4.33.0 and Mathlib
  `db584cd6d46c92f209a44c0f1c829460d327499d`.
- No local compilation, dependency changes, or shared-cache cleanup. Respect
  `/home/lukas/AGENTS.md` on the shared server.
- One build/check at a time; follow its exact process session to completion
  before another sync. Freeze all Lean sources, including new files, during
  a full audit. Local edits during targeted builds are allowed but cannot be
  synced until that build terminates.
- No `sorry`, `admit`, axioms, or support imports of `Showcase`.
- No subagents unless the user or applicable instructions explicitly asks.
- Only complete semantically covered units after a full audit increase the
  count. Update ledger, minimal README, and implementation status together.
- Search existing APIs before adding helpers. All current support modules
  live under `HotSpots/Foundations/` and are imported through `HotSpots.lean`.

## Publication

The user authorized publication to `https://github.com/lukasliehr/Hotspots`
on `main` whenever audited coverage increases by at least five percentage
points. Local branch: `formalization`; remote: `origin`. Never force-push.

This 91-unit checkpoint reaches the publication threshold. Its publication
record is advanced to 91; the next threshold is **102/204 (50.0%)**. The
checkpoint must be committed and pushed `HEAD:main`, then checked against
`git ls-remote`. Inspect Git to distinguish a completed push from an
interruption during that step. The verified HTTPS workaround is:

```sh
git -c http.version=HTTP/1.1 -c http.postBuffer=157286400 push -u origin HEAD:main
git ls-remote origin refs/heads/main
```

Do not change the user's Git configuration or identity. Publish final theorem
completion even if the final interval is below five percentage points.

## Next selected units

1. `lem:wing-odd-rayleigh` (proof near line 5660)
2. `prop:wing-core-compactness` (near line 5700)
3. `thm:wing-spectral-l2`

For the upper limit, approximate the actual odd core eigenfunction in its
weighted graph by ambient smooth compact functions and apply the bounded
odd projection. Each fixed smooth odd function is a full-wing graph test
with zero mean. Its bounded scalar and gradient moments on the fixed
compact wing closure vanish there with the proved geometric wing mass.
Its Rayleigh quotient tends to the core quotient. Apply the actual
first-positive variational bound and then pass through the core smooth
approximation, without interchanging limits. Include eventual boundedness
of the actual wing eigenvalues.

Useful APIs already inspected:

- `ConvexSmoothDensity.lean`: `WeightedSobolev.exists_smooth_graph_approximation`
  supplies ambient smooth compact functions and convergence in the actual
  weighted graph. `hasH1Gradient_test` handles their full-domain weak pairs.
- `CylinderParityProjections.lean`: `weightedOdd` is a continuous linear
  projection; `weightedOdd_reflection` gives oddness. `Involution.odd_of_negated`
  fixes an odd target.
- `CylinderWeightedReflection.lean` and `WeightedOrthogonal.lean` give actual
  scalar and gradient pullbacks and energy preservation.
- `SpectralVariance.lean`: `first_raw_energy_of_integral_zero` and
  `first_energy_of_integral_zero` give the exact variational bound from the
  constructed ordered spectrum.
- `ConvexNeumannSpectrum.lean`: actual `WeightedSobolev.convexSpectrum`, zero
  and first-positive values. Wing domain is open, bounded, convex, nonempty.
- `CoreSpectralDischarge.lean`: `CoreParity.core_spectral_discharge` and the
  detector specialization give the actual unit odd core ground and eigenvalue.
- `CoreParityWeights.lean`: actual `fullWeight`, `probability`, exact
  `fullWeight_density = exp(-CorePotential.potential)`, and reflection symmetry.
  The shifted extension has the same normalized core probability; prove the
  required measure/graph transfer explicitly when connecting these packages.

## Recent verified modules

Units 89 and 90 add actual mixed comparison and both weak affine barriers:
`SlabTraceComposition`, `SlabMixedComparison`, `WingMixedComparison`,
`WeightedSlabFiberGreen`, `SlabAffine`, `GaussianSlabGreen`,
`SlabBarrierComparison`, `GaussianAffineBarrier`, `WingBarrierCoefficient`,
`WingRightBarrier`, `WingReflection`, `WingBarrier`, `WingActualBarrier`.
Their exact semantic mapping is in the ledger.

Unit 91 adds:

- `WeightedIntervalEntrance`: exact weighted transition and entrance bounds.
- `GaussianTailSquare`, `WingFiberMass`: scalar anchored Gaussian tail and
  exact constants `K=2*C+12`, `J=C^2+12*C+2`.
- `WeightedSlabSections`: actual AC fiber representatives with both traces.
- `SlabWingMass`: integrated weighted estimate on arbitrary actual slabs.
- `SlabTraceEstimates`: component trace bounds and equality of restriction
  traces sharing an endpoint; `slab_point_mem_closure`.
- `ContinuousWeightSquare`: integrability of a continuous bounded weight
  times an actual L2 square.
- `WingMassTraces`: actual `coreGraph`, `coreTrace`, `attachingMass`,
  `rightWeight`, `rightGraph`, component representatives, and trace agreement.
- `SlabWeightedTraceBound`: exact two-face bound with `2/A`, `8*A`, weight ratio.
- `SymmetricSlabTrace`, `WingMassReflection`: reflection of actual core traces,
  scalar wing integrals, and axial energies; `reflectGraph_gradient`.
- `WingRightMass`, `WingOuterDomain`: right estimate and exact
  `outerDomain = domain \\ closure core = leftDomain union rightDomain`.
- `WingMassEnergy`: `scalarMass`, `axialEnergyOn`, `gradientEnergyOn`,
  `traceMass`, full `wing_mass_energy`, `core_trace_bound`, and a single
  threshold in `uniform_wing_mass_energy`.
- `WingMassMonotonicity`: mass/axial energy bounds by full scalar/gradient
  integrals and the resulting uniform trace bound.
- `WingProbability`: actual `probabilityWeight`, `probability`, probability
  instance, exact full and subset integral formulas. Reuses `weight_mass`
  from `WingMass.lean` (do not redeclare it).
- `WingMassVanishing`: any family with eventually bounded actual probability
  scalar square and gradient energy has vanishing outer squared norm. Uses
  `Z_ell -> Z_0 > 0` to bound unnormalized quantities and to divide at the end.
- `WingActualMassEnergy`: instantiates all three conclusions with the actual
  constructed shifted core extension.

## Lean implementation cautions

- Avoid broad `rw` over expressions containing the fully constructed weight;
  it can unfold huge terms and hit 800,000 heartbeats. Prove an abstract-weight
  bridge first and apply it with explicit domains. `congrArg`/`congrArg₂` and
  `Eq.trans_le` often transport integrals more cheaply than rewriting.
- Named domain definitions, beta redexes, Pi operations, and instance diamonds
  can make `rw` or `simpa` fail despite apparently identical displayed terms.
  Use explicit `change`, `simp only [Pi.mul_apply, Pi.add_apply]`, or
  `convert ... using 1 <;> first | rfl | ring` as appropriate.
- `Tendsto.congr` expects pointwise equality; `congr'` takes eventual equality.
- `toBaseGraph` representative lemmas are initially under the weighted
  measure; apply `W.ae_iff.mp` before ordinary volume restriction.
- `reflection` integral pullbacks may need explicit `change` to eliminate
  coercions/composition wrappers. Scalar reflection has no sign, whereas
  the axial component of the reflected gradient changes sign.

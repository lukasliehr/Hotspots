# Paused actual heat realization — unit 126

Paused at the user's request on 9 September 2026. These notes supersede the
former active-work notes. Read `../../CONTINUATION_HANDOFF.md` first; resume
proof work when asked by the user. No check session is active.

**Verified checkpoint: 125/204 (61.3%)**, local commit
`28c4275511066b2b3b37602e121b3837d86f6467`. Full audit:
2026-09-08T22:34:36.078137+00:00, 10,661 declarations, 9,841 jobs.
The user subsequently requested publication of all latest work and the handoff.
This published snapshot includes audited checkpoint 125 plus unaudited unit-126
WIP; the next automatic publication threshold is 136. Proof work stays paused.
Everything below is unfinished unit 126 and adds no verified percentage.

## Required result

`thm:actual-neumann-finite-smooth-realization`, canonical proof
`blueprint/proofs/detailed_proofs.tex:9087–9168`, requires every finite joint
space/time order for actual spectral heat with every L2 input on positive
strips, compatible closure representatives, finite Ck extensions, the actual
interior PDE, zero classical normal flux and a bounded-input value bound.
No initial boundary compatibility may be assumed. `SmoothHeatPremise` is
only C4 and does not cover all these conclusions. Next is unit 127,
`cor:actual-neumann-gradient-discharge`.

## Exact build state and first repairs

23 new Lean files are preserved under `HotSpots/Foundations/`, none root
imported yet. `heat-pause-inventory.json` records their hashes. Existing
saved audit hashes still match checkpoint 125; that inventory does not
include these new files. No full audit after 125 has been performed.

21 new modules have passed targeted builds, directly or as dependencies.
The two exceptions are below. Successful targeted logs were overwritten on
each subsequent run, so the success counts in these notes are recorded
session results, not separate permanent receipts. The last failed output
is preserved in `heat-last-check.log`; copy it before overwriting on resume.

Last command (finished, exit 1; former process session 1824 is closed):

```sh
python3 verification/remote_check.py build HotSpots.Foundations.ClassicalDivergence > verification/formalization/heat-last-check.log 2>&1
```

### ClassicalDivergence.lean — targeted build failed

The source contains actual proof attempts, no deliberate holes. First error:

```lean
let e := fun i : Fin d => EuclideanSpace.single i 1
```

Lean infers scalar ℕ and reports `RCLike ℕ`, followed by coordinate-vector
mismatches. First proposed fix, not yet made:

```lean
let e : Fin d → Space d := fun i => EuclideanSpace.single i 1
```

Other diagnostics may partly disappear after that change:

- Line 42: `integral_finsetSum` gives an integral of a pointwise product,
  while `hsum` contains the expanded divergence. Try explicit `change` or
  `simpa only [Pi.mul_apply, g, e] using! ...` as needed.
- Line 68: `simp only [add_mul]` makes no progress. Expose the literal
  residual first:
  `change (∫ x in D, (coordinateDivergence V x + f x) * φ x) = 0`.
- The final `eq_neg_of_add_eq_zero_left (hz hx)` has not been independently
  validated past the earlier errors.

This module proves compact-test integration by parts for continuous
coordinate divergence, then test separation identifies `div V = -f`.
It does not yet calculate the weighted heat PDE.

### SpectralClassicalWeakHeat.lean — never checked

`spaceTimeJet_neumann` is intended to transfer `A.heatLimit_neumann` to the
constructed Ck representative, with source minus the next time jet. It uses
bounded measurable density, the original H1 projection, C1 representative
uniqueness and extension linearity. Potential issues are beta reduction,
AE source agreement and coercions. No claim is made that it compiles.
After the preceding repair/check, run a separate sequential check:

```sh
python3 verification/remote_check.py build HotSpots.Foundations.SpectralClassicalWeakHeat
```

## Map of the 21 modules with successful targeted checks

All paths below omit `HotSpots/Foundations/`. These are targeted results,
not completed units or a unit-126 axiom audit. Abstract helper data is
instantiated by actual constructors from audited units 123 and 125.

### Scalar multipliers and tails

1. **SpectralPolynomialDecay.lean**, namespace `HotSpots.Spectral`:
   `polynomialBound k s = k! / s^k`, `polynomial_exp_le` for `0 < s ≤ t`,
   `heatJetFactor k z t = (-z)^k * exp (-t*z)`, actual derivatives and C∞,
   and `heatJetFactor_power_bound` for extra spectral powers. Uses the
   exponential series without eigenvalue counting.
2. **HilbertFiniteMultiplier.lean**: exact `finite_norm_sq` Parseval;
   `finite_multiplier_norm_sq`, bounds by coefficient sums and `C * ‖f‖`.
3. **HilbertCoefficientTail.lean**: `finiteProjection`, actual
   `coefficientTail = f - finiteProjection`, norm tending to zero, unchanged
   late coefficients and `Ico N M` multiplier bounds by the actual tail.

### Actual arrays and time limits

4. **SpectralFiniteArrays.lean**, namespace `HotSpots.WeightedSobolev`:
   `SpectralArrayData W s r` has actual order-`2*r` eigenvector arrays,
   scalar agreement, a nonnegative bound and the finite spectral-power
   estimate. `.finite` / `.finite_scalar` assemble sums.
   `local_weight_spectral_arrays` constructs the data from the complete
   elliptic theorem; scalar injectivity supplies uniqueness.
5. **SpectralFiniteHeat.lean**: `A.heatJet S k t f`, `A.heatBound k a`,
   `heatJet_deriv`, `heatJet_smooth`, `heatJet_norm_le`, `heatJet_tail_le`,
   and `heatJet_sub` for the exact difference on `Ico N M`.
6. **SpectralHeatArrayLimit.lean**: `A.heatLimit k t f` via `limUnder`,
   uniform Cauchy and convergence on `Ici a`, `0 < a`, norm bounds and
   `heatLimit_deriv` identifying the next signed time derivative.
7. **SpectralHeatArraySmooth.lean**: `heatLimit_contDiffOn` proves C∞ in
   time into each finite array graph; `heatLimit_scalar` identifies its
   scalar part with original `Spectral.heat` using `heat_hasSum`.

### Joint finite-order classical realization

8. **IteratedPartialAlgebra.lean**: `iteratedPartial_append_single`, finite
   leftover order, additivity and scalar linearity of actual spatial jets.
9. **FiniteCkJetOperator.lean**, namespace `WeakArray`:
   `E.jetLinear w hw`, `E.jetEval w hw x` (bounded linear scalar evaluation),
   uniform bounds, `jetEval_contDiff`, and `jetEval_direction` appending a
   coordinate. These evaluate actual `iteratedPartial` of `E.value`.
10. **SpaceTimeJetAssembly.lean**, namespace `ClassicalPDE`: coordinates
    `Option (Fin d)` (`none` = time, `some i` = space), `jetDirection`,
    `jetCovector`, `jetAssemble`, reconstruction, and genuine
    `hasFDerivAt_limit_jets` from uniform coordinate derivative limits.
11. **SpaceTimeSeparatedDerivative.lean**: actual joint derivatives of
    separated products `α(t) * g(x)`.
12. **SpectralSpaceTimeJets.lean**: `finiteSpaceTimeJet` evaluates `heatJet`;
    `spaceTimeJet` evaluates `heatLimit`. Finite-sum formula, joint regularity,
    and `spaceTimeJet_uniform` on `{p | a ≤ p.1}`.
13. **SpectralSpaceTimeDerivatives.lean**: finite time derivative increments
    `k`; spatial derivative appends its coordinate to the word.
14. **SpectralSpaceTimeLimit.lean**: `nextSpaceTimeJet`, actual joint
    continuity and Fréchet derivatives through uniform limits.
15. **SpectralSpaceTimeSmooth.lean**: `spaceTimeJet_contDiffOn` for joint
    order `j` when `w.length + j ≤ K` on the positive cylinder, and agreement
    of time slices with actual spectral heat through extension agreement.
16. **LocalWeightHeatCk.lean**: `local_weight_heat_ck_extension` constructs
    actual joint C^K regularity on the entire positive-time cylinder for
    **every finite K and every L2 input**, representing original
    `Spectral.heat` in original `W.measure`. It invokes the actual regular
    sublevel atlas, `global_ck_extension`, higher-order truncation and actual
    elliptic spectral arrays. Targeted dependency build: **9,102 jobs passed**.
    This does not yet supply all PDE/boundary conclusions of unit 126.

### Actual weak equation and representative bridges

17. **ClassicalNeumannRepresentative.lean**:
    `bounded_contDiff_hasH1Gradient` for C1 functions on bounded open sets;
    `NeumannEquation.contDiff_representative` uses original gradient
    uniqueness and scalar AE equality to transfer the full weak equation.
18. **ContinuousTestSeparation.lean**:
    `continuous_zero_of_test_integrals` identifies a continuous MemLp
    function as zero on the open domain if every actual Sobolev.Test integral
    vanishes. It passed after the earlier work notes had called it unchecked.
19. **WeakArraySobolevOperator.lean**: `oneToGraphValue` from actual
    `FirstWeakArray.exists_original_graph`, exact scalar/norm preservation,
    bounded linear `oneToGraph`, and `toSobolev hD hm` after truncation;
    `toSobolev_scalar` gives the exact scalar identity.
20. **NeumannEquationLimit.lean**: `NeumannEquation.of_tendsto` passes the
    full all-H1-test equation through strong H1 solution and L2 source limits
    for measurable bounded weight. Uses `NeumannData.space_isClosed` and
    `mem_space_iff`, without an additional analytic premise.
21. **SpectralArrayNeumann.lean**: `heatJet_source_scalar`,
    `heatJet_toSobolev`, `heatJet_neumann` for actual finite sums, then
    `heatLimit_neumann` by the preceding limit theorem. Targeted dependency
    build: **9,090 jobs passed**. We can derive classical PDE/flux after
    taking the array limit; proving classical boundary conditions for each
    eigenfunction first is unnecessary.

Together with ClassicalDivergence and SpectralClassicalWeakHeat above,
these are all 23 files in the pause inventory.

## Remaining mathematical construction

1. Finish the two immediate files. For `w = exp (-U)` and spatial C2 `v`,
   calculate `div (w * grad v) = w * (Δv - inner (grad U) (grad v))`.
   Combine divergence identification, the actual weak heat equation and
   the proved time-jet identity to obtain the interior PDE.
2. Derive **zero classical normal flux** from the actual all-tests equation,
   using constructed rectangular fiber integration by parts. No assumed
   trace theorem, divergence theorem or Neumann compatibility premise:
   - `SlabAxialGreen.slab_axial_green_weak` and
     `SlabTrace.slabTrace_of_continuous_rep` provide actual trace/FTC.
   - `RectangleCylinderChart.chart a lo`, `.chart_box`,
     `RectangleWeakChart.chart_weak`, `chart_axial_gradient` and
     `chart_axis_coordinate` transport coordinate rectangles to cylinders.
     `CoordinateRectangles` contains open/convex/bounded/nonempty geometry.
   - Integrate each C1 flux component against a smooth half-box test.
     Compact support kills artificial faces, and the interior PDE cancels
     the source. Use physical-face tests `ζ(y') * χ(y_d)`, `χ(0)=1`;
     continuity and test separation give pointwise zero normal flux.
     Include the zero-dimensional transverse base (physical dimension one).
   - `HalfBoxAxisSwap.axisSwap` swaps zero and last coordinate.
     `ChartNeumannTransport.chart_test` supplies actual full H1 chart tests;
     `ChartJacobian` supplies true J/B and matrix `w(Tx) * B * B*`.
   - Relate the inverse-transposed normal to `grad q` using
     `RegularSublevelChart` / `InwardNormalFrame`, or prove tangent
     annihilation and nonvanishing. Do not assume the normal relation.
3. Prove compatibility and uniqueness across finite-K closure representatives
   using `StatementAudit.continuous_representatives_agree`.
4. Instantiate by `convexSpectrum` to connect generic `Spectral.heat` to the
   actual scalar `neumannHeat`.
5. `FiniteHeatRealization.NeumannRealizationOn.with_bound` already transfers
   actual heat order AE bounds to closure pointwise bounds. Construct the
   full all-finite-order unit and then `WeightedSobolev.SmoothHeatPremise`.
6. Integrate root imports, freeze all Lean sources, run the full remote audit,
   inspect support axioms and unchanged main statement, and count 126 only
   when every conclusion is proved. Then unit 127, after resumption.

`ClassicalPDE.NeumannRealizationOn` in `FiniteHeatRealization` requires C4
near the closed sublevel on the time interval, the directional time-derivative
PDE, the gradient/normal boundary equation and actual `neumannHeat`
representation. `FiniteHeatRealization` quantifies over positive closed
strips contained in open time intervals. `SmoothHeatReduction` states
`SmoothHeatPremise`; inspect the exact hypotheses before instantiating.

Useful APIs: `NeumannEquation` is the full all-H1-test identity in
`ChartNeumannTransport`; `.congr` is in `WeightedNeumannEquation` and
`.congr_weight` in `PositiveSmoothWeightExtension`.
`memLp_of_continuousOn_closure` is in `SlabAffine`;
`hasH1Gradient_of_contDiff` in `SmoothGradient`;
`Sobolev.hasH1Gradient` and `scalarMap_injective` in `DomainSobolev`;
`WeakPartial.ae_eq_of_test_integrals` in `WeakTestDerivatives`;
`BoundaryPDE.coordinate_gradient_sum` in `BoundaryFluxEquation`.
`W.toBase_ae ℝ f` and `W.ae_iff` transfer base/weighted AE;
`W.measurable.coe_nnreal_real.aestronglyMeasurable` and `W.upper_bound`
supply density facts.

## Lean pitfalls

- Type the local coordinate basis as `Fin d → Space d`.
- `partial` is reserved; use `finiteProjection`.
- `Real.pow_div_factorial_le_exp` takes explicit real x, positivity, then k.
- For multiplier calculus expose literal lambdas with `change`; prove the
  scalar derivative identity separately. Broad `convert` creates many
  topology-instance goals.
- `HasDerivAt.fun_sum` handles literal lambda sums; `.sum` handles sums of
  functions. The finset argument is `u`, not `s`.
- `using!` resolves many measure/Lp/Pi/topology instance diamonds. Expose
  beta-reducible expressions with `change` / `dsimp only` before `rw`.
- Avoid global `simp [mul_comm]` over huge weighted types; isolate scalar
  identities to avoid `acLt` heartbeat timeouts.
- Product-domain CLM ext: `apply ContinuousLinearMap.ext; intro p`;
  `ext p` can select specialized product extensionality.
- `Prod.fst_sum` / `Prod.snd_sum` are not always simp defaults.
- Uniform metric convergence uses `dist (limit, approximant)`; orient jet
  evaluation difference bounds the same way.
- Finite order below infinity: explicit
  `ENat.natCast_le_of_coe_top_le_withTop le_rfl j`. Cast natural subtraction
  `((m - 1 : ℕ) : ℕ∞ω)`, not subtraction after coercion.
  `ContDiff.differentiable` expects nonzero order.
- `open scoped NNReal` for `ℝ≥0`, otherwise parsing may become a comparison
  on `Type`.
- Rewrite entire sequence equalities under `TendstoUniformlyOn` with
  `rw [funext he]`. For composed `Tendsto`, use `.congr (fun N => he N)`;
  aggressive `dsimp` can erase the needed scalar-map pattern.
- In `WeakArraySobolevOperator.mkContinuous`, expose
  `‖oneToGraphValue A‖ ≤ 1 * ‖A‖` before rewriting. The current heartbeat
  limit 800,000 passed; the earlier 200,000 attempt timed out.
- Product derivative `h₁.mul h₂`: change to the literal lambda before
  rewriting `h.fderiv`. `HasDerivAt.comp_hasFDerivAt` produces `a' • fst`,
  not the alternate `smulRight` expression definitionally.
- Search `rg --files` before guessing module names. Guessed files
  `Foundations.lean`, `GraphHilbert`, `L2Restriction`, `ZeroWeakArray`,
  `FormSpectrum`, `FormParseval`, `CkRealization`, `BoundedWeight` and
  `SlabTraceAgreement` do not exist.

No Lean edits, local compilation, dependency changes, new holes or full audit
were performed during the pause. Preserve the pinned environment and both
original main conclusions when resuming.

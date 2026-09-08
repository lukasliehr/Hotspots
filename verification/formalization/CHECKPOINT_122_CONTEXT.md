# Continuation checkpoint — 8 September 2026

The active user request is to continue until the full original Lean theorem
is verified. This checkpoint records ongoing work; it is not a stop request.

## Verified checkpoint

**Progress: 59.8% — 122 of 204 selected proof units verified.**

- Latest complete unit: `lem:local-weak-difference-quotients`; previous unit is `cor:gradient-smooth-reduction`.
  `CoreVarianceRate` is also audited, but lies outside the selected route.
- Full remote audit: `2026-09-08T19:34:52.666239+00:00`.
- `lake build HotSpots Showcase` passed (9,638 jobs).
- All 8,843 support declarations passed the axiom audit, allowing only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Original definitions and the exact type of `HotSpots.main` are unchanged.
- **`Showcase.lean` still contains the original `sorry`; its audit reports
  `sorryAx`. Both final conclusions remain to be proved.**
- The audited checkpoint is commit `e12d595`. Subsequent unit-123 work is
  uncommitted and not yet covered by a full audit; see the work record below.

Read `AGENTS.md`, `IMPLEMENTATION_STATUS.md`, and
`verification/formalization/route-progress.json`. The canonical proof and
exact acceptance conditions are in `blueprint/proofs/detailed_proofs.tex`
and `blueprint/proofs/proof-step-plan.json` (records use `id`).

## Current continuation

Unit 122 is now complete and fully audited in 61 new modules. The exact
semantic receipt is in `verification/formalization/route-progress.json`.
`verification/formalization/LOCAL_WEAK_WORK.md` records the resulting APIs.
The active unit is `lem:finite-box-extension-embedding`. Its ongoing work is
recorded in `verification/formalization/FINITE_EXTENSION_WORK.md`. Positive
normal translation and interior mollification of every finite derivative,
explicit Vandermonde reflection coefficients, matching smooth jets, actual
weak gluing, the axial change of variables, and bounded finite-array reflection
have targeted remote checks. Literal half-box transport and compact zero
extension are being connected. Repeated coordinate fundamental theorems for
the high-order bound and finite chart partitions remain. No part of this unit
is counted yet. Continue until both original conclusions of `HotSpots.main`
are fully verified.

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

## Completed radial pullback and next work

`Barrel.radial_pullback` constructs g, A, and B on the actual normalized
profile measure, proves local weak derivatives on every slab ε<s<1, and
proves a.e. reconstruction, squared norm, mean, and exact energy identities.
`radial_projected_approximation` projects ambient compact smooth approximants;
their profiles are smooth in s on all of R and all three classes converge.
`profileDerivative_energy_tendsto` supplies strong-limit energy stability.
`BaseWeight.normalized_profile_hypotheses` supplies actual probability
normalization, base-probability invariance, and convex density discharge.
The ledger lists all 35 supporting modules. All are fully audited.

The radial density estimates are now complete in twelve new modules, listed
in the ledger. `graphProfile_average_weak` and `_jensen` give the actual H1
average and its gradient bound. `graphProfile_variance_integral` gives the
exact 4/p^2 integral estimate. `graphProfile_A_energy` and
`graphProfile_variance_energy` give the exact energy/(1-a) and 8*T/p bounds
for radial graph classes. The proof uses compact smooth approximation,
actual transverse weak tests with axial cutoffs, dominated endpoint limits,
and the exact energy coercivity. No assumed regularity of limit sections.

The conditional spectral argument is complete in fifteen new modules listed
in the ledger. `Barrel.RadialSpectralFamily.spectral_limit` gives eigenvalue
convergence, eventual simplicity, and existence of an oriented unit family
with weighted and ordinary L2 convergence. Its actual averages and all
estimates are constructed; radiality is deduced from the angular gap.
`oriented_average_tendsto` handles every oriented unit family. Compactness,
signed limits, common subsequences, changing pairings, and eventual nonzero
correlation are proved without assuming their conclusions.

The actual spectral discharge is complete in twelve new modules listed in
the ledger. `PolynomialBase.actual_barrel_spectral` constructs an actual
spectral limit from fixed convex potential data, simple base eigenspace and
2*T*lambda<1. The actual lifted test, centered variance limit and Rayleigh
upper bound are proved. `SpectralTail` contains every dimension start+j;
its three tail bounds are constructed. `every_first_radial` uses arbitrary
original first Neumann eigenfunctions. `actual_first`, `actual_simple` and
`actual_oriented_limit` give the original unweighted conclusions and limits.
The compact `SpectralLimitData` packages the conditional conclusions with
abstract weights. Avoid converting finrank between expanded constructed
weights: this caused 800k timeouts. `Barrel.simple_of_form` applies directly
to the abstract family weight and resolves the final simplicity bridge.

The interval-zero unit is complete in `IntervalTestPrimitive` and
`IntervalZeroDerivative`. `RealLine.compact_zero_test_primitive` puts the
entire closed support of the primitive inside the interval, and
`locallyIntegrable_eq_const_of_zero_derivative` uses arbitrary locally
integrable data and the open-set fundamental lemma.

The bounded-gradient representative unit is complete in six modules listed
in the ledger. `Sobolev.bounded_gradient_representative` gives exact L-Lipschitz
closure existence, a.e. identification, continuous closure uniqueness, and
unweighted/all bounded-positive-weight essential norm identities. Its
approximation actually uses compact smooth cutoffs, equal to one on a fixed
thickening; `eventually_mollify_cutoff_eq_nhds` gives local equality with the
original mollifiers, including gradient equality. Graph convergence retains
t*L<=L. `ConvexUniformCauchy` proves the local-volume contradiction and
uniform Cauchy convergence, and `UniformL2Limit` proves the actual L2 limit.

The inner-domain limit unit is complete in `InnerDomainPointwiseLimit` and
`InnerDomainLipschitzLimit`. `weighted_lipschitz_limit` gives exact L and M
bounds and unique closure identification from zero-extension L2 convergence.
The local-ball contradiction proves pointwise Cauchy convergence, then
bounded dominated convergence identifies the class. No weak gradient of a
zero extension is used. Fixed-domain variants include raw representatives.

The smooth convex potential unit is complete. `GlobalConvexExtension`
uses the compact-minimum extension and a closed two-point inequality to
extend convexity to the closure. `CompactLipschitzExtension` now imports
only original definitions/Mathlib. `ConvexMollification` integrates the
Lipschitz and convexity inequalities for the actual probability kernel.
`SmoothConvexPotential.exists_smooth_convex_approximation` constructs the
canonical radius-epsilon smooth approximant with exact L*epsilon global
error and exp(L*epsilon)-1 relative weight error, which tends to zero.

The weak-subsequence unit is complete in five modules listed in the ledger.
`HilbertRationalDensity` constructs the countable dense rational span.
`HilbertWeakSubsequence` proves weak extraction through Riesz and one fixed
sequentially compact dual ball, norm liminf and weak-plus-norm convergence.
`L2CoordinateBasis` proves the exact lift/projection identities and the
orthonormality and completeness of scalar basis times coordinate vectors.
`HilbertProductBasis` takes the union in the two orthogonal factors.
`WeightedAmbientWeakCompactness.ambientBasis` uses the actual scalar spectrum;
`scaled_weak_subsequence` handles sqrt(h) gradient scaling.

The inner-domain resolvent unit is complete in nine modules listed in the
ledger. `InnerDomain.actual_inner_resolvent_convergence` gives the actual
restricted weight and full-sequence scalar-error squared plus h times gradient
error squared limit. `restrictedZeroStep_*_ae` identify the literal indicators
of the actual resolvent components. `WeightedDualTest` explicitly divides
compact tests by the density and proves the weighted pairing. Compact supports
are eventually inside the inner domain; the limit is an actual weak graph pair.
Every full graph test is restricted, dominated convergence passes its equation,
and uniqueness identifies the full Neumann resolvent. Self-testing supplies
both the common norm bound and norm convergence. The argument is applied to
every subsequence, without nestedness or any weak derivative of a zero extension.

The smooth convex exhaustion unit is complete in ten modules listed in the
ledger. `ConvexExhaustion.exists_canonical_smooth_exhaustion` returns the actual
center, positive radius and `SmoothInnerExhaustion`, with its q and c equal to
the canonical translated functions. `scale j=1/(8*(j+1))`; `smoothedGauge` uses
radius r*scale, `defining` adds scale*norm^2 and `level=1-2*scale`. All sublevel
geometry and eventual compact containment are proved without symmetry or
nestedness. `supporting_gradient` uses the line secant/derivative limit.
`NormalCoordinates.linearEquiv` is the explicit tangent-kernel times real
coordinate equivalence; `scalarEquiv_inverse` gives the reciprocal. The normal
partial of `joint` is gradient norm. `regular_level_graph` applies the smooth
implicit function theorem. `SmoothInnerExhaustion.local_graph` applies at
every boundary point. Translation back is fully proved.

The convex parabolic comparison unit is complete in eight modules listed in
its ledger entry. `ClassicalPDE.convex_parabolic_comparison` proves the full
closed-cylinder bound for bounded nonempty smooth convex regular sublevels.
It uses the actual Mathlib Laplacian, `open Laplacian` for notation Delta.
`CylinderRegularity` consists of cylinder continuity, spatial C2 at each point,
and `HasDerivWithinAt` in time on the closed interval. Thus one-sided endpoint
derivatives suffice. `terminal_max_time_nonneg` keeps the left derivative.
`ScalarExtremum` proves secant tests and the second-derivative test by MVT.
`SpatialExtremum.line_second_derivative` identifies actual Hessian evaluations;
`maximum_gradient_zero` and `maximum_laplacian_nonpos` give the spatial tests.
`ConvexNormalGeometry` proves the supporting normal, exact inner-ball lower
bound, actual inward normal derivative/curve and boundary maximum sign.
`QuadraticParabolicBarrier` computes exact radius-square and barrier derivatives.
`ParabolicStrictification.strictify_residual` gives <=-epsilon for C=2d+2KR+1;
`strictify_normal` gives the negative outward sign. The compact maximum proof
and epsilon limit are complete. `ConvexSublevelGeometry` generalizes closure
and frontier identities to an arbitrary interior point, and the final wrapper
constructs the needed balls. No parabolic maximum principle is imported.

The smooth Neumann Bernstein unit is complete in 22 modules listed in the
ledger. `smooth_neumann_bernstein_on_closure` gives exactly M/sqrt(2*t).
`bernstein_of_local_extensions` allows different smooth extensions on each
positive strip; actual terminal gradients agree by closure equality and
unique differentiability of a nonempty open convex domain. Coordinate
third-partial commutation and product identities yield the exact Bochner
identity and identify actual gradient/Laplacian. Centered convex differences
give Hessian nonnegativity. The implicit-function tangent curve and the
actual derivative of the normalized normal give the exact Neumann boundary
formula and sign. The auxiliary H=(time-s)*norm(gradient v)^2+v^2/2 satisfies
the proved comparison theorem, then s decreases to zero. The smooth solution
is supplied; no existence or time-zero compatibility is claimed.

The uniform Euler unit is complete in five modules listed in the ledger.
`Spectral.eulerError` is the actual supremum over x>=0, indexed by n+1
steps. `eulerError_step_count` identifies the literal N-step supremum,
and `eulerError_step_count_tendsto` gives its zero limit. Both logarithmic
bounds are proved by their derivatives. The compact estimate is exactly
exp(R^2/(2*N))-1; the monotone tail tends to 2*exp(-R). The proof chooses
R first, then N. `Variational.eulerApprox_uniform_bound` applies the actual
diagonal Parseval bound; `stepResolvent_uniform_euler` handles literal
positive N. `neumannHeat_uniform_euler` instantiates the actual weighted
Neumann spectrum. Every bound uses the same domain-independent scalar error.

The changing-weight resolvent unit is complete in nine modules listed in
the ledger. `weight_resolvent_bound` gives the exact 2*delta/(1-delta)
square-root integral estimate. `changedStep_residual_integral` retains
exactly (w_prime-w)*((f-u)*e-h*inner(gradient u,gradient e)). The actual
variational identities, self-testing and weighted product Cauchy-Schwarz
are proved, including zero-norm division handling. `changedStep` is the
actual primed resolvent transported to the base L2 space; `changedStepLift`
is its actual base weak graph. `changedStep_difference_opNorm` gives the
single-step operator error. `changedStep_iterate` identifies every power
with conjugation of the primed power. `weight_resolvent_power_bound` proves
the common sqrt((1+delta)/(1-delta)) operator bound for all powers.
`BoundedWeight.changeL2` has inverse, representative, pairing and squared
norm comparisons. `relativeDensity_close_iff` converts the original ratio.

The two heat-stability statements are complete in nine modules listed in
its ledger entry. `InnerDomain.actual_inner_heat_convergence` gives strong
L2 convergence of the actual zero-extended inner heat; `extendedHeat_ae`
identifies its indicator representative. `actual_weight_heat_convergence`
gives operator norm convergence of the actual changed heat from the original
a.e. ratio bound. Exact noncommutative telescoping, smaller-space cancellation,
fixed-power convergence, converted primed Euler errors and the common scalar
error prove the two separate limits. No matching eigenbases or pointwise
convergence is assumed.

The conditional gradient reduction is complete in eight modules listed in
its ledger entry. `SmoothHeatPremise` is the exact explicit hypothesis for
finite-C4 strip realization of the actual spectral heat, with actual heat
and Neumann equations and a.e. identification. It does not assume a value
bound; `NeumannRealizationOn.with_bound` proves it from heat contraction.
`finite_realization_lipschitz` applies Bernstein and convex mean value.
`smooth_potential_heat_lipschitz` constructs the canonical inner exhaustion
at fixed smooth potential. `convex_potential_heat_lipschitz` then constructs
the actual smooth exponential weights and applies the fixed-domain limit.
`ClosureLipschitz.unique` gives unique closure representatives.
`neumannHeatLift` is the actual spectral form lift; `convex_heat_gradient_reduction`
identifies its weak gradient and proves the exact essential norm bound.
`actual_neumann_eigen_memLp_top` removes probability normalization from the
Nash bound by the actual weak eigenfunction equivalence. The actual spectral
heat identity and `eigen_gradient_coefficient` give the sharp sqrt(e*lambda)
constant in `actual_eigen_gradient_reduction`. Zero eigenvalue is separately
constant by `actual_neumann_zero_constant`. No smooth existence is asserted.

Continue with `lem:local-weak-difference-quotients`, then the finite-box
extension/embedding, boundary H2 and finite elliptic regularity units.
Work on this unit is now in progress; see `verification/formalization/LOCAL_WEAK_WORK.md`.
The unit requires finite
arrays of distributional coordinate derivatives, closed test identities,
completeness/uniqueness/commutation and the order-one graph identification;
AC slices, difference bounds/convergence and their weak-subsequence converse;
finite cutoff product and triangular graph chain rules; and admissible
half-box tests meeting only the physical flat boundary. Read the exact
acceptance conditions and proof in proof-step-plan.json before proceeding.
Reuse `DomainSobolev.Test`, `graph_isClosed`, `L2Translation`, `L2Sections`,
`Cylinder.weak_pair_sections`/`ac_sections`, `RealLine.exists_ac_representative`,
and `HilbertWeak.exists_weak_subsequence` where applicable.

Useful remotely read Mathlib APIs:
- `IsLocalMaxOn.hasFDerivWithinAt_nonpos` with posTangentConeAt;
  `IsLocalMax.fderiv_eq_zero`, `.hasFDerivAt_eq_zero`, `.deriv_eq_zero`.
  No ready second-derivative maximum sign lemma was found yet.
- `ConvexOn.le_slope_of_hasDerivAt` in Convex/Deriv.lean, used by our
  supporting_gradient. It explicitly takes a right secant limit.
- Mathlib has `InnerProductSpace.instLaplacian`, notation `Laplacian.laplacian`/Delta,
  in Analysis/InnerProductSpace/Laplacian.lean, defined by the trace of the
  tensor second derivative. `laplacian_eq_iteratedFDeriv_orthonormalBasis`
  computes its coordinate sum; C2 addition, subtraction, scalar multiplication
  and continuous-linear-map composition rules are available. No norm-square
  or maximum sign formula was found. It may be simpler to define coordinate
  partials and the finite sum, then prove agreement if needed by later APIs.
- For C2 functions, a second-derivative sign at a local maximum can be proved
  from Taylor/second differences or from a local positive-second-derivative
  contradiction. Check Mathlib before adding helpers.
- `NormalCoordinates.unitNormal_norm`, `inner_unitNormal`, `regular_level_graph`.
- `fderiv_comp_sub` gives exact gradient translation; an explicit `change`
  to the lambda is useful before rewriting partially applied definitions.
- `Homeomorph.addRight (-a)` supports `preimage_closure`, `preimage_frontier`,
  `isCompact_preimage`; its application is definitional, with no
  `Homeomorph.addRight_apply` lemma. Use `change` then `sub_eq_add_neg`.

## Publication

The user authorized publication to `https://github.com/lukasliehr/Hotspots`
on `main` whenever audited coverage increases by at least five percentage
points. Local branch: `formalization`; remote: `origin`. Never force-push.

The 113-unit checkpoint is published on main and its remote SHA was verified:
`f9ac0862670049306f066241bfb095ae757d3bb1`. Later local checkpoints need not yet
be published until the threshold below.
The next publication threshold is **124/204 (60.8%)**. The verified HTTPS workaround is:

```sh
git -c http.version=HTTP/1.1 -c http.postBuffer=157286400 push -u origin HEAD:main
git ls-remote origin refs/heads/main
```

Do not change the user's Git configuration or identity. Publish final theorem
completion even if the final interval is below five percentage points.

## Next selected units

1. `lem:local-weak-difference-quotients`
2. `lem:finite-box-extension-embedding`
3. `lem:neumann-boundary-h2`
4. `prop:neumann-elliptic-finite-regularity`

Core compactness is complete. See the ledger for exact semantic evidence.
New modules: `FormEnergyLowerSemicontinuity`, `CompactFormSubsequence`,
`WingCoreRestriction`, `WingCoreCompactnessBasic`, `WeightedSubsetIntegrals`,
`WingOuterPairings`, `WingCorePairings`, `WingCorePairingLimits`,
`WingCoreCompactness`, `WingActualCoreCompactness`.
`WingMassVanishing.wing_mass_vanishing_along` now supports independent graph
families along arbitrary stiffness filters. The original theorem is preserved.
`Wing.CoreCompactness` packages compactness, unit/mean preservation and common
subsequence orthogonality. `shifted_core_compactness` and
`actual_wing_core_compactness` supply the actual core and shifted extension.

`Wing.core_compactness_unit` returns the actual graph limit, a strictly
increasing subsequence, strong scalar convergence, energy convergence to the
original full sequence of core energies' liminf, the energy lower bound, unit
scalar norm and mean zero. It assumes a uniform nonnegative probability norm
and gradient energy bound. `core_compactness_orthogonal` extracts twice to
preserve both scalar limits on the same subsequence; full pairings need only
tend to zero. It does not assert simultaneous realization of both families'
original energy liminfs, which need not be possible.

The spectral L2 unit is now complete. New modules are
`FormRayleighEquality`, `WeightedProbabilityEigen`, `CoreRayleighEquality`,
`WingEigenProbability`, `WingEigenCluster`, `WingSpectralLimit`, and
`WingActualSpectralLimit`. `Wing.SpectralLimit` packages convergence of the
actual full first eigenvalues and the two signed core limits for every unit
first-eigenfunction sequence. `actual_wing_spectral_l2` supplies the actual
shifted extension and core spectral data in the required parameter order.
`Variational.rayleigh_equality_eigen` uses coefficient-energy series;
`unit_eigen_eq_or_neg` uses the actual finrank-one eigenspace.

Eventual wing simplicity, oddness and orientation are now complete.
`WingActualOrientedLimit.actual_wing_simple_odd` discharges the actual
parameters and constructs `Wing.OrientedLimit`: eigenfunctions, probability
unit norms, eventual simplicity/oddness, strict a.e. half signs, unique positive
orientation, full-family core L2 convergence and varying-probability L2
convergence to the scalar zero extension. See the ledger for all 19 modules.
`WingCoreReflection` supplies a scalar L2 reflection and its compatibility
with actual core restriction. `CylinderOddFirstGround` identifies the lowest
mixed eigenvalue from full firstness and constructs the signed ground.
`WingZeroExtensionDistance.zeroExtensionDistance_square` proves the exact
core-error plus outer squared norm identity. The zero extension is only L2.

The changing-density unit is complete. Six modules are
`L2IntegralEstimates`, `DensityPerturbation`, `ChangingDensityComparability`,
`ChangingDensityLimits`, `WeakEnergyLowerLimit`, and `VaryingDensities`.
`DensityPerturbation.uniform_strong_limits` gives both changing means,
both squared norms and pairings directly from the actual L-infinity error.
`uniform_comparability` gives eventual density bounds 1/2 and 3/2, membership
equivalence and norm bounds. `uniform_boundedness` transfers boundedness.
`uniform_weak_energy` uses the actual Mathlib weak topology and nonnegative
Lebesgue energy integrals with an ENNReal liminf, including infinity.
`HilbertLimit.lower_energy` uses the affine supporting squared-norm bound
and a density error tending to zero, avoiding a finite-liminf assumption.

The barrel energy and radial-moment unit is complete in `BarrelEnergy`
and `BarrelRadialMoments`. `Barrel.energy_decoupling` has the exact coefficient;
`Barrel.beta p` is `Polar.ballRadialProbability p 1`, with proved density
identities on both Ioo and Icc, mass one, first moment p/(p+1), and deficit
moment 1/(p+1). Barrel geometry is now complete in `BarrelGeometryBasic`,
`BarrelClosure`, and `BarrelGeometry`. The latter defines actual Euclidean
`Barrel.coordinates k p` and `Barrel.domain p D R`; it proves all original
bounded convex domain predicates and exact entire closure/frontier formulas.
The product helpers use a relative continuous positive concave radius.

The radial inequality is complete in `BarrelRadialRestriction`,
`BarrelRadialGreen`, `BarrelRadialFiniteBound`, and `BarrelRadialLimit`.
The exact finite identity retains -a^p*H(a)^2, then Cauchy-Schwarz and
integrable endpoint convergence give 4/p^2. `radial_variance_of_integrable_energy`
uses only local AC away from zero, scalar L2 and the required weighted
energy integrability. `radial_variance_of_representative` transfers the
result through an actual AC representative and identified derivative.
`RealLine.endpointSequence` and `integral_Ioo_endpoint_tendsto` were reused.

The general Rayleigh equality unit is complete in `MeanZeroRayleigh` and
`WeightedMeanZeroRayleigh`. The symmetric bilinear form quadratic is varied
inside the mean-zero domain, then arbitrary tests are centered. The actual
weighted graph criterion uses the probability constant, mean and gradient
bilinear form. No compact spectrum is assumed.

`ExtremaLimits` proves compact attained signed maximum stability, its
specialization to the unchanged maxOn, and positive-denominator quotient
convergence with the explicit quantitative estimate. `CoreVarianceRate`
proves the exact C_*/sqrt(n) common error for the actual anisotropic
coefficients, using A=4 and L=16*K^2 in the core construction. The rate
corollary is not in ready-route.json and must not increase its 204-unit count.

The barrel weights unit is complete in nine modules: `BarrelLogBounds`,
`NormalizedRatioBounds`, `CompactProbabilityDensity`, `BarrelWeights`,
`BarrelRadius`, `BarrelCoordinates`, `BarrelFiberVolume`, `MeasureProbabilityMap`,
and `BarrelMarginal`. `normalized_weight_ratio_uniform` is actual uniform
convergence on the closed base; `normalized_densities_probability` verifies
both positive probability normalizations. `radius_lipschitzOn` gives the exact
factor. `coordinates_preserving` proves volume preservation of the existing
Euclidean block coordinates. `domain_fiber_volume` is the actual Euclidean
ball-volume pushforward, and `uniform_radius_marginal` cancels the scale in
actual normalized barrel volume, obtaining exactly w_p/integral(w_p).

The spherical projection unit is complete in 33 modules listed in the ledger.
`angularProjection` is the actual scalar L2 projection and
`angularVectorProjection` is the gradient-field projection. Both are
orthogonal contractions. `angularIntegral_gradient` gives the exact base
and radial components away from the axis; `angularIntegral_hasH1Gradient`
and `weightedVolume_axis_null` handle the weak derivative across it.
`angularDenseFormProjection` is the general H1 map with the stated
`WeightedSobolev.SmoothGraphDensity` premise. `barrel_smoothGraphDensity`
discharges that premise on actual convex barrels. `angularFormProjection`
is a parallel convenience wrapper for actual bounded convex barrels.
Both have energy orthogonality, exact energy splitting, contraction and
idempotence. `angularDenseFormProjection_gap` and `angularFormProjection_gap`
give exactly (p-1)/Rstar^2 for all H1 classes, including p=1.
`fiberSlice_gap`, `integrated_angular_gap` and `smooth_angular_gap` implement
the sphere Poincare, physical-radius integration and actual L2 steps.
`BaseWeight.normalized` constructs the actual probability normalization;
`smoothGraphDensity_transfer` transfers density between bounded positive weights.

Angular exclusion is complete in `FormProjectionEigen`, `BarrelAngularExclusion`,
`BarrelAngularThreshold`, `BarrelRadiusConvex`, and `BarrelEventualRadiality`.
The actual remainder is an unrestricted weak test; its energy identity and
strict gap force it to vanish. Both graph and distributional eigenfunction
versions, including commutation, are proved. `angularThreshold_eventual_separation`
gives d=1/(2*T)-lambda>0 and the positive d/3 margin. Real limsup results
retain the mathematically necessary bounded-under condition; the extended
nonnegative limsup versions have no additional boundedness hypothesis.
The actual polynomial radius supplies concavity, positivity, upper scale
and convex smooth density. `eventual_radial_eigenspace` quantifies over every
eigenfunction at each family eigenvalue, without assuming simplicity.

Next construct the radial profile L2 isometry for (x,s) with s=|w|/R(x),
prove both probability normalizations and the exact gradient energy identity.
Use projected ambient smooth approximants and Rademacher for the Lipschitz
radius. Identify limiting local weak derivatives away from s=0 by closedness.
Existing physical polar measure is `weightedPhysicalMeasure`; beta is
`Barrel.beta p` with the exact p*s^(p-1) density. Fixed real scaling can use
`Real.smul_map_volume_mul_left` / `Real.map_volume_mul_left`; general
fiberwise change of variables may be proved using product integration.
Do not evaluate arbitrary L2 representatives on a fixed angle.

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

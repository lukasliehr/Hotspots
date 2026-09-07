# Proof-task index

Each node has its complete statement and proof route in the TeX and tasks.json. The ordering below is topological for the declared dependency graph; it is not a promise that blocked prerequisites are available. Proposed names are not Lean declarations.

## def:domain — Domains and weighted weak eigenfunctions

- Proposed file: HotSpots/Definitions.lean
- Proposed declaration/group: context specification; see CONTRACTS.md and REUSE.md
- Status: context_specification_not_a_ready_theorem; paper status D
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 102
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## def:heat — Heat, representatives, and normalizations

- Proposed file: HotSpots/Definitions.lean
- Proposed declaration/group: context specification; see CONTRACTS.md and REUSE.md
- Status: context_specification_not_a_ready_theorem; paper status D
- Statement dependencies: def:domain
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 131
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## def:ratios — Signed ratios

- Proposed file: HotSpots/Definitions.lean
- Proposed declaration/group: context specification; see CONTRACTS.md and REUSE.md
- Status: context_specification_not_a_ready_theorem; paper status D
- Statement dependencies: def:domain, def:heat
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 147
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## input:sobolev — Sobolev forms on domains

- Proposed file: HotSpots/Foundations/DomainSobolev.lean
- Proposed declaration/group: HotSpots.Foundations.DomainSobolev.sobolev
- Status: blocked_by_known_unsupported_interface; paper status A
- Statement dependencies: def:domain
- Proof dependencies: none
- Known unsupported prerequisites: input:sobolev
- Statement location: src/content.tex; original source line 204
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## input:spectral — Spectral realization and principal eigenfunctions

- Proposed file: HotSpots/Foundations/NeumannSpectrum.lean
- Proposed declaration/group: HotSpots.Foundations.NeumannSpectrum.spectral
- Status: blocked_by_known_unsupported_interface; paper status A
- Statement dependencies: none
- Proof dependencies: input:sobolev
- Known unsupported prerequisites: input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 218
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:baseline-root — Existence and bounds for the scalar root

- Proposed file: HotSpots/Core/IntervalCalculations.lean
- Proposed declaration/group: HotSpots.Core.IntervalCalculations.baseline_root
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:baseline-ode — Verify the explicit ODE and its boundary values

- Proposed file: HotSpots/Core/IntervalCalculations.lean
- Proposed declaration/group: HotSpots.Core.IntervalCalculations.baseline_ode
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: helper:baseline-root
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:baseline — Baseline mixed spectral data

- Proposed file: HotSpots/Core/IntervalSpectrum.lean
- Proposed declaration/group: HotSpots.Core.IntervalSpectrum.baseline
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: none
- Proof dependencies: input:spectral, helper:baseline-root, helper:baseline-ode
- Known unsupported prerequisites: input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 684
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Supply the one-dimensional regularity and boundary identification
linking the explicit ODE solution to the weak mixed eigenproblem.
The positivity characterization must be available before using it.

## helper:time-choice — Heat-time selection as a scalar lemma

- Proposed file: HotSpots/Assembly/Arithmetic.lean
- Proposed declaration/group: HotSpots.Assembly.Arithmetic.time_choice
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:time-selection — Heat-time approximation to the optimal exponent

- Proposed file: HotSpots/Main.lean
- Proposed declaration/group: HotSpots.Main.time_selection
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: none
- Proof dependencies: lem:baseline, helper:time-choice
- Known unsupported prerequisites: input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 2034
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## def:times — Admissible heat times

- Proposed file: HotSpots/Core/TransverseHeat.lean
- Proposed declaration/group: context specification; see CONTRACTS.md and REUSE.md
- Status: blocked_by_known_unsupported_interface; paper status D
- Statement dependencies: lem:baseline
- Proof dependencies: none
- Known unsupported prerequisites: input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 1075
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## def:clip — Fixed scalar data and balls

- Proposed file: HotSpots/Core/Clipping.lean
- Proposed declaration/group: HotSpots.Core.Clipping.clip
- Status: candidate_for_api_check_and_formalization; paper status D
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 382
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:detector — A detector for Gaussian mixtures

- Proposed file: HotSpots/Core/Detector.lean
- Proposed declaration/group: HotSpots.Core.Detector.detector
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:clip
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 435
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## def:statistics — Empirical statistics and hot/cold regions

- Proposed file: HotSpots/Core/Statistics.lean
- Proposed declaration/group: HotSpots.Core.Statistics.statistics
- Status: candidate_for_api_check_and_formalization; paper status D
- Statement dependencies: lem:detector
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 481
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## def:core — Cutoff and core potential

- Proposed file: HotSpots/Core/Potential.lean
- Proposed declaration/group: HotSpots.Core.Potential.core
- Status: candidate_for_api_check_and_formalization; paper status D
- Statement dependencies: def:statistics
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 618
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:empirical-derivatives — Derivatives of a finite empirical average

- Proposed file: HotSpots/Core/Statistics.lean
- Proposed declaration/group: HotSpots.Core.Statistics.empirical_derivatives
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:clip-definition — Scalar clipping with independent parameters

- Proposed file: HotSpots/Core/Clipping.lean
- Proposed declaration/group: HotSpots.Core.Clipping.clipScalar
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:h-regularity — Regularity and convexity of the excess function

- Proposed file: HotSpots/Core/Statistics.lean
- Proposed declaration/group: HotSpots.Core.Statistics.h_regularity
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: helper:clip-definition
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:statistics — Derivative and expectation bounds

- Proposed file: HotSpots/Core/Statistics.lean
- Proposed declaration/group: HotSpots.Core.Statistics.statistics
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:statistics
- Proof dependencies: helper:empirical-derivatives, helper:h-regularity
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 498
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:core-derivatives — Cutoff margins and derivative bounds

- Proposed file: HotSpots/Core/Potential.lean
- Proposed declaration/group: HotSpots.Core.Potential.core_derivatives
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:core
- Proof dependencies: lem:statistics
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 638
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:core-convex — Convexity of the actual core

- Proposed file: HotSpots/Core/Potential.lean
- Proposed declaration/group: HotSpots.Core.Potential.core_convex
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:core
- Proof dependencies: lem:core-derivatives
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 660
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:core-extension — A convex extension of the finite core

- Proposed file: HotSpots/Wings/Geometry.lean
- Proposed declaration/group: HotSpots.Wings.Geometry.core_extension
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:core
- Proof dependencies: lem:core-convex
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 1113
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:clip-absolute — Absolute-value formula

- Proposed file: HotSpots/Core/Clipping.lean
- Proposed declaration/group: HotSpots.Core.Clipping.clip_absolute
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: helper:clip-definition
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:clip-bounds — Upper and lower clipping bounds

- Proposed file: HotSpots/Core/Clipping.lean
- Proposed declaration/group: HotSpots.Core.Clipping.clip_bounds
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: helper:clip-definition
- Proof dependencies: helper:clip-absolute
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:clip-lipschitz — Scalar nonexpansiveness

- Proposed file: HotSpots/Core/Clipping.lean
- Proposed declaration/group: HotSpots.Core.Clipping.clip_lipschitz
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: helper:clip-definition
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:clip-excess — Exact contraction of the excess statistic

- Proposed file: HotSpots/Core/Clipping.lean
- Proposed declaration/group: HotSpots.Core.Clipping.clip_excess
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: helper:clip-definition
- Proof dependencies: helper:clip-absolute
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:clip-composition — Multiplication law for clipping

- Proposed file: HotSpots/Core/Clipping.lean
- Proposed declaration/group: HotSpots.Core.Clipping.clip_composition
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: helper:clip-definition
- Proof dependencies: helper:clip-excess
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:clip-vector — Coordinatewise Euclidean nonexpansiveness and ball preservation

- Proposed file: HotSpots/Core/Clipping.lean
- Proposed declaration/group: HotSpots.Core.Clipping.clip_vector
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: helper:clip-definition
- Proof dependencies: helper:clip-bounds, helper:clip-lipschitz
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:clip — Clipping identities

- Proposed file: HotSpots/Core/Clipping.lean
- Proposed declaration/group: HotSpots.Core.Clipping.clip
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:clip
- Proof dependencies: helper:clip-bounds, helper:clip-lipschitz, helper:clip-excess, helper:clip-composition, helper:clip-vector
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 402
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:clip-flow — Explicit backward gradient flow

- Proposed file: HotSpots/Core/Clipping.lean
- Proposed declaration/group: HotSpots.Core.Clipping.clip_flow
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:clip
- Proof dependencies: lem:clip
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 419
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## def:wings — Wing geometry and potential

- Proposed file: HotSpots/Wings/Geometry.lean
- Proposed declaration/group: HotSpots.Wings.Geometry.wings
- Status: candidate_for_api_check_and_formalization; paper status D
- Statement dependencies: lem:core-extension, lem:clip-flow
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 1131
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## input:heat — Heat theory, boundary calculus, and approximation

- Proposed file: HotSpots/Foundations/NeumannHeat.lean
- Proposed declaration/group: HotSpots.Foundations.NeumannHeat.heat
- Status: blocked_by_known_unsupported_interface; paper status A
- Statement dependencies: def:heat
- Proof dependencies: input:sobolev, input:spectral
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 233
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:interval — Uniform interval perturbation and gap

- Proposed file: HotSpots/Core/IntervalSpectrum.lean
- Proposed declaration/group: HotSpots.Core.IntervalSpectrum.interval
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: none
- Proof dependencies: lem:baseline, input:spectral, input:heat
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 712
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Prove the spectral ordering in the last explicit formula and
the uniform smoothing constant. These cannot be inferred solely from
pointwise convergence of each eigenvalue.

## lem:core-mass — Small exceptional mass

- Proposed file: HotSpots/Core/SpectralGap.lean
- Proposed declaration/group: HotSpots.Core.SpectralGap.core_mass
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:core
- Proof dependencies: lem:statistics
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 751
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:core-mixed — Mixed core eigenvalue bounds

- Proposed file: HotSpots/Core/SpectralGap.lean
- Proposed declaration/group: HotSpots.Core.SpectralGap.core_mixed
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:core
- Proof dependencies: lem:core-convex, lem:interval, lem:core-mass, input:spectral
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 764
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:strong-gap — Strong-convexity gap

- Proposed file: HotSpots/Analysis/ConvexNeumann.lean
- Proposed declaration/group: HotSpots.Analysis.ConvexNeumann.strong_gap
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:domain
- Proof dependencies: input:heat, input:spectral
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 346
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:core-variance — Conditional and marginal variance estimates

- Proposed file: HotSpots/Core/SpectralGap.lean
- Proposed declaration/group: HotSpots.Core.SpectralGap.core_variance
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: def:core
- Proof dependencies: lem:interval, lem:core-derivatives, lem:strong-gap, input:sobolev
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 789
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Justify differentiation of conditional integrals, the
weak-gradient formula for general $H^1$ functions, and extension of the
Poincar\'e bounds to the nonsmooth potentials at hand.

## lem:gradient — Convex heat gradient estimate

- Proposed file: HotSpots/Analysis/ConvexNeumann.lean
- Proposed declaration/group: HotSpots.Analysis.ConvexNeumann.gradient
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:domain, def:heat
- Proof dependencies: input:heat
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 305
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## prop:core-eigenpair — Simple first core eigenpair and traces

- Proposed file: HotSpots/Core/SpectralGap.lean
- Proposed declaration/group: HotSpots.Core.SpectralGap.core_eigenpair
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:core
- Proof dependencies: lem:core-mixed, lem:core-variance, input:spectral, lem:gradient
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 830
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:wing-convex — Convexity and eventual pure-wing region

- Proposed file: HotSpots/Wings/Geometry.lean
- Proposed declaration/group: HotSpots.Wings.Geometry.wing_convex
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: none
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 1151
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:wing-upper — Upper eigenvalue bound from core test functions

- Proposed file: HotSpots/Wings/Confinement.lean
- Proposed declaration/group: HotSpots.Wings.Confinement.wing_upper
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: lem:wing-convex, input:spectral, lem:gradient
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 1229
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Prove admissibility across the interfaces and estimate the
transverse trace energy under the varying weights.

## lem:wing-gap — Pure-wing mixed gap

- Proposed file: HotSpots/Wings/Confinement.lean
- Proposed declaration/group: HotSpots.Wings.Confinement.wing_gap
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: lem:wing-convex, input:sobolev
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 1173
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:comparison — Mixed comparison below the mixed gap

- Proposed file: HotSpots/Analysis/ConvexNeumann.lean
- Proposed declaration/group: HotSpots.Analysis.ConvexNeumann.comparison
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:domain
- Proof dependencies: input:sobolev
- Known unsupported prerequisites: input:sobolev
- Statement location: src/content.tex; original source line 330
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:wing-sup — Wing barrier and transition-layer absorption

- Proposed file: HotSpots/Wings/Confinement.lean
- Proposed declaration/group: HotSpots.Wings.Confinement.wing_sup
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: lem:wing-gap, lem:comparison, lem:gradient
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 1197
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Implement the weak facewise supersolution test on the product
domain and verify the comparison applies to both signs. Keep $n,m,L$
fixed when absorbing the transition-layer term.

## prop:wing-spectrum — Spectral convergence and eventual simplicity

- Proposed file: HotSpots/Wings/SpectralLimit.lean
- Proposed declaration/group: HotSpots.Wings.SpectralLimit.wing_spectrum
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: lem:wing-upper, lem:wing-sup, input:sobolev, input:spectral
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 1247
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Prove the compactness and changing-measure limits for norms,
means, and inner products, including both-eigenfunction subsequences in
the simplicity argument. Small wing mass alone does not exclude wing modes.

## lem:wing-transport — Distributional transport limit

- Proposed file: HotSpots/Wings/Transport.lean
- Proposed declaration/group: HotSpots.Wings.Transport.wing_transport
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: prop:wing-spectrum, lem:wing-convex, input:sobolev
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 1285
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Derive the Lebesgue-distribution equation from the weighted
weak form and justify the passage of the drift term to the limit.

## input:transport — Weak transport and characteristics

- Proposed file: HotSpots/Foundations/WeakTransport.lean
- Proposed declaration/group: HotSpots.Foundations.WeakTransport.transport
- Status: blocked_by_known_unsupported_interface; paper status A
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: input:transport
- Statement location: src/content.tex; original source line 282
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:wing-flow — Backward flow and uniqueness of the whole-wing limit

- Proposed file: HotSpots/Wings/Transport.lean
- Proposed declaration/group: HotSpots.Wings.Transport.wing_flow
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: lem:wing-transport, input:transport, lem:clip-flow
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral, input:transport
- Statement location: src/content.tex; original source line 1313
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:heat-transfer — Heat transfer through the confinement limit

- Proposed file: HotSpots/Wings/BoundaryHeat.lean
- Proposed declaration/group: HotSpots.Wings.BoundaryHeat.heat_transfer
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: lem:wing-flow, prop:wing-spectrum, input:heat
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral, input:transport
- Statement location: src/content.tex; original source line 1363
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:wing-clipping — Long-wing flow becomes clipping

- Proposed file: HotSpots/Wings/Transport.lean
- Proposed declaration/group: HotSpots.Wings.Transport.wing_clipping
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: lem:wing-flow, lem:clip-flow
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral, input:transport
- Statement location: src/content.tex; original source line 1337
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## input:diffusion — Reflected and killed diffusions

- Proposed file: HotSpots/Foundations/ReflectedDiffusion.lean
- Proposed declaration/group: HotSpots.Foundations.ReflectedDiffusion.diffusion
- Status: blocked_by_known_unsupported_interface; paper status A
- Statement dependencies: def:domain, def:heat
- Proof dependencies: input:heat
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 253
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## input:stochastic — Stochastic calculus and Gaussian path estimates

- Proposed file: HotSpots/Foundations/StochasticCalculus.lean
- Proposed declaration/group: HotSpots.Foundations.StochasticCalculus.stochastic
- Status: blocked_by_known_unsupported_interface; paper status A
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: input:stochastic
- Statement location: src/content.tex; original source line 271
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:base-interior — Interior heat lower bound

- Proposed file: HotSpots/Wings/BoundaryHeat.lean
- Proposed declaration/group: HotSpots.Wings.BoundaryHeat.base_interior
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: lem:heat-transfer, lem:wing-clipping, input:diffusion, input:stochastic
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic, input:transport
- Statement location: src/content.tex; original source line 1380
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:hot-paths — Logarithmic-time concentration

- Proposed file: HotSpots/Core/PathConcentration.lean
- Proposed declaration/group: HotSpots.Core.PathConcentration.hot_paths
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: def:core, def:heat
- Proof dependencies: lem:statistics, input:stochastic, input:diffusion
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 857
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Give a quantitative between-grid-point maximal increment
bound and a stopped-radius exit argument. Fixed-time concentration alone
does not prove this lemma. Reflection destroys coordinate independence;
independence may be used only for the free comparison process.

## def:projection — Product projection coefficient

- Proposed file: HotSpots/Core/ProductMixing.lean
- Proposed declaration/group: HotSpots.Core.ProductMixing.projection
- Status: blocked_by_known_unsupported_interface; paper status D
- Statement dependencies: prop:core-eigenpair, lem:interval
- Proof dependencies: none
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 964
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:coupling — Synchronous contraction with a perturbation

- Proposed file: HotSpots/Analysis/ConvexNeumann.lean
- Proposed declaration/group: HotSpots.Analysis.ConvexNeumann.coupling
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:heat
- Proof dependencies: input:diffusion, input:stochastic
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 362
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:ou-mixing — Transverse mixing

- Proposed file: HotSpots/Core/ProductMixing.lean
- Proposed declaration/group: HotSpots.Core.ProductMixing.ou_mixing
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:core, def:heat, prop:core-eigenpair
- Proof dependencies: lem:coupling, lem:gradient, input:heat
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 949
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:product-projection — Uniform product projection with reaction factor

- Proposed file: HotSpots/Core/ProductMixing.lean
- Proposed declaration/group: HotSpots.Core.ProductMixing.product_projection
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:projection
- Proof dependencies: lem:interval, lem:ou-mixing, lem:core-mixed
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 977
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:actual-hot — Uniform entry into hot paths

- Proposed file: HotSpots/Core/Normalization.lean
- Proposed declaration/group: HotSpots.Core.Normalization.actual_hot
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: def:core, def:heat, prop:core-eigenpair
- Proof dependencies: lem:coupling, lem:hot-paths, lem:core-derivatives
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 1000
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Construct the joint coupling and specify its continuation
after killing. This is a uniform-over-starts estimate, not an estimate
only for a stationary actual process.

## lem:normalization-lower — Normalization: lower bound on the coefficient

- Proposed file: HotSpots/Core/Normalization.lean
- Proposed declaration/group: HotSpots.Core.Normalization.normalization_lower
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:core, def:heat, prop:core-eigenpair
- Proof dependencies: lem:actual-hot, lem:product-projection, input:diffusion, lem:core-mixed
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 1024
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:normalization-upper — Normalization: upper bound and hot averages

- Proposed file: HotSpots/Core/Normalization.lean
- Proposed declaration/group: HotSpots.Core.Normalization.normalization_upper
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:core, def:heat, prop:core-eigenpair
- Proof dependencies: lem:hot-paths, lem:product-projection, lem:normalization-lower, input:diffusion
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 1051
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:radial-regulator — Radial regulator identity

- Proposed file: HotSpots/Core/BoundaryHeat.lean
- Proposed declaration/group: HotSpots.Core.BoundaryHeat.radial_regulator
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:clip, def:heat
- Proof dependencies: input:diffusion, input:stochastic
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 535
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:boundary-ou — Uniform comparison with a free Gaussian process

- Proposed file: HotSpots/Core/BoundaryHeat.lean
- Proposed declaration/group: HotSpots.Core.BoundaryHeat.boundary_ou
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: def:clip, def:heat
- Proof dependencies: lem:radial-regulator
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 563
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Prove a uniform moment bound sufficient to remove the
regulator localization. Convergence in probability of the regulator
alone does not imply the displayed mean-square conclusion.

## lem:boundary-detector — Uniform boundary detector

- Proposed file: HotSpots/Core/BoundaryHeat.lean
- Proposed declaration/group: HotSpots.Core.BoundaryHeat.boundary_detector
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:statistics, def:heat
- Proof dependencies: lem:boundary-ou, lem:radial-regulator, lem:detector, lem:statistics, lem:clip
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 591
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:terminal-statistic — Terminal statistic inequality without the detector

- Proposed file: HotSpots/Core/Statistics.lean
- Proposed declaration/group: HotSpots.Core.Statistics.terminal_statistic
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: helper:clip-definition
- Proof dependencies: helper:clip-excess
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:terminal-cold — Terminal clipping is cold

- Proposed file: HotSpots/Core/Statistics.lean
- Proposed declaration/group: HotSpots.Core.Statistics.terminal_cold
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:statistics
- Proof dependencies: lem:clip, helper:terminal-statistic
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 523
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:cold-persistence — Cold persistence with time chosen before amplitude

- Proposed file: HotSpots/Core/ColdBound.lean
- Proposed declaration/group: HotSpots.Core.ColdBound.cold_persistence
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: def:core, def:heat
- Proof dependencies: lem:core-derivatives, input:diffusion, input:stochastic
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 891
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Derive the regulator bound for the inward OU drift and the
stopped $C^{1,1}$ It\^o estimates, including starts on the boundary.
The ordinary-heat regulator equality cannot be reused unchanged.

## lem:cold-bound — Cold bound for the normalized core eigenfunction

- Proposed file: HotSpots/Core/ColdBound.lean
- Proposed declaration/group: HotSpots.Core.ColdBound.cold_bound
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:core, def:heat, prop:core-eigenpair
- Proof dependencies: lem:cold-persistence, input:diffusion, input:stochastic
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 924
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## prop:transverse-heat — Four ordinary transverse heat estimates

- Proposed file: HotSpots/Core/TransverseHeat.lean
- Proposed declaration/group: HotSpots.Core.TransverseHeat.transverse_heat
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:times, def:core, def:heat, prop:core-eigenpair
- Proof dependencies: lem:normalization-upper, lem:boundary-detector, lem:terminal-cold, lem:cold-bound, input:diffusion
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic
- Statement location: src/content.tex; original source line 1085
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:base-lateral — All lateral boundary points

- Proposed file: HotSpots/Wings/BoundaryHeat.lean
- Proposed declaration/group: HotSpots.Wings.BoundaryHeat.base_lateral
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: prop:transverse-heat, lem:wing-clipping, input:heat
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic, input:transport
- Statement location: src/content.tex; original source line 1402
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:base-terminal — Both terminal boundary faces

- Proposed file: HotSpots/Wings/BoundaryHeat.lean
- Proposed declaration/group: HotSpots.Wings.BoundaryHeat.base_terminal
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: prop:transverse-heat, lem:wing-clipping, input:diffusion, input:stochastic
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic, input:transport
- Statement location: src/content.tex; original source line 1422
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:base-denominator — Early times and the boundary denominator

- Proposed file: HotSpots/Wings/BoundaryHeat.lean
- Proposed declaration/group: HotSpots.Wings.BoundaryHeat.base_denominator
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:times, def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: lem:base-lateral, lem:base-terminal, lem:heat-transfer, input:heat
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic, input:transport
- Statement location: src/content.tex; original source line 1440
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## prop:weighted-limit — Iterated weighted-ratio lower bound

- Proposed file: HotSpots/WeightedBase.lean
- Proposed declaration/group: HotSpots.WeightedBase.weighted_limit
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:wings, prop:core-eigenpair, def:heat
- Proof dependencies: lem:base-interior, lem:base-denominator, prop:transverse-heat, lem:core-mixed
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic, input:transport
- Statement location: src/content.tex; original source line 1463
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## thm:finite-base — Finite weighted-base interface

- Proposed file: HotSpots/WeightedBase.lean
- Proposed declaration/group: HotSpots.WeightedBase.finite_base
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:times, def:domain, def:ratios
- Proof dependencies: prop:weighted-limit, prop:wing-spectrum, lem:wing-convex
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:stochastic, input:transport
- Statement location: src/content.tex; original source line 1483
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## def:barrel-base — Repaired finite-base hypotheses

- Proposed file: HotSpots/Barrel/Geometry.lean
- Proposed declaration/group: context specification; see CONTRACTS.md and REUSE.md
- Status: context_specification_not_a_ready_theorem; paper status D
- Statement dependencies: def:domain, def:ratios
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 1513
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## def:barrel — Barrel radius and marginal

- Proposed file: HotSpots/Barrel/Geometry.lean
- Proposed declaration/group: HotSpots.Barrel.Geometry.barrel
- Status: candidate_for_api_check_and_formalization; paper status D
- Statement dependencies: def:barrel-base
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 1532
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## def:barrel-time — Time coordinate and regularized heat profile

- Proposed file: HotSpots/Barrel/HeatLift.lean
- Proposed declaration/group: HotSpots.Barrel.HeatLift.barrel_time
- Status: candidate_for_api_check_and_formalization; paper status D
- Statement dependencies: def:barrel-base, def:barrel
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 1799
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## input:sphere — Spherical averaging and gap

- Proposed file: HotSpots/Foundations/SphereGap.lean
- Proposed declaration/group: HotSpots.Foundations.SphereGap.sphere
- Status: blocked_by_known_unsupported_interface; paper status A
- Statement dependencies: none
- Proof dependencies: input:sobolev
- Known unsupported prerequisites: input:sobolev, input:sphere
- Statement location: src/content.tex; original source line 294
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:concave-barrel — Ball subgraph of a positive concave radius

- Proposed file: HotSpots/Barrel/ElementaryGeometry.lean
- Proposed declaration/group: HotSpots.Barrel.ElementaryGeometry.concave_barrel
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:barrel-geometry — Geometry and uniform marginal convergence

- Proposed file: HotSpots/Barrel/Geometry.lean
- Proposed declaration/group: HotSpots.Barrel.Geometry.barrel_geometry
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:barrel
- Proof dependencies: helper:concave-barrel
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 1549
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:barrel-upper — Base test gives an upper eigenvalue bound

- Proposed file: HotSpots/Barrel/AngularGap.lean
- Proposed declaration/group: HotSpots.Barrel.AngularGap.barrel_upper
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel
- Proof dependencies: lem:barrel-geometry, input:spectral
- Known unsupported prerequisites: input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 1575
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:angular-exclusion — Angular exclusion

- Proposed file: HotSpots/Barrel/AngularGap.lean
- Proposed declaration/group: HotSpots.Barrel.AngularGap.angular_exclusion
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel-base, def:barrel
- Proof dependencies: input:sphere, lem:barrel-upper
- Known unsupported prerequisites: input:sobolev, input:spectral, input:sphere
- Statement location: src/content.tex; original source line 1587
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:energy-square — Decoupling inequality in an inner-product space

- Proposed file: HotSpots/Barrel/RadialCalculations.lean
- Proposed declaration/group: HotSpots.Barrel.RadialCalculations.energy_square
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:radial-energy — Exact radial energy and its lower bound

- Proposed file: HotSpots/Barrel/RadialSpectrum.lean
- Proposed declaration/group: HotSpots.Barrel.RadialSpectrum.radial_energy
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel
- Proof dependencies: lem:barrel-geometry, input:sphere, input:sobolev, helper:energy-square
- Known unsupported prerequisites: input:sobolev, input:sphere
- Statement location: src/content.tex; original source line 1609
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:radial-poincare — Radial one-dimensional Poincar\'e estimate

- Proposed file: HotSpots/Barrel/RadialSpectrum.lean
- Proposed declaration/group: HotSpots.Barrel.RadialSpectrum.radial_poincare
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: none
- Proof dependencies: input:sobolev
- Known unsupported prerequisites: input:sobolev
- Statement location: src/content.tex; original source line 1638
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:radial-compactness — Radial averages are compact on the fixed base

- Proposed file: HotSpots/Barrel/RadialSpectrum.lean
- Proposed declaration/group: HotSpots.Barrel.RadialSpectrum.radial_compactness
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel
- Proof dependencies: lem:angular-exclusion, lem:radial-energy, lem:radial-poincare, lem:barrel-upper, input:sobolev
- Known unsupported prerequisites: input:sobolev, input:spectral, input:sphere
- Statement location: src/content.tex; original source line 1662
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## prop:barrel-spectrum — Barrel spectral limit and simplicity

- Proposed file: HotSpots/Barrel/RadialSpectrum.lean
- Proposed declaration/group: HotSpots.Barrel.RadialSpectrum.barrel_spectrum
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: def:barrel
- Proof dependencies: lem:radial-compactness, lem:barrel-upper, input:spectral, lem:radial-energy
- Known unsupported prerequisites: input:sobolev, input:spectral, input:sphere
- Statement location: src/content.tex; original source line 1688
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Give the simultaneous subsequence and energy lower-semicontinuity
argument with changing marginal weights. The radiality statement and
orthogonality preservation must precede the simplicity conclusion.

## lem:heat-residual — Exact heat residual

- Proposed file: HotSpots/Barrel/HeatLift.lean
- Proposed declaration/group: HotSpots.Barrel.HeatLift.heat_residual
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel-time
- Proof dependencies: input:heat, prop:barrel-spectrum
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral, input:sphere
- Statement location: src/content.tex; original source line 1826
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:barrel-mixed — A large mixed gap with zero outer trace

- Proposed file: HotSpots/Barrel/OuterTrace.lean
- Proposed declaration/group: HotSpots.Barrel.OuterTrace.barrel_mixed
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel
- Proof dependencies: lem:barrel-geometry, input:sobolev
- Known unsupported prerequisites: input:sobolev
- Statement location: src/content.tex; original source line 1714
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:barrel-barrier — A uniform mixed supersolution

- Proposed file: HotSpots/Barrel/OuterTrace.lean
- Proposed declaration/group: HotSpots.Barrel.OuterTrace.barrel_barrier
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel
- Proof dependencies: prop:barrel-spectrum
- Known unsupported prerequisites: input:sobolev, input:spectral, input:sphere
- Statement location: src/content.tex; original source line 1733
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:radial-moment — A radial probability moment

- Proposed file: HotSpots/Barrel/RadialCalculations.lean
- Proposed declaration/group: HotSpots.Barrel.RadialCalculations.radial_moment
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:trace-control — Trace controls the entire eigenfunction

- Proposed file: HotSpots/Barrel/OuterTrace.lean
- Proposed declaration/group: HotSpots.Barrel.OuterTrace.trace_control
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel
- Proof dependencies: lem:barrel-mixed, lem:barrel-barrier, lem:comparison, lem:gradient, lem:barrel-geometry, helper:radial-moment
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral, input:sphere
- Statement location: src/content.tex; original source line 1752
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:trace-limit — Uniform convergence of outer traces

- Proposed file: HotSpots/Barrel/OuterTrace.lean
- Proposed declaration/group: HotSpots.Barrel.OuterTrace.trace_limit
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel
- Proof dependencies: lem:trace-control, prop:barrel-spectrum, lem:barrel-geometry
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral, input:sphere
- Statement location: src/content.tex; original source line 1779
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:outer-time — Time on the outer graph

- Proposed file: HotSpots/Barrel/HeatLift.lean
- Proposed declaration/group: HotSpots.Barrel.HeatLift.outer_time
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:barrel-time
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 1812
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:regularized-lift — Comparison for the regularized lift

- Proposed file: HotSpots/Barrel/HeatLift.lean
- Proposed declaration/group: HotSpots.Barrel.HeatLift.regularized_lift
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel-time
- Proof dependencies: lem:heat-residual, lem:trace-limit, lem:outer-time, lem:barrel-barrier, lem:barrel-mixed, lem:comparison
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral, input:sphere
- Statement location: src/content.tex; original source line 1850
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## prop:barrel-heat — Uniform barrel heat extension

- Proposed file: HotSpots/Barrel/HeatLift.lean
- Proposed declaration/group: HotSpots.Barrel.HeatLift.barrel_heat
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel-time
- Proof dependencies: lem:regularized-lift, lem:outer-time, input:heat
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral, input:sphere
- Statement location: src/content.tex; original source line 1873
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:maxima-stability — Uniform error controls compact maxima

- Proposed file: HotSpots/Assembly/Extrema.lean
- Proposed declaration/group: HotSpots.Assembly.Extrema.maxima_stability
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## bridge:extrema — Bridge compact representatives to Showcase ratios

- Proposed file: HotSpots/Assembly/ShowcaseBridge.lean
- Proposed declaration/group: HotSpots.Assembly.ShowcaseBridge.extrema
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:barrel-maxima — Full closure and boundary maxima

- Proposed file: HotSpots/Barrel/Ratio.lean
- Proposed declaration/group: HotSpots.Barrel.Ratio.barrel_maxima
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel
- Proof dependencies: prop:barrel-heat, lem:barrel-geometry, helper:maxima-stability, bridge:extrema
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral, input:sphere
- Statement location: src/content.tex; original source line 1897
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:quotient-limit — Division at a positive limiting denominator

- Proposed file: HotSpots/Assembly/Extrema.lean
- Proposed declaration/group: HotSpots.Assembly.Extrema.quotient_limit
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## thm:barrel — Repaired sharp barrel interface

- Proposed file: HotSpots/Barrel/Ratio.lean
- Proposed declaration/group: HotSpots.Barrel.Ratio.barrel
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:ratios, def:barrel-base
- Proof dependencies: lem:barrel-maxima, prop:barrel-spectrum, helper:quotient-limit
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral, input:sphere
- Statement location: src/content.tex; original source line 1923
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:dimension-index — Every total dimension is reached

- Proposed file: HotSpots/Assembly/Arithmetic.lean
- Proposed declaration/group: HotSpots.Assembly.Arithmetic.dimension_index
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## helper:error-budget — Three strict error allocations

- Proposed file: HotSpots/Assembly/Arithmetic.lean
- Proposed declaration/group: HotSpots.Assembly.Arithmetic.error_budget
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## bridge:euclidean — Transport through the Euclidean product identification

- Proposed file: HotSpots/Assembly/ShowcaseBridge.lean
- Proposed declaration/group: HotSpots.Assembly.ShowcaseBridge.euclidean
- Status: mathematical_review_required; paper status V
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## thm:assembly — Finite assembly in every sufficiently large dimension

- Proposed file: HotSpots/Main.lean
- Proposed declaration/group: HotSpots.Main.assembly
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:domain, def:ratios
- Proof dependencies: lem:time-selection, thm:finite-base, thm:barrel, helper:dimension-index, helper:error-budget, bridge:euclidean
- Known unsupported prerequisites: input:diffusion, input:heat, input:sobolev, input:spectral, input:sphere, input:stochastic, input:transport
- Statement location: src/content.tex; original source line 2048
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## input:ratio-basics — Boundary positivity and nonempty ratio sets

- Proposed file: HotSpots/Foundations/EigenfunctionBoundary.lean
- Proposed declaration/group: HotSpots.Foundations.EigenfunctionBoundary.ratio_basics
- Status: blocked_by_known_unsupported_interface; paper status A
- Statement dependencies: def:ratios
- Proof dependencies: input:spectral, input:heat
- Known unsupported prerequisites: input:heat, input:ratio-basics, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 2070
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## input:upper — External upper bound

- Proposed file: HotSpots/External/HotSpotsUpperBound.lean
- Proposed declaration/group: HotSpots.External.HotSpotsUpperBound.upper
- Status: blocked_by_known_unsupported_interface; paper status E
- Statement dependencies: def:ratios
- Proof dependencies: input:ratio-basics
- Known unsupported prerequisites: input:heat, input:ratio-basics, input:sobolev, input:spectral, input:upper
- Statement location: src/content.tex; original source line 2083
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## cor:final-limit — Final limit, with the external input exposed

- Proposed file: HotSpots/Main.lean
- Proposed declaration/group: HotSpots.Main.final_limit
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:ratios
- Proof dependencies: thm:assembly, input:upper, input:ratio-basics
- Known unsupported prerequisites: input:diffusion, input:heat, input:ratio-basics, input:sobolev, input:spectral, input:sphere, input:stochastic, input:transport, input:upper
- Statement location: src/content.tex; original source line 2102
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## bridge:showcase — Bridge the form-theoretic eigenpair to the existing weak predicates

- Proposed file: HotSpots/Assembly/ShowcaseBridge.lean
- Proposed declaration/group: HotSpots.Assembly.ShowcaseBridge.showcase
- Status: blocked_by_known_unsupported_interface; paper status A
- Statement dependencies: none
- Proof dependencies: input:sobolev, input:spectral, input:heat
- Known unsupported prerequisites: bridge:showcase, input:heat, input:sobolev, input:spectral
- Statement location: src/helpers.tex
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## target:main — Main result to be established

- Proposed file: Showcase.lean
- Proposed declaration/group: HotSpots.main
- Status: blocked_by_known_unsupported_interface; paper status T
- Statement dependencies: def:ratios
- Proof dependencies: thm:assembly, cor:final-limit, bridge:showcase, bridge:extrema, bridge:euclidean
- Known unsupported prerequisites: bridge:showcase, input:diffusion, input:heat, input:ratio-basics, input:sobolev, input:spectral, input:sphere, input:stochastic, input:transport, input:upper
- Statement location: src/content.tex; original source line 171
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## def:errors — Parameters and error notation

- Proposed file: HotSpots/Definitions.lean
- Proposed declaration/group: context specification; see CONTRACTS.md and REUSE.md
- Status: context_specification_not_a_ready_theorem; paper status D
- Statement dependencies: none
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 186
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:angular-obstruction — Angular obstruction at the threshold

- Proposed file: HotSpots/Barrel/AngularGap.lean
- Proposed declaration/group: HotSpots.Barrel.AngularGap.angular_obstruction
- Status: blocked_by_known_unsupported_interface; paper status C
- Statement dependencies: def:barrel
- Proof dependencies: lem:barrel-geometry, input:spectral
- Known unsupported prerequisites: input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 1947
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:fixed-sup — Uniform eigenfunction bound on a fixed domain

- Proposed file: HotSpots/Analysis/FixedWeightStability.lean
- Proposed declaration/group: HotSpots.Analysis.FixedWeightStability.fixed_sup
- Status: candidate_for_api_check_and_formalization; paper status C
- Statement dependencies: def:domain
- Proof dependencies: none
- Known unsupported prerequisites: none identified in the declared graph
- Statement location: src/content.tex; original source line 1963
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

## lem:weight-stability — Fixed-domain convex weight stability

- Proposed file: HotSpots/Analysis/FixedWeightStability.lean
- Proposed declaration/group: HotSpots.Analysis.FixedWeightStability.weight_stability
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: none
- Proof dependencies: input:sobolev, input:spectral, lem:gradient, lem:fixed-sup, input:heat
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 1982
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Prove convergence of the forms and eigenfunctions with their
sign choices, using the independently established nonsmooth gradient
estimate. Do not use this lemma to justify that estimate's own extension.

## lem:smoothing — Optional smoothing after every parameter is fixed

- Proposed file: HotSpots/Analysis/FixedWeightStability.lean
- Proposed declaration/group: HotSpots.Analysis.FixedWeightStability.smoothing
- Status: blocked_by_known_unsupported_interface; paper status V
- Statement dependencies: def:domain
- Proof dependencies: lem:weight-stability
- Known unsupported prerequisites: input:heat, input:sobolev, input:spectral
- Statement location: src/content.tex; original source line 2010
- Acceptance: compile the matching type, inspect axioms/dependencies, preserve CONTRACTS.md, record evidence.

Remaining mathematical obligation: Supply convolution regularity and domain-of-definition
details. This smooths the potential on a fixed domain; it does not
smooth the domain or remove the need for corner-compatible Neumann
theory. No dimension-uniform smoothing is asserted or needed.

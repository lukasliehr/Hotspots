# Suggested Lean file split

This is a proposed import order, not a scaffold. These files have not been created. Each dependency below is a proposed project import; exact Mathlib imports must be checked during implementation.

Foundation and external-result paths designate unresolved obligations. They are not authorization to build new general theory or install assumptions. Implement them only if the required mathematics can be derived within the user's existing-Mathlib constraint.

Move the existing reusable definitions out of Showcase before supporting modules use them, preserving their names and types. Move reusable StatementAudit proofs similarly; neither supporting layer should import the final Showcase. See README.md for the import-cycle constraint.

## HotSpots/Definitions.lean

- Nodes: def:domain, def:heat, def:ratios, def:errors
- Project dependencies: none

## HotSpots/Foundations/DomainSobolev.lean

- Nodes: input:sobolev
- Project dependencies: HotSpots/Definitions.lean

## HotSpots/Foundations/NeumannSpectrum.lean

- Nodes: input:spectral
- Project dependencies: HotSpots/Foundations/DomainSobolev.lean

## HotSpots/Foundations/NeumannHeat.lean

- Nodes: input:heat
- Project dependencies: HotSpots/Definitions.lean, HotSpots/Foundations/DomainSobolev.lean, HotSpots/Foundations/NeumannSpectrum.lean

## HotSpots/Foundations/ReflectedDiffusion.lean

- Nodes: input:diffusion
- Project dependencies: HotSpots/Definitions.lean, HotSpots/Foundations/NeumannHeat.lean

## HotSpots/Foundations/StochasticCalculus.lean

- Nodes: input:stochastic
- Project dependencies: none

## HotSpots/Analysis/ConvexNeumann.lean

- Nodes: lem:gradient, lem:comparison, lem:strong-gap, lem:coupling
- Project dependencies: HotSpots/Definitions.lean, HotSpots/Foundations/DomainSobolev.lean, HotSpots/Foundations/NeumannHeat.lean, HotSpots/Foundations/NeumannSpectrum.lean, HotSpots/Foundations/ReflectedDiffusion.lean, HotSpots/Foundations/StochasticCalculus.lean

## HotSpots/Analysis/FixedWeightStability.lean

- Nodes: lem:fixed-sup, lem:weight-stability, lem:smoothing
- Project dependencies: HotSpots/Analysis/ConvexNeumann.lean, HotSpots/Definitions.lean, HotSpots/Foundations/DomainSobolev.lean, HotSpots/Foundations/NeumannHeat.lean, HotSpots/Foundations/NeumannSpectrum.lean

## HotSpots/Assembly/Arithmetic.lean

- Nodes: helper:time-choice, helper:dimension-index, helper:error-budget
- Project dependencies: none

## HotSpots/Assembly/Extrema.lean

- Nodes: helper:maxima-stability, helper:quotient-limit
- Project dependencies: none

## HotSpots/Assembly/ShowcaseBridge.lean

- Nodes: bridge:extrema, bridge:euclidean, bridge:showcase
- Project dependencies: HotSpots/Foundations/DomainSobolev.lean, HotSpots/Foundations/NeumannHeat.lean, HotSpots/Foundations/NeumannSpectrum.lean

## HotSpots/Barrel/ElementaryGeometry.lean

- Nodes: helper:concave-barrel
- Project dependencies: none

## HotSpots/Barrel/Geometry.lean

- Nodes: def:barrel-base, def:barrel, lem:barrel-geometry
- Project dependencies: HotSpots/Barrel/ElementaryGeometry.lean, HotSpots/Definitions.lean

## HotSpots/Foundations/SphereGap.lean

- Nodes: input:sphere
- Project dependencies: HotSpots/Foundations/DomainSobolev.lean

## HotSpots/Barrel/AngularGap.lean

- Nodes: lem:barrel-upper, lem:angular-exclusion, lem:angular-obstruction
- Project dependencies: HotSpots/Barrel/Geometry.lean, HotSpots/Foundations/NeumannSpectrum.lean, HotSpots/Foundations/SphereGap.lean

## HotSpots/Barrel/RadialCalculations.lean

- Nodes: helper:energy-square, helper:radial-moment
- Project dependencies: none

## HotSpots/Barrel/RadialSpectrum.lean

- Nodes: lem:radial-energy, lem:radial-poincare, lem:radial-compactness, prop:barrel-spectrum
- Project dependencies: HotSpots/Barrel/AngularGap.lean, HotSpots/Barrel/Geometry.lean, HotSpots/Barrel/RadialCalculations.lean, HotSpots/Foundations/DomainSobolev.lean, HotSpots/Foundations/NeumannSpectrum.lean, HotSpots/Foundations/SphereGap.lean

## HotSpots/Barrel/OuterTrace.lean

- Nodes: lem:barrel-mixed, lem:barrel-barrier, lem:trace-control, lem:trace-limit
- Project dependencies: HotSpots/Analysis/ConvexNeumann.lean, HotSpots/Barrel/Geometry.lean, HotSpots/Barrel/RadialCalculations.lean, HotSpots/Barrel/RadialSpectrum.lean, HotSpots/Foundations/DomainSobolev.lean

## HotSpots/Barrel/HeatLift.lean

- Nodes: def:barrel-time, lem:outer-time, lem:heat-residual, lem:regularized-lift, prop:barrel-heat
- Project dependencies: HotSpots/Analysis/ConvexNeumann.lean, HotSpots/Barrel/Geometry.lean, HotSpots/Barrel/OuterTrace.lean, HotSpots/Barrel/RadialSpectrum.lean, HotSpots/Foundations/NeumannHeat.lean

## HotSpots/Barrel/Ratio.lean

- Nodes: lem:barrel-maxima, thm:barrel
- Project dependencies: HotSpots/Assembly/Extrema.lean, HotSpots/Assembly/ShowcaseBridge.lean, HotSpots/Barrel/Geometry.lean, HotSpots/Barrel/HeatLift.lean, HotSpots/Barrel/RadialSpectrum.lean, HotSpots/Definitions.lean

## HotSpots/Core/Clipping.lean

- Nodes: def:clip, lem:clip, lem:clip-flow, helper:clip-definition, helper:clip-absolute, helper:clip-bounds, helper:clip-lipschitz, helper:clip-excess, helper:clip-composition, helper:clip-vector
- Project dependencies: none

## HotSpots/Core/Detector.lean

- Nodes: lem:detector
- Project dependencies: HotSpots/Core/Clipping.lean

## HotSpots/Core/Statistics.lean

- Nodes: def:statistics, lem:statistics, lem:terminal-cold, helper:h-regularity, helper:empirical-derivatives, helper:terminal-statistic
- Project dependencies: HotSpots/Core/Clipping.lean, HotSpots/Core/Detector.lean

## HotSpots/Core/BoundaryHeat.lean

- Nodes: lem:radial-regulator, lem:boundary-ou, lem:boundary-detector
- Project dependencies: HotSpots/Core/Clipping.lean, HotSpots/Core/Detector.lean, HotSpots/Core/Statistics.lean, HotSpots/Definitions.lean, HotSpots/Foundations/ReflectedDiffusion.lean, HotSpots/Foundations/StochasticCalculus.lean

## HotSpots/Core/Potential.lean

- Nodes: def:core, lem:core-derivatives, lem:core-convex
- Project dependencies: HotSpots/Core/Statistics.lean

## HotSpots/Core/IntervalCalculations.lean

- Nodes: helper:baseline-root, helper:baseline-ode
- Project dependencies: none

## HotSpots/Core/IntervalSpectrum.lean

- Nodes: lem:baseline, lem:interval
- Project dependencies: HotSpots/Core/IntervalCalculations.lean, HotSpots/Foundations/NeumannHeat.lean, HotSpots/Foundations/NeumannSpectrum.lean

## HotSpots/Core/SpectralGap.lean

- Nodes: lem:core-mass, lem:core-mixed, lem:core-variance, prop:core-eigenpair
- Project dependencies: HotSpots/Analysis/ConvexNeumann.lean, HotSpots/Core/IntervalSpectrum.lean, HotSpots/Core/Potential.lean, HotSpots/Core/Statistics.lean, HotSpots/Foundations/DomainSobolev.lean, HotSpots/Foundations/NeumannSpectrum.lean

## HotSpots/Core/ColdBound.lean

- Nodes: lem:cold-persistence, lem:cold-bound
- Project dependencies: HotSpots/Core/Potential.lean, HotSpots/Core/SpectralGap.lean, HotSpots/Definitions.lean, HotSpots/Foundations/ReflectedDiffusion.lean, HotSpots/Foundations/StochasticCalculus.lean

## HotSpots/Core/PathConcentration.lean

- Nodes: lem:hot-paths
- Project dependencies: HotSpots/Core/Potential.lean, HotSpots/Core/Statistics.lean, HotSpots/Definitions.lean, HotSpots/Foundations/ReflectedDiffusion.lean, HotSpots/Foundations/StochasticCalculus.lean

## HotSpots/Core/ProductMixing.lean

- Nodes: lem:ou-mixing, def:projection, lem:product-projection
- Project dependencies: HotSpots/Analysis/ConvexNeumann.lean, HotSpots/Core/IntervalSpectrum.lean, HotSpots/Core/Potential.lean, HotSpots/Core/SpectralGap.lean, HotSpots/Definitions.lean, HotSpots/Foundations/NeumannHeat.lean

## HotSpots/Core/Normalization.lean

- Nodes: lem:actual-hot, lem:normalization-lower, lem:normalization-upper
- Project dependencies: HotSpots/Analysis/ConvexNeumann.lean, HotSpots/Core/PathConcentration.lean, HotSpots/Core/Potential.lean, HotSpots/Core/ProductMixing.lean, HotSpots/Core/SpectralGap.lean, HotSpots/Definitions.lean, HotSpots/Foundations/ReflectedDiffusion.lean

## HotSpots/Core/TransverseHeat.lean

- Nodes: def:times, prop:transverse-heat
- Project dependencies: HotSpots/Core/BoundaryHeat.lean, HotSpots/Core/ColdBound.lean, HotSpots/Core/IntervalSpectrum.lean, HotSpots/Core/Normalization.lean, HotSpots/Core/Potential.lean, HotSpots/Core/SpectralGap.lean, HotSpots/Core/Statistics.lean, HotSpots/Definitions.lean, HotSpots/Foundations/ReflectedDiffusion.lean

## HotSpots/Foundations/EigenfunctionBoundary.lean

- Nodes: input:ratio-basics
- Project dependencies: HotSpots/Definitions.lean, HotSpots/Foundations/NeumannHeat.lean, HotSpots/Foundations/NeumannSpectrum.lean

## HotSpots/External/HotSpotsUpperBound.lean

- Nodes: input:upper
- Project dependencies: HotSpots/Definitions.lean, HotSpots/Foundations/EigenfunctionBoundary.lean

## HotSpots/Foundations/WeakTransport.lean

- Nodes: input:transport
- Project dependencies: none

## HotSpots/Wings/Geometry.lean

- Nodes: lem:core-extension, def:wings, lem:wing-convex
- Project dependencies: HotSpots/Core/Clipping.lean, HotSpots/Core/Potential.lean, HotSpots/Core/SpectralGap.lean, HotSpots/Definitions.lean

## HotSpots/Wings/Confinement.lean

- Nodes: lem:wing-gap, lem:wing-sup, lem:wing-upper
- Project dependencies: HotSpots/Analysis/ConvexNeumann.lean, HotSpots/Core/SpectralGap.lean, HotSpots/Definitions.lean, HotSpots/Foundations/DomainSobolev.lean, HotSpots/Foundations/NeumannSpectrum.lean, HotSpots/Wings/Geometry.lean

## HotSpots/Wings/SpectralLimit.lean

- Nodes: prop:wing-spectrum
- Project dependencies: HotSpots/Core/SpectralGap.lean, HotSpots/Definitions.lean, HotSpots/Foundations/DomainSobolev.lean, HotSpots/Foundations/NeumannSpectrum.lean, HotSpots/Wings/Confinement.lean, HotSpots/Wings/Geometry.lean

## HotSpots/Wings/Transport.lean

- Nodes: lem:wing-transport, lem:wing-flow, lem:wing-clipping
- Project dependencies: HotSpots/Core/Clipping.lean, HotSpots/Core/SpectralGap.lean, HotSpots/Definitions.lean, HotSpots/Foundations/DomainSobolev.lean, HotSpots/Foundations/WeakTransport.lean, HotSpots/Wings/Geometry.lean, HotSpots/Wings/SpectralLimit.lean

## HotSpots/Wings/BoundaryHeat.lean

- Nodes: lem:heat-transfer, lem:base-interior, lem:base-lateral, lem:base-terminal, lem:base-denominator
- Project dependencies: HotSpots/Core/SpectralGap.lean, HotSpots/Core/TransverseHeat.lean, HotSpots/Definitions.lean, HotSpots/Foundations/NeumannHeat.lean, HotSpots/Foundations/ReflectedDiffusion.lean, HotSpots/Foundations/StochasticCalculus.lean, HotSpots/Wings/Geometry.lean, HotSpots/Wings/SpectralLimit.lean, HotSpots/Wings/Transport.lean

## HotSpots/WeightedBase.lean

- Nodes: prop:weighted-limit, thm:finite-base
- Project dependencies: HotSpots/Core/SpectralGap.lean, HotSpots/Core/TransverseHeat.lean, HotSpots/Definitions.lean, HotSpots/Wings/BoundaryHeat.lean, HotSpots/Wings/Geometry.lean, HotSpots/Wings/SpectralLimit.lean

## HotSpots/Main.lean

- Nodes: lem:time-selection, thm:assembly, cor:final-limit
- Project dependencies: HotSpots/Assembly/Arithmetic.lean, HotSpots/Assembly/ShowcaseBridge.lean, HotSpots/Barrel/Ratio.lean, HotSpots/Core/IntervalSpectrum.lean, HotSpots/Definitions.lean, HotSpots/External/HotSpotsUpperBound.lean, HotSpots/Foundations/EigenfunctionBoundary.lean, HotSpots/WeightedBase.lean

## Showcase.lean

- Nodes: target:main
- Project dependencies: HotSpots/Assembly/ShowcaseBridge.lean, HotSpots/Definitions.lean, HotSpots/Main.lean

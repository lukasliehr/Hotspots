**The current TEX has a useful mathematical outline, but it is not yet a sequence of Lean-ready theorem interfaces.** This document describes how to make the dependencies explicit. It is a specification for reviewing or reorganizing the paper, not a plan to build the missing infrastructure contrary to the user's constraint.

The source has two theorem environments, six lemmas, three propositions, and one corollary, including the main theorem. Many other theorem-sized assertions occur only as paragraphs or displayed equations. In particular, there are no separately stated complete results for the reflected coupling, marginal spectral gap, quantitative semigroup expansion, wing spectral limit, weak transport limit, or the finite weighted-base selection. The long barrel proof contains several distinct substantial theorems.

The basic dependency structure is:

```mermaid
flowchart TD
  A[Domain Sobolev and Neumann PDE foundations: missing] --> Core[Core spectral realization]
  A --> Wings[Wing spectral and transport limit]
  A --> Barrel[Barrel spectral and heat lift]
  S[Reflected stochastic calculus: missing] --> Detector[Boundary detector]
  S --> HC[Hot and cold eigenfunction estimates]
  Stats[Clipping and empirical statistics] --> Detector
  Stats --> Core
  Core --> HC
  Detector --> HC
  HC --> Base[Finite weighted base with large heat ratio]
  Wings --> Base
  Base --> Final[Every sufficiently large dimension]
  Barrel --> Final
  Final --> Limit[Limit of convex hot-spots constants]
  Upper[External upper bound: not in checked Mathlib] --> Limit
```

The proposed decomposition below separates elementary work from missing foundations and the new analytic arguments. The suggested names are descriptions for future statements; none is claimed to be an existing Mathlib declaration or a proved Lean theorem.

| Proposed statement or group | Existing TEX location | Required output and scope |
|---|---|---|
| `DomainAndSpectralConventions` | 112–188 | Specify open nonempty bounded convex domains, H¹/form domains, ordinary and weighted Neumann operators, mixed boundary faces, eigenfunction representatives, and measures. Establish their relation to `Showcase.lean`; definitions alone are insufficient. |
| `NeumannAnalyticInputs` | 207–304 | Separate results for gradient bounds, mixed comparison, strong-convexity Poincaré gap, and reflected coupling. Supply full regularity assumptions and extension theorems. These are missing-infrastructure interfaces. |
| `ClipIdentities` | 318–349 | Piecewise formula, nonexpansiveness, ball preservation, h∘clip = α²h, lower bound on absolute value, and the explicit gradient-flow identity. |
| `DetectorExistence` | 465–501 | Given δ and α*, produce a, ω, f, β, c₀, c₁, C₁ with all support, smoothness, sign, and uniform mixture inequalities in one statement. |
| `StatisticDerivativeBounds` | 359–404 | Fix f and record bounds for the three empirical statistics, with constants independent of positive n and precise domains. State the a.e. Hessian bound separately for h. |
| `BoundaryProcessApproximation` | 411–455 | Under a constructed reflected Brownian law, state the regulator estimates and uniform normalized-distance approximation, including the supremum over initial boundary points. |
| `BoundaryDetector` | 503–542 | Return the uniform probability estimate and deterministic terminal-cold inclusion. Keep uniformity over α and t outside the n-limit. |
| `CorePotentialConvex` | 548–603 | Given fixed cutoffs and b, produce K₁, K₂, then D and a dimension threshold; prove convexity and symmetry of the actual potential. |
| `BaselineSpectralData` | 606–649, 701–709 | Construct the mixed eigenpair, prove its ordering and positivity, derive the root equation and strict inequalities, and prove the perturbation and conditional Neumann-gap statements. |
| `CoreMixedEigenvalueBounds` | 653–693 | Prove the exceptional-mass estimate and the two-sided eigenvalue inequality with fixed constants and a dimension threshold. |
| `CoreEvenSectorGap` | 695–755 | State conditional/marginal measures, differentiate the marginal, prove variance decomposition and estimates for weak gradients, and deduce a uniform separation from the odd eigenvalue. |
| `CoreFirstEigenpair` | 758–782 | Produce the simple first eigenpair, oddness, global normalization, boundedness, and well-defined face/maximal traces. |
| `GaussianPathConcentration` | 794–839 | State both free and stationary reflected versions with explicit error sequences bounded by C n^M exp(−cn), uniformly over initial Gaussian variance. Include the between-grid-point estimate. |
| `ColdPersistence` and `CoreColdBound` | 843–904 | First prove a persistence estimate with τ independent of b; then choose b to prove the eigenfunction bound, and only then choose D and n. |
| `LongitudinalSpectralRemainder` and `ProductProjection` | 908–951 | Separate the reflected OU mixing bound from the longitudinal rank-one expansion. Give norms, normalization, spectral gap, constants, and exact remainder estimates. |
| `GlobalNormalization` | 955–1050 | Prove the actual-process coupling, amplified-error estimate, uniform upper profile, and both bounds on c_n as separate lemmas before combining them. |
| `TransverseHeatBounds` | 1053–1098 | Package four conclusions: hot interior, clipped side, terminal clipping, and core side-wall. All four are consumed later. |
| `WingPotentialConvex` and `WingMixedGap` | 1118–1191 | State existence and invariance of a convex extension, positivity of r_m, potential convexity, and the fiberwise mixed gap. Distinguish the smooth identity from its Sobolev extension. |
| `WingNoConcentration` | 1194–1249 | Return a sup-norm bound by the core trace with an explicit error in ℓ, with m and n fixed. Prove transition-layer absorption separately. |
| `WingSpectralLimit` | 1245–1273 | Eigenvalue convergence, eventual simplicity, eventual oddness, normalized uniform core convergence, and compactness on the full fixed cylinder. These are separate outputs. |
| `WingTransportIdentification` and `WingFlowLimit` | 1275–1328 | Separate the distributional limit, invariance of backward characteristics, representation formula, and the m→∞ convergence to clipping. |
| `WeightedBoundaryHeat` | 1330–1429 | Separate interior lower, lateral boundary upper, terminal boundary upper, and early-time bounds. Then combine with uniform ℓ-limit transfer of heat trajectories. |
| `FiniteWeightedBase` | 1431–1440, 1726–1732 | Convert the iterated limiting assertion into a finite existence theorem returning all hypotheses needed by the barrel theorem. |
| `BarrelGeometryAndAngularGap` | 1469–1497 | State sufficient regularity/boundedness assumptions on V; prove radius positivity, convexity, marginal convergence, spherical averaging, and the angular spectral threshold. |
| `BarrelRadialEnergyAndSpectrum` | 1499–1541 | Exact energy formula, radial Poincaré inequality, compactness on the base, eigenvalue convergence, and eventual simplicity. |
| `BarrelOuterTraceLimit` | 1543–1586 | Mixed gap, barrier, uniform norm bounds, average/trace comparison, and convergence to the correctly normalized base eigenfunction. |
| `BarrelHeatApproximation` | 1588–1631 | Residual calculation, heat regularization estimates, mixed comparison, and uniform convergence in common coordinates. |
| `BarrelBoundaryAndRatio` | 1633–1647 | Full closure/boundary parametrization, convergence of maxima, positive denominator, and ratio convergence. |
| `FiniteParameterStability` | 1662–1695 | Prove the precise convex smoothing and spectral/heat stability result used by previous interfaces; make its dependency on the gradient theorem acyclic. |
| `LargeDimensionExistence` and `FinalLimit` | 1699–1749 | Finite accuracy selection, dimension arithmetic, lower bound for the supremum, and combination with a proved general-domain upper bound. |

**Two finite-accuracy statements would make the final assembly much cleaner.** The following are mathematical interface descriptions, not Lean code and not established lemmas.

For the weighted-base statement: for each admissible T and δ and each ε > 0, there exist a positive base dimension k and a finite bounded convex weighted pair (D,V), with all regularity and normalization conditions, whose first positive eigenvalue λ is simple, satisfies 2λT < 1, and obeys

`R_T(D,V) > exp(λ₀(T−δ)) − ε`.

For the barrel statement: for each such finite base and ε > 0, there exists p₀ such that **for every integer p ≥ p₀** there is an actual unweighted convex domain in dimension k+p with simple first positive Neumann eigenvalue and

`HS(K_p,u_p) > R_T(D,V) − ε`.

These formulations expose exactly the data the last step needs. Choose T and δ with exp(λ₀(T−δ)) sufficiently close to √e, allocate the error budget, fix the finite base, and set d₀ = k+p₀. For d ≥ d₀ take p = d−k and justify p ≥ p₀. This preserves the all-sufficiently-large-dimensions conclusion. The final limit still separately requires a formally proved upper bound and the real-supremum well-definedness facts.

**Quantifiers and representations that must be fixed before implementation.**

- Give n and p natural-number types and positive lower bounds; declare the intended types and lower bounds for m and ℓ. The prose treats m and ℓ as large real parameters, whereas p is explicitly an integer. Do not silently rely on divisions by n or m at zero.
- Preserve the order `(T,δ) → (α*,f,β,c₀,Θ) → (τ,b,D) → n → m → ℓ → p`. The auxiliary choices t₀ and K used in the logarithmic-time proof must also be fixed independently of n after their dependencies are fixed. Barrier constants depending on m must be chosen before ℓ.
- Replace every `o_n(1)`, `o_m(1)`, and `O(...)` needed by a theorem with an error function or quantified estimate. State which parameters are fixed, where a bound is uniform, and when the estimate starts to hold. In particular, do not exchange the limits in n, m, and ℓ.
- Distinguish probability measures from unnormalized restrictions. π_n is a normalized conditioned Gaussian law; `∫_{B_n} q_n dγ_v^⊗n` is an unnormalized restricted integral. Its missing mass must be estimated, not silently replaced by conditioning.
- Keep ordinary heat with generator Δ separate from weighted diffusion with generator Δ−∇V·∇. The two OU drifts −2y and −y/4 have different roles. Brownian scaling must preserve the √2 coefficient and variance 2t.
- Specify the equivalence class, regular representative, sign, and normalization of each eigenfunction. Switching between weighted L² normalization and positive global maximum one needs a theorem. Use the same convention when comparing eigenfunctions on changing domains.
- Treat `max`, `sup`, `essSup`, L∞ norm, and pointwise sup norm as different notions until their equivalence is justified. `HS` uses signed maxima, while several barriers use the supremum of the absolute value.
- State domains of definitions on the closure wherever boundary evaluation is used. Establish trace continuity or appropriate trace maps before using face values as data.
- For varying dimensions, use the paper's fixed-base pullbacks or explicitly varying spaces. Do not write uniform convergence of functions in different function spaces without a comparison map.
- Give clipping maps, the scalar empirical detector, trace envelopes, radial radius factors, and probability laws distinct Lean names. The repeated letters F, r, β, and c in the TEX are manageable prose notation but should not obscure the dependency graph.

The parts that are reasonable independent targets under the no-infrastructure constraint are clipping identities, explicit scalar inequalities and ODE-solution verification, derivative bounds for finite sums, fixed-time concentration estimates using existing MGF tools, selected smooth integral identities, and the final abstract finite-accuracy arithmetic. Each such target must be described as a partial result. Proving the two finite-accuracy interfaces by assuming the unavailable Neumann/heat results would not complete the original formalization.

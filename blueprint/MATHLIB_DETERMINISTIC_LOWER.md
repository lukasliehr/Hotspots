# Analytic lower construction and final dependency audit

The current mathematical route proves both conclusions of the unchanged `HotSpots.main`. The final section of `proofs/detailed_proofs.tex` constructs the finite lower base using the actual variational heat operators, then applies the actual barrel limit. This replaces every stochastic prerequisite needed by that route. It does not prove the retained general reflected-process statements.

This is a completed written mathematical preparation, not a Lean verification. All new results still need implementation and kernel checking in the later formalization stage. `READY_ROUTE.md` is the selected dependency order; `proofs/dependency-instantiations.json` records how conditional premises are supplied.

## What changed

Sixteen new proof units supply mixed/full heat comparison and Duhamel, actual product heat and its gap, Gaussian pairings, interval survival, actual core normalization and cold bounds, radial moments and the boundary detector, interior Gaussian comparison, all four transverse estimates, an explicit bounded flow, wing profile identification and heat estimates, the finite base, the actual barrel spectral application, and final assembly. The older interval ODE classification now explicitly reduces to its displayed elementary solutions and the supplied uniqueness proof.

The central Gaussian comparison uses **unnormalized restrictions** of centered Gaussian laws. If Q is the actual reflecting OU heat on the ball and v_s=1/2+(v−1/2)exp(−4s), then

    integral_B rho_v Q_s f <= integral_B rho_(v_s) f,  f >= 0.

Differentiating the pairing leaves the outward boundary flux R(2−1/v_s)rho, which is nonnegative for v_s in [1/2,1]. Static concentration therefore bounds the integrated exceptional-set heat without a path-staying theorem.

The uniform sharp gradient bound controls the core Rayleigh deficit under the product weight by exponentially small exceptional mass. The product spectral gap yields proximity to c_n phi. A one-dimensional Lipschitz-spike estimate controls the mean of the transverse supremum error. A positive supersolution a_t(Q_t g+M), whose gradient error has an integrable time bound, upgrades this to a uniform upper comparison. Evaluation at the actual maximum proves c_n tends to one. The weight-ratio weak test and product Duhamel then give the required hot Gaussian averages.

For cold points, a fixed statistical margin bounds the indicator of leaving the cold plateau by squared displacement divided by n. The actual Neumann quadratic moment and mixed/full domination bound its heat by Cs. Comparison with a constant-drift interval gives

    u_n(x,y) <= exp(2 tau) [exp(b A/2 − b² tau/4) + C b tau^(3/2)].

Choose tau small and then b=4A/tau. The right side tends to zero with tau. The moment constant is independent of b only after the dimension threshold is chosen; the proof keeps that order explicit.

At boundary starts, ordinary ball heat has expected radial deficit at most eight, proved by radial monotonicity and invariant volume. Radially flattening an explicit free OU Gaussian solution gives an actual Neumann comparison with residual at most C(1+radial deficit)/n. The heat variance identity then turns the positive detector mean into the required cold-set bound. The clipping kinks cause no regularity gap: the constructed scalar detector vanishes near both breakpoints.

An explicit caloric exponential barrier compares ordinary ball heat from zero with its restricted free Gaussian integral. Ordinary interval quadratic moments localize wing endpoints. These comparisons supply every interior, lateral and terminal estimate for the finite base; no process identification is used.

## Parameter and application audit

| Dependency-sensitive point | Discharge in the current proof |
|---|---|
| Fixed choices | Times → alpha → detector/cutoff → tau → b → D_* → n → m → ell → barrel dimension p. |
| Cold constants | Statistic margins are independent of b. The potential-gradient moment bound is uniform only on a dimension tail chosen after b and D_*. |
| Maximum normalization | Begins with the actual odd positive-half maximum-one state; controls product L2 error and then the original full maximum. |
| Gaussian mass and signs | Pairings use unnormalized restrictions. The boundary flux has sign 2−1/v. Discarded mass is exponentially small and is retained in the final estimate. |
| Product realization | Fubini weak identities and a complete product eigenbasis identify the actual operator; the projection lemma uses commuting fiber operators. |
| Boundary approximation | Cutoff derivatives, radial curvature terms and R²=4n are included. Variance and expectation bounds are uniform in n, alpha, time and starting boundary point. |
| Initial/boundary compatibility | Mixed survival starts in L2; derivative monotonicity uses compatible smooth approximations. Dirichlet comparison uses the actual order ideal. |
| Wing transport | The actual weighted test gives the distribution equation. The explicit bounded-flow construction discharges the specialized characteristic argument. |
| Barrel spectral upper bound | Smooth approximation and fiber Fubini prove lifted-test graph membership. Centering uses the changing marginal, and its Rayleigh denominator tends to one. |
| Barrel heat | Outer-zero tests extend to the fixed cylinder. Ordinary base heat supplies the weak residual. Send p to infinity before removing time regularization. |
| Final target | Full all-H1-test Neumann identities, a.e. lower-witness simplicity, signed maxima, unrestricted supremum multiplicity and every sufficiently large dimension are preserved. |
| Upper/lower logical order | The Gaussian upper corollary supplies its unconditional upper bound. Its lower-dependent final implication is not an input to the lower construction. |

The reviewed route has 204 proof units and one local definition. All proof units have explicit step contracts. Its declared graph is acyclic and excludes reflected-SDE, stochastic-calculus, diffusion-identification and optional Poisson packages. Closure checks validate metadata; the mathematical application review above is a separate part of the preparation.

## Pinned primitive source matches

Read-only inspection again confirmed Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`, with Lean 4.33.0. No Lean invocation occurred. Exact excerpts are saved in `proofs/mathlib-deterministic-lower-source.txt`.

| Primitive | Exact source and use |
|---|---|
| Complete continuous-function spaces | `ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace`, `Topology/UniformSpace/CompactConvergence.lean:432`; the compact interval is compactly coherent. Alternatively `BoundedContinuousFunction.instCompleteSpace`, `Topology/ContinuousMap/Bounded/Basic.lean:296`, gives the uniform-norm space directly. |
| Contraction fixed point | `ContractingWith.exists_fixedPoint`, `Topology/MetricSpace/Contracting.lean:95`. The proof also supplies its geometric Picard iteration explicitly; the step is chosen with contraction constant below one half. |
| Vector-valued FTC | `intervalIntegral.integral_hasDerivAt_right`, `MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean:725`. Continuous integrands on a compact interval meet interval integrability and measurability hypotheses. |
| Integral norm estimate | `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory/Integral/Bochner/Basic.lean:934`; finite continuous and norm-integrably dominated sources are used. |
| Gaussian integral | `integral_gaussian`, `Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean:211`. All Gaussian precision parameters used here are strictly positive. Finite products, differentiation and elementary integration by parts produce the displayed formulas. |

The rest of the primitive leaves are covered by the earlier focused source audits: `MATHLIB_LOCAL_ANALYSIS.md` for weak-test uniqueness, Rademacher and convolution; `MATHLIB_WEAK_FORM_REDUCTION.md` for L2, Riesz and compact self-adjoint spectrum; `MATHLIB_CONVEX_DOMAIN_REDUCTION.md` for finite-measure approximation and affine integration; `MATHLIB_SPHERICAL_REDUCTION.md` for Gaussian and polar measure; `MATHLIB_NEUMANN_REGULARITY.md` for finite chart, implicit-function, reflection and derivative primitives; and `MATHLIB_GAUSSIAN_UPPER.md` for Gaussian heat integrals and the upper argument. Their exact excerpts are included in the package. General PDE, reflected SDE, spherical spectral and transport libraries are not imported as missing assumptions.

The earlier optional Poisson comparison and conditional stochastic proofs remain in the supplement for provenance. Their statements are not certified by this replacement and are excluded from `proofs/ready-route.json`.

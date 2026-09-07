> **Current completion update:** the selected mathematical route is complete; see [READINESS_AUDIT.md](READINESS_AUDIT.md), [READY_ROUTE.md](READY_ROUTE.md) and [MATHLIB_DETERMINISTIC_LOWER.md](MATHLIB_DETERMINISTIC_LOWER.md). Earlier unresolved-status descriptions below record prior milestones. The explicit later constructions and analytic replacements determine current scope; no Lean completion is claimed.

# Boundary, parity and lowest-eigenvalue proof paths

This update adds seventeen mathematical proofs. It contains no Lean code or scaffold and does not run the Lean checker. The purpose is to prepare the complete rigorous path requested by the user; implementation belongs to a later stage. The path is still incomplete where identified below.

The actual Mathlib checkout was rechecked at `db584cd6d46c92f209a44c0f1c829460d327499d`. The focused source excerpts are in [mathlib-boundary-source.txt](proofs/mathlib-boundary-source.txt). Earlier polar, weak-graph, density, compactness and scalar-chain source evidence remains applicable.

## Existing primitives and precise scope

| Declaration or definition | Import | Application and limits |
|---|---|---|
| `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.tsupport_eq`, `ContDiffBump.contDiff` | `Mathlib.Analysis.Calculus.BumpFunction.Basic` | Choose inner and outer radii strictly between a ball and the domain boundary. These give a smooth cutoff equal to one on the smaller closed ball and compact support in the larger ball in finite dimension. Check the norm's smooth-bump instance; Euclidean space has it. |
| `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae` | `Mathlib.MeasureTheory.Integral.Bochner.Basic` | A nonnegative a.e. integrable function has zero integral exactly when it vanishes a.e. Used to exclude a nonzero, constant-sign ground eigenfunction orthogonal to the positive ground state. Integrability is a separate Cauchy-Schwarz obligation. |
| `MeasureTheory.integral_pos_iff_support_of_nonneg_ae` | Same | Alternative strict-positivity statement; its support must have positive measure. |
| `MeasureTheory.MeasurePreserving.integral_comp` | Same | Requires both a measure-preserving map and a measurable embedding. Apply to the coordinate reflection after proving its absolute determinant is one and transporting the weight. The theorem alone does not establish those hypotheses. |
| `intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt` | `Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts` | Ordinary integration by parts for smooth radial approximants, with interior differentiability, endpoint continuity and integrable derivatives. This is not an arbitrary AC integration-by-parts theorem. The weak result follows by the supplied graph-density and trace-continuity proof. |
| `IsPreconnected` | `Mathlib.Topology.Connected.Basic` | The definition rules out an open disjoint partition with both parts meeting the domain. It is used to propagate the local zero-or-positive-a.e. alternative. Countable Euclidean covers are still required to combine exceptional sets. |

Primary source links: [smooth cutoffs](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/Basic.lean), [Bochner integration](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean), [smooth integration by parts](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean), [connectedness](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean).

These are existing primitive statements, not existing domain positivity, parity or curved-boundary theorems. The latter are proved in the supplement. No general surface measure or trace-space construction is required for this particular barrel comparison argument.

## The new deductions

1. **Smooth multiplier:** use the original compact-test weak identity with the product test. This makes the localized reciprocal test admissible without a new weak-product theorem.
2. **Logarithmic estimate:** test a nonnegative weak eigenfunction with eta squared divided by u+epsilon. A globally C1 reciprocal extension and the previously proved scalar chain rule give the exact gradient. Nonnegative eigenvalue yields a local gradient bound for log(u+epsilon) independent of epsilon.
3. **Positivity a.e.:** if a relatively compact ball contained positive-measure zero and positive sets, its logarithmic variance would diverge as epsilon tends to zero. The cell Poincare bound prevents this. Connectedness and a countable cover propagate the resulting alternative to the whole domain.
4. **Lowest-eigenvalue simplicity:** absolute value preserves energy; quadratic variation gives the eigenidentity. If a ground eigenfunction changed sign, both sign parts would also minimize, contradicting positivity a.e. An orthogonal nonzero ground state is then impossible. The minimization space must have no mean-zero constraint and must be stable under truncations.
5. **Cylinder gluing:** longitudinal AC integration by parts retains the difference of the two traces at the interface. Equal traces cancel it. Transverse compact tests can be cut off in the longitudinal coordinate without an extra derivative term. Full smooth density proves the necessary trace agreement.
6. **Parity:** coordinate reflection transports the actual weak gradient. Even extension always glues; odd extension glues exactly for zero half-trace. Normalized norm and energy are preserved; unnormalized integrals double.
7. **Weak eigenfunction correspondence:** split every full graph test into its even and odd parts and use the appropriate half-form identity. This proves both directions without classical boundary fluxes.
8. **Core spectral separation:** a half Neumann gap strictly above the lowest mixed eigenvalue gives the simple first full eigenvalue and oddness. The later MATHLIB_MARGINAL_REDUCTION.md supplies the actual half gap by Gaussian-ball calculus and a density perturbation; it removes that condition for the core application.
9. **Radial rays:** a smooth sequence with summable squared graph errors, polar integration and Tonelli yields actual AC representatives on almost every ray. A countable family of intervals away from zero avoids any uncountable-null-set argument.
10. **Anchored radial inequality:** the exponential substitution gives an endpoint-anchored estimate with constant 4/p squared. Finite-interval integration by parts retains the nonpositive terminal term rather than claiming it vanishes at infinity.
11. **Outer trace:** endpoint evaluation along those rays is bounded into L2 of the base marginal times normalized sphere measure. Its squared norm is at most twice the interior squared norm plus 8 R_star squared / p squared times transverse energy. Positivity and truncation commutation follow from AC representatives.
12. **Mixed gap:** the kernel of this trace has gap p squared / (4 R_star squared), hence p/(8T) on the actual barrel. Compact spectral realization and lowest-eigenvalue simplicity apply to this concrete kernel. There is no imposed vertical Dirichlet condition.
13. **Radial Green identity:** integrate only in radius for smooth approximants, then pass all three terms by graph and trace convergence. The endpoint coefficient for normalized volume is p B_prime(R)/R. No curved-domain divergence theorem is used.
14. **Mixed comparison:** the negative part is an admissible trace-zero test. The strict gap then forces it to vanish.
15. **Barrier bound:** the explicit exponential has the required weak residual by the radial Green identity. Comparing Q b plus/minus u bounds the essential interior supremum by exp(C0 T) times the essential outer trace norm. The required bounds on p are stated explicitly.
16. **Residual comparison:** compare (delta+eta)b plus/minus z to obtain the quantitative error estimate. The weak residual itself remains a hypothesis to be justified for the heat lift.
17. **Trace versus average:** the anchored inequality and Jensen give a direct L2 error at most 8T lambda_p/p in squared norm for normalized barrel eigenfunctions. This bound does not require a Lipschitz estimate, but it is not uniform convergence.

## What this discharges, and what it does not

The barrel mixed gap and its comparison principle now have a proof for an explicitly constructed trace kernel. They can replace those particular uses of a general curved-boundary trace/divergence interface. The actual cylinder odd/even correspondence and a.e. lowest-ground-state simplicity are also supplied.

The trace is defined on the parameter space D times the sphere, with base marginal measure. It agrees a.e. with boundary evaluation when a continuous closure representative already exists. We do not assert an unproved equality with a Hausdorff-surface Sobolev trace, construct a trace on the vertical boundary, or upgrade essential bounds to pointwise bounds without the stated continuity hypothesis.

Remaining requirements include wing-specific extensions, closure and heat-gradient regularity with the needed uniform constants, pointwise positivity where needed, actual reflected/killed diffusions and their identification, and the universal upper bound with matching hypotheses. The proof-path stage is complete only when these obligations have been discharged mathematically and the imported results have matching pinned Mathlib statements. Lean implementation and kernel verification will follow later; their absence is not itself a missing proof-path deliverable.

## File order

Put smooth multipliers, gluing and the graph parity decomposition in DomainSobolev. Put the logarithmic estimate, positivity-a.e. and the general lowest-eigenvalue simplicity result in NeumannSpectrum. The core weak parity correspondence and half-gap application belong in Core/SpectralGap. Keep the ray trace, actual outer mixed kernel, radial Green identity and quantitative comparisons in Barrel/OuterTrace; that application file may import the generic spectrum result, but the spectrum file must not import the barrel application.

> **Current completion update:** the selected mathematical route is complete; see [READINESS_AUDIT.md](READINESS_AUDIT.md), [READY_ROUTE.md](READY_ROUTE.md) and [MATHLIB_DETERMINISTIC_LOWER.md](MATHLIB_DETERMINISTIC_LOWER.md). Earlier unresolved-status descriptions below record prior milestones. The explicit later constructions and analytic replacements determine current scope; no Lean completion is claimed.

# Focused Mathlib follow-up for the new local arguments

Inspected on 7 September 2026 against the project's actual pinned checkout, commit `db584cd6d46c92f209a44c0f1c829460d327499d`. This was source inspection only: no new Lean code was written and none of the new proof steps was compiled. The earlier type checks recorded in REUSE.md remain separate evidence.

The full pinned source contains useful ingredients for the interval and local characteristic arguments. This narrows the missing work; it does not establish the domain spectral or stochastic theories.

| Inspected declaration | File/import | Exact role and remaining adaptation |
|---|---|---|
| `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` | `Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff` | Open-set fundamental lemma. Requires local integrability on the open set, smooth compact tests with entire topological support inside it, and zero integrals. Use for a zero interval distribution and for conversion of a locally integrable transport expression to an a.e. equality. |
| `LipschitzOnWith.extend_real` | `Mathlib.Topology.MetricSpace.Lipschitz` | Produces an ambient real-valued extension with the same Lipschitz constant and equality on the set. This avoids introducing a partition-of-unity development for the local integration-by-parts step. |
| `LipschitzWith.integral_lineDeriv_mul_eq` | `Mathlib.Analysis.Calculus.Rademacher` | Integration by parts for two real Lipschitz functions when the second has compact support. It uses the line derivative and the negative direction on the right. A compact smooth test is globally Lipschitz; identify line derivatives with the relevant Fréchet derivative a.e. |
| `LipschitzWith.ae_differentiableAt` | `Mathlib.Analysis.Calculus.Rademacher` | Rademacher for finite-dimensional real spaces and additive Haar measure. It supplies a.e. differentiability, not a license to apply an a.e. PDE on an arbitrarily chosen characteristic curve. |
| `LipschitzOnWith.ae_differentiableWithinAt` | `Mathlib.Analysis.Calculus.Rademacher` | Restricted-measure version on a measurable set; on an open set turn within differentiability into ambient differentiability at its points. |
| `HasCompactSupport.hasFDerivAt_convolution_right` | `Mathlib.Analysis.Calculus.ContDiff.Convolution` | Differentiates convolution by differentiating its compact C1 factor. The local proof must use integration by parts to move that derivative onto the Lipschitz function and check the sign. It does not itself state the commutator estimate. |
| `HasCompactSupport.contDiff_convolution_right` | `Mathlib.Analysis.Calculus.ContDiff.Convolution` | Smoothness from a smooth compact factor and local integrability. The positive normalized bump and its rescaling still need to be instantiated. |
| `IsPicardLindelof.exists_eq_forall_mem_Icc_eq_picard` | `Mathlib.Analysis.ODE.PicardLindelof` | Integral-form local existence under the full `IsPicardLindelof` hypotheses. This source inspection is not a type check of the global-in-time bounded-field flow used in the supplement. Check uniqueness, continuation and parameter bounds before marking that construction complete. |

Source excerpts with theorem signatures are saved in [mathlib-local-analysis-source.txt](proofs/mathlib-local-analysis-source.txt). The Rademacher and convolution declarations were inspected in the pinned source; some excerpts include proof context. These excerpts are documentation, not added Lean source files.

Authoritative pinned sources: [fundamental lemma](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean), [Lipschitz extension](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/MetricSpace/Lipschitz.lean), [Rademacher and integration by parts](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/Rademacher.lean), [convolution](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ContDiff/Convolution.lean), [Picard–Lindelöf](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/ODE/PicardLindelof.lean).

The local commutator plus the ball's radial-sign condition gives a route for the *specific* wing equation. It does not prove every case of the original generic transport input. It also does not supply weighted-domain H1 density, Rellich compactness, Neumann spectral realization, strong reflected SDEs, the external upper bound. The previous no-additional-infrastructure constraint is still in force.

The later [spherical follow-up](MATHLIB_SPHERICAL_REDUCTION.md) finds existing general polar-coordinate measure theory and supplies an elementary route to the sphere gap. The earlier absence of a suitable spherical eigenvalue theorem does not mean that polar integration is absent.

## Subsequent weak-form update

The later [weak-form reduction](MATHLIB_WEAK_FORM_REDUCTION.md) supplies explicit weak-gradient uniqueness/closedness and the exact Showcase correspondence, constructs the Riesz resolvent, and discharges the interval spectral-form prerequisite. Earlier references in this source-inspection note to those items as unresolved describe its original scope. Higher-dimensional density, traces, compact inclusions and diffusion identification remain unresolved. All new Lean implementations are still unverified.

## Subsequent convex-domain update

The later [convex-domain reduction](MATHLIB_CONVEX_DOMAIN_REDUCTION.md) now proves ambient smooth density and compact inclusion on bounded convex domains, chain/truncation rules, cylinder longitudinal traces, mixed compact realization and a.e. heat order properties. Its application corollary discharges the domain density premises in the actual core and barrel arguments. The core mixed eigenvalue comparison no longer requires strict positivity or generic mixed smooth density. Earlier unresolved-status descriptions in this note are historical; curved-boundary estimates, reflection/regularity and diffusion construction/identification remain unresolved. None of the new compositions has been Lean-checked.

## Subsequent boundary and parity update

MATHLIB_BOUNDARY_REDUCTION.md supplies later mathematical proofs of a.e. lowest-ground-state positivity/simplicity, cylinder gluing/parity and the parameterized barrel outer trace, mixed gap and comparison. CURRENT_PROOF_PATH.md gives the exact scope of these replacements; broader or pointwise claims remain separate. These later deductions supersede corresponding missing-specialization descriptions above. No Lean code or scaffold was written.

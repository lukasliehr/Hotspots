> **Current completion update:** the selected mathematical route is complete; see [READINESS_AUDIT.md](READINESS_AUDIT.md), [READY_ROUTE.md](READY_ROUTE.md) and [MATHLIB_DETERMINISTIC_LOWER.md](MATHLIB_DETERMINISTIC_LOWER.md). Earlier unresolved-status descriptions below record prior milestones. The explicit later constructions and analytic replacements determine current scope; no Lean completion is claimed.

# Spherical averaging and gap: a more direct route

The 7 September 2026 follow-up inspected the actual pinned Mathlib checkout at `db584cd6d46c92f209a44c0f1c829460d327499d`. It found existing generalized polar integration and standard-Gaussian isometry invariance. These are source checks, not new Lean type checks. The earlier audit's absence of a suitable spherical eigenvalue theorem should not be interpreted as absence of polar measure theory.

The new TeX argument does not use a spherical eigenvalue theorem. It proves Gaussian Poincaré by covariance interpolation, transfers it to the sphere using a degree-one homogeneous extension, and constructs the required angular projection directly on the actual domain H1 space.

## Existing declarations to use

| Declaration | Import | Role and side conditions |
|---|---|---|
| `MeasureTheory.Measure.toSphere` | `Mathlib.MeasureTheory.Constructions.HaarToSphere` | Existing measure on the unit sphere subtype of a finite-dimensional normed real space. Normalize this measure; do not introduce a new abstract area measure. |
| `MeasureTheory.Measure.toSphere_apply_univ` | Same | Its total mass is `finrank * volume (ball 0 1)`. Positive dimension and positive finite ball volume justify normalization. |
| `MeasureTheory.Measure.toSphere_real_apply_univ` | Same | Real-valued total-mass formula, useful after finiteness is known. |
| `MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd` | Same | Maps the comap of Lebesgue measure on the punctured space to `toSphere.prod (volumeIoiPow (finrank - 1))`. The angular factor comes first. The actual exponent is dimension minus one. |
| `MeasureTheory.Measure.volumeIoiPow` | Same | The measure on the positive-radius subtype with density `r ^ n`; instantiate `n=p-1`, not `n=p`. |
| `ProbabilityTheory.stdGaussian_map` | `Mathlib.Probability.Distributions.Gaussian.Multivariate` | Invariance under a linear isometry equivalence of finite-dimensional real inner-product spaces. Use the Euclidean sum norm on the block rotation space. |
| `ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis` | Same | Expresses the standard Gaussian via the actual product of scalar standard Gaussians and an orthonormal coordinate map. This supports the product density and coordinate moments. |
| `ProbabilityTheory.map_pi_eq_stdGaussian` | Same | Specialization to EuclideanSpace via the `toLp 2` coordinate map. |
| `ProbabilityTheory.integral_gaussianReal_eq_integral_smul` | `Mathlib.Probability.Distributions.Gaussian.Real` | Scalar Gaussian integrals as integrals against its density, with nonzero variance. |

The source excerpts and signatures are saved in [mathlib-spherical-source.txt](proofs/mathlib-spherical-source.txt). Read their surrounding variable/typeclass declarations before applying them. In particular the polar theorem is a theorem about a subtype/comap measure; it is not stated as an unrestricted iterated real integral. Removing the null origin, applying the measure-preserving integral theorem, normalizing the finite sphere measure and using Fubini produce the formula in the supplement.

Primary sources: [generalized polar measure](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean), [multivariate Gaussians](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Probability/Distributions/Gaussian/Multivariate.lean), [scalar Gaussians](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Probability/Distributions/Gaussian/Real.lean).

## Mathematical reduction

1. Prove Gaussian integration by parts with polynomial domination and no remaining infinite endpoint term.
2. For independent standard Gaussian vectors X,Y, differentiate E[f(X)f(X cos t + Y sin t)]. Two Gaussian integration-by-parts identities cancel the Hessian terms. Integrating sin(t) gives the sharp Gaussian variance constant one.
3. Pass from smooth functions with bounded first/second derivatives to all Lipschitz functions by mollification, proving derivative convergence at differentiability points rather than assuming it from uniform convergence.
4. Normalize the existing polar measure. A radially weighted Gaussian product then gives independence of radius and direction, with E|X|²=p.
5. For a mean-zero spherical function f, use F(rω)=r f(ω). Its variance is p times the spherical squared norm, while its gradient energy is the sum of that squared norm and the tangential energy. Gaussian Poincaré therefore gives the exact sphere constant 1/(p-1).
6. Define the angular averaging projection by an actual conditional integral. Prove its L2 contraction, idempotence, gradient formulas and energy orthogonality first for ambient smooth functions and then pass by actual domain smooth density and weak-gradient closedness.
7. Test a low Neumann eigenfunction against its angular-mean-zero part. This excludes that part below (p-1)/R_max², without assuming simplicity.
8. Obtain radial Sobolev coordinate identities by projecting smooth approximants and proving convergence of the profile and both derivatives. Pass the radial variance inequality from the smooth profiles, avoiding any unproved regularity claim about arbitrary a.e. sections.

The last projection/radial steps remain conditional on the actual barrel's domain H1 density and closedness. They do not construct Rellich compactness, trace theory, a Neumann spectral realization, heat semigroups or reflected diffusions. The Gaussian and scalar sphere calculations can be attempted independently using the listed existing APIs and the supplied elementary proofs, within the user's constraint on additional infrastructure.

## Subsequent weak-form update

The later [weak-form reduction](MATHLIB_WEAK_FORM_REDUCTION.md) supplies explicit weak-gradient uniqueness/closedness and the exact Showcase correspondence, constructs the Riesz resolvent, and discharges the interval spectral-form prerequisite. Earlier references in this source-inspection note to those items as unresolved describe its original scope. Higher-dimensional density, traces, compact inclusions and diffusion identification remain unresolved. All new Lean implementations are still unverified.

## Subsequent convex-domain update

The later [convex-domain reduction](MATHLIB_CONVEX_DOMAIN_REDUCTION.md) now proves ambient smooth density and compact inclusion on bounded convex domains, chain/truncation rules, cylinder longitudinal traces, mixed compact realization and a.e. heat order properties. Its application corollary discharges the domain density premises in the actual core and barrel arguments. The core mixed eigenvalue comparison no longer requires strict positivity or generic mixed smooth density. Earlier unresolved-status descriptions in this note are historical; curved-boundary estimates, reflection/regularity and diffusion construction/identification remain unresolved. None of the new compositions has been Lean-checked.

## Subsequent boundary and parity update

MATHLIB_BOUNDARY_REDUCTION.md supplies later mathematical proofs of a.e. lowest-ground-state positivity/simplicity, cylinder gluing/parity and the parameterized barrel outer trace, mixed gap and comparison. CURRENT_PROOF_PATH.md gives the exact scope of these replacements; broader or pointwise claims remain separate. These later deductions supersede corresponding missing-specialization descriptions above. No Lean code or scaffold was written.

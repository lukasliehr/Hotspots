> **Current completion update:** the selected mathematical route is complete; see [READINESS_AUDIT.md](READINESS_AUDIT.md), [READY_ROUTE.md](READY_ROUTE.md) and [MATHLIB_DETERMINISTIC_LOWER.md](MATHLIB_DETERMINISTIC_LOWER.md). Earlier unresolved-status descriptions below record prior milestones. The explicit later constructions and analytic replacements determine current scope; no Lean completion is claimed.

> **Later update:** MATHLIB_GAUSSIAN_UPPER.md now proves the eventual upper bound needed by the exact main theorem. The Poisson comparison in the earlier route is optional and unused. Read that record and CURRENT_PROOF_PATH.md for current dependencies; the discussion below records the earlier expansion.

# Direct weak-form reduction of the asymptotic upper bound

The latest expansion adds eleven proof units: ten proved analytic or scalar statements and one explicitly conditional final reduction. It replaces the upper route's sharp ball eigenvalue and Bessel asymptotic calculations with elementary estimates. **The upper theorem is still not proved from Mathlib**: a specific Poisson superlevel comparison remains an unproved premise.

This is mathematical preparation only. No Lean code, scaffold or checker run was produced. The original Showcase statement, including signed maxima and all first eigenspaces, remains unchanged. The no-additional-infrastructure constraint remains binding.

## The reduced argument

For an admitted witness on D in dimension d>=6, put mu equal to its actual first positive Neumann eigenvalue and B equal to its positive signed frontier maximum. Let A be the centered ball of the same volume, with radius R.

1. The actual compact-test Dirichlet space is an order ideal in the weak graph. Its energy inner product and Riesz representation construct the zero-boundary Poisson inverse K_D, with positivity and norm bound 1/lambda_D.
2. For mu<lambda_D, Riesz in the coercive inner product energy-mu*L2 constructs u_(mu,D) in 1+V0(D). Its iterates f_0=1, f_(n+1)=1+mu*K_D f_n converge in L2 with a geometric error bound. No elliptic regularity is needed for this convergence.
3. The strict Dirichlet-Neumann comparison already proved in the preceding expansion gives mu<lambda_D(D). The exact positive-part test gives psi/B<=u_(mu,D) almost everywhere. Closure continuity is already supplied by the original ratio predicate.
4. Summing the coordinate Rayleigh inequalities about the centroid gives mu times the moment of inertia <=d times volume. The equal-volume ball minimizes that moment by a direct comparison of the two set differences. A polar power integral therefore gives **mu*R^2<=d+2**.
5. Completing the square for compact tests gives **lambda_D(A)>=d^2/(4R^2)**, strictly larger than (d+2)/R^2 for d>=6. Thus the actual ball boundary-one solution exists at the same mu.
6. Put a_d=(d-sqrt(d^2-4d-8))/4. The ambient smooth function exp(a_d*(1-|x|^2/R^2)) has boundary value one and satisfies (-Delta-mu)v>=0. An actual weak positive-part test proves u_(mu,A)<=exp(a_d).
7. The only remaining upper premise is the Poisson comparison stated below. It compares every domain iterate to its ball iterate. An explicit polynomial formula supplies the ball iterates and their radial monotonicity. A proved measure-theoretic lemma passes the superlevel relation through the two L2 limits.
8. Conditional on that premise, psi/B<=exp(a_d). Rationalization proves a_d->1/2, so exp(a_d)->sqrt(e).

The known paper's Section 2 uses a Dirichlet comparison, Talenti rearrangement and a sharp Neumann eigenvalue comparison; its asymptotic corollary uses the ball solution. The supplement supplies its own nonsharp spectral and explicit-barrier deductions, sufficient for the limit. See the primary [de Dios Pont–Hsu–Taylor paper](https://arxiv.org/html/2508.16321v1#S2). This source is mathematical background, not an available Mathlib theorem.

## Exact remaining upper premise

For d>=6, D bounded nonempty open convex, A=B(0,R) of equal volume, f>=0 in L2(D), and g a nonnegative radially nonincreasing polynomial in |x|^2 on A, require:

> If volume{f>alpha}<=volume{g>alpha} for every real alpha, then volume{K_D f>alpha}<=volume{K_A g>alpha} for every real alpha.

Both inverse operators must be those already constructed on the actual weak compact-test closures. No unspecified classical solution may replace them. This is a restricted Talenti-type Poisson comparison, labeled (P) in the TeX. A mere bound on the suprema of f and g is not enough to perform this induction.

The premise is **unproved**. The focused named-source search found no matches for Talenti, Weinberger, Faber–Krahn or symmetric decreasing rearrangement in the pinned Mathlib source. This is source-search evidence, not an exhaustive proof of absence. Standard proofs of the missing premise use substantial geometric measure arguments; those arguments have not been silently added or authorized as new infrastructure. A complete proof from existing primitives or another complete replacement is still required.

The conditional corollary is not a proof of input:upper. Its explicit hypotheses must remain visible in every dependency record, and must not become new axioms or assumptions of HotSpots.main.

## Individual proof units and proposed files

| Label | Supplied argument | Proposed later file |
|---|---|---|
| lem:dirichlet-order-ideal | Approximate g in V0 by positive parts of compact tests; min(h,g_j) is compactly supported and converges in the actual graph. | Foundations/DomainSobolev |
| prop:dirichlet-poisson-inverse | Equivalent complete energy norm, Riesz, uniqueness, linearity, coercive operator bounds, and positivity by a negative-part test. | Foundations/NeumannSpectrum |
| prop:subcritical-dirichlet-solution | Riesz in energy-mu*L2; boundary-one affine space, positivity, parameter order, actual fixed-point identity and geometric L2 iteration error. | Foundations/NeumannSpectrum |
| prop:neumann-dirichlet-majorant | Continuous-zero-boundary positive part and the order ideal admit the exact comparison test; the strict gap kills it. An a.e. upper bound transfers to the signed closure maximum. | External/HotSpotsUpperBound |
| lem:volume-inertia-bound | Coordinate Rayleigh tests, centroid, equal-volume set-difference comparison, and an explicit polar moment integral. | External/HotSpotsUpperBound |
| lem:ball-dirichlet-coercivity | Complete the square with grad(h)+alpha*x*h; compact integration by parts and graph density give d^2/(4R^2). | External/HotSpotsUpperBound |
| lem:ball-exponential-majorant | Compute the smooth exponential residual and use a V0 positive-part test. No regularity of the unknown ball solution is used. | External/HotSpotsUpperBound |
| lem:ball-poisson-polynomials | Explicit inverse for every finite polynomial in |x|^2; polynomial differentiation includes the origin, and one radial integral proves monotonicity. | External/HotSpotsUpperBound |
| lem:tail-order-l2-limit | Two error-set inclusions and squared-L2 Markov bounds, followed by measure continuity from below, preserve every real-threshold inequality. | External/HotSpotsUpperBound |
| lem:upper-barrier-asymptotic | Rationalize a_d and use elementary square-root/exponential limits, with all denominators and discriminants checked. | External/HotSpotsUpperBound |
| cor:upper-talenti-reduction | Conditional induction using (P), two L2 limits, signed-max transfer, eventual real-supremum bounds and the final limit implication. | External/HotSpotsUpperBound |

These are proposed file locations only. They reuse the existing module plan and do not create Lean files. The mathematical properties of the new operators and subspace are proved; no general trace or elliptic-regularity package is assumed for these deductions.

## Pinned Mathlib source evidence

Revision: db584cd6d46c92f209a44c0f1c829460d327499d. The exact inspected signatures are preserved in [mathlib-upper-reduction-source.txt](proofs/mathlib-upper-reduction-source.txt). The earlier weak-form, ratio-basics and local-calculus records cover Riesz, the actual graph, truncations and compact testing.

| Existing ingredient | Verified source and application conditions |
|---|---|
| MeasureTheory.Measure.toSphere_real_apply_univ and measurePreserving_homeomorphUnitSphereProd | [HaarToSphere.lean, lines 92 and 142](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L92). Finite-dimensional real Euclidean Haar measure; sphere mass d times unit-ball volume. Remove the null origin and integrate radius^(d+1) for the moment. |
| MeasureTheory.Measure.addHaar_ball_of_pos | [Lebesgue/EqHaar.lean, line 445](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L445). Radius R must be positive; finrank is the actual dimension. Convert finite ENNReal volumes to real volumes before dividing. |
| MeasureTheory.integral_finsetSum and integral_mono_ae | [Bochner/Basic.lean, lines 246 and 627](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L246). Every coordinate-square and set-difference integrand is integrable by boundedness and finite measure. Use the current camel-case finite-sum name; integral_finset_sum is deprecated in this revision. |
| MeasureTheory.mul_meas_ge_le_integral_of_nonneg | [Bochner/Basic.lean, line 1129](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1129). Apply to the integrable nonnegative squared error and threshold epsilon^2>0; the strict error set lies in the corresponding non-strict level set. Finite total measure makes real-volume manipulations legitimate. |
| MeasureTheory.tendsto_measure_iUnion_atTop | [MeasureSpace.lean, line 648](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/MeasureSpace.lean#L648). The thresholds alpha+2/k decrease for positive integers; the superlevel sets increase to the desired strict superlevel set. Convert from ENNReal limits only after finite bounds are supplied. |
| integral_pow; tendsto_pow_atTop_nhds_zero_of_lt_one | [Integrals/Basic.lean, line 173](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L173) and [SpecificLimits/Basic.lean, line 188](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecificLimits/Basic.lean#L188). The first is an interval integral of a natural power; the second needs 0<=mu/lambda_D<1. |
| Real.continuous_sqrt, sq_sqrt, sqrt_sq and sqrt_mul | [Real/Sqrt.lean, line 126](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Real/Sqrt.lean#L126), and lines 178, 181 and 366. Prove d>=6, positive discriminant and d>0 before rationalization and scaling of the square root. |
| Real.hasDerivAt_exp and contDiff_exp | [ExpDeriv.lean, lines 267 and 271](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean#L267). Compose with the ambient quadratic polynomial; compute each coordinate derivative and sum. |

These are source matches, not new elaboration or kernel checks.

## Why eventual boundedness is enough

Showcase defines a real supremum. A lower comparison with an element of the ratio set needs boundedness above, which the conditional argument supplies for every d>=6. The limit only concerns a tail. Intersect the lower construction's tail, d>=6, and the barrier's asymptotic tail before invoking the supremum order laws.

Thus this replacement path need not prove a uniform ratio bound in dimensions two through five to deduce the exact main theorem's second conjunct. It does not claim such low-dimensional bounds or discharge a broader input demanding them. The first conjunct, including simplicity and every sufficiently large dimension, remains an independent lower-construction obligation.

## Progress and remaining scope

The upper/assembly work-area estimate advances from 25% to 40% because explicit weak comparison, a sufficient volume eigenvalue estimate, the barrier and its asymptotics now have proofs. The weighted provisional score becomes 62.25%; the reported overall estimate stays **about 60%**, at the existing coarse resolution. This is a judgment about preparation, not a probability of correctness or a percentage of Lean code completed.

The complete path still needs the actual smooth-heat realization and further boundary heat estimates, stochastic construction/identification or a complete replacement, the stated Poisson comparison or another upper proof, and unconditional dependency closure to the original main theorem. More pages and a successful document build do not discharge any of those obligations.


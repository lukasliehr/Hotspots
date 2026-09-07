> **Current completion update:** the selected mathematical route is complete; see [READINESS_AUDIT.md](READINESS_AUDIT.md), [READY_ROUTE.md](READY_ROUTE.md) and [MATHLIB_DETERMINISTIC_LOWER.md](MATHLIB_DETERMINISTIC_LOWER.md). Earlier unresolved-status descriptions below record prior milestones. The explicit later constructions and analytic replacements determine current scope; no Lean completion is claimed.

> **Later route update:** [MATHLIB_NEUMANN_REGULARITY.md](MATHLIB_NEUMANN_REGULARITY.md) supplies the actual finite-order Neumann heat realization, sharp gradient estimate, closure heat continuity, uniform core/wing bounds, barrel heat/maxima passage and analytic OU mixing. Earlier unresolved descriptions of those premises below are historical. The finite weighted-base hot/cold construction and remaining process/identification dependencies are still incomplete. Current stage: mathematical preparation only.

# Convex Nash inequality and essential regularity: mathematical reduction

This update gives twelve detailed proof units. It constructs an inhomogeneous Nash inequality from convex geometry and the previously proved actual weak graph. Applied to the constructed spectral semigroup, it proves essential boundedness of every actual full Neumann eigenfunction and every constructed mixed cylinder eigenfunction. Two additional bridge lemmas prove exactly what follows once an essential gradient bound or a common Lipschitz bound is supplied.

No Lean code, scaffold or compiler check was created or run. This is a mathematical proof path and focused source inspection. The sharp gradient bound, pointwise positivity, heat/diffusion identification and full main theorem remain unresolved. The new estimates do not close those interfaces.

## Fixed context and explicit constants

Let D be a nonempty bounded open convex subset of Euclidean d-space, d>=1. The positive weight satisfies 0<m<=w<=M<infinity a.e.; Z is its integral and nu=w/Z is a probability. Choose B(a,r) contained in D and closure D contained in the closed radius-R ball, with 0<r<=R. Write s=R+r and v_d for the unit-ball volume. All norms below use nu unless explicitly marked otherwise.

The proofs keep the following positive constants:

- Local volume: c_0=v_d(r/(2s))^d, so volume(D intersect B(x,rho))>=c_0 rho^d for x in closure D and 0<rho<=s.
- Cell mass: b=(m v_d/Z)(r/(4s))^d, so each epsilon-cell has nu-mass at least b epsilon^d.
- Averaging: A=2^(d+1)M/m and B=1/b.
- Nash: C_N=(2B)^(2/d) max(2A,s^(-2)).
- Heat: C_H=(d C_N/4)^(d/4).

These constants concern a fixed domain and weight. They need not stay bounded as a wing weight degenerates or dimension increases. In particular they cannot replace the sharp dimension-independent gradient estimate in the paper.

## Proof units and dependencies

| Label | Statement and proof route |
|---|---|
| lem:convex-local-volume | Insert a ball obtained by contracting an interior ball toward an arbitrary closure point; prove the closure-point inclusion directly by approximation and convexity. Scale its Lebesgue volume and then use the lower weight bound. |
| lem:convex-voronoi-cells | A finite epsilon/2-ball cover bounds the cardinality of every epsilon-separated set. A finite maximal selection gives an epsilon-net. Strict nearest-center cells are convex, have diameter at most 2epsilon and contain D intersect B(center,epsilon/2). The omitted ties are finitely many proper affine hyperplanes, hence null. |
| prop:convex-averaging-nash | Restrict actual weak pairs to the open cells. Weighted averages minimize weighted squared error, so the earlier unweighted cell Poincare bound transfers with M/m. Orthogonality gives the exact error decomposition; the lower cell mass controls the average by the L1 norm. |
| thm:convex-nash-explicit | Optimize the averaging scale when it is at most s; when it exceeds s, use its defining ratio to obtain the inhomogeneous L2 term. Treat the zero function before dividing. The result is norm_2^(2+4/d)<=C_N(energy+norm_2^2)norm_1^(4/d). |
| lem:heat-l1-explicit | Positive linearity gives abs(S_t f)<=S_t abs(f); self-adjointness and 0<=S_t 1<=1 give the L1 contraction for L2 inputs. This includes the constructed mixed cylinder form without asserting that one belongs to its form domain. |
| lem:heat-energy-derivative | Differentiate the actual scalar spectral series at positive time. On (delta,infinity), absolute derivatives are bounded by c_j^2/(e delta), a summable sequence. The constructed energy identity identifies the derivative. |
| lem:nash-scalar-decay | Solve y'<=-c y^(1+alpha) by monotonicity and differentiating its negative power on the interval where it is positive. No initial value at zero is required. |
| prop:heat-one-two-explicit | Damping by e^(-t) removes the inhomogeneous Nash term. L1 contraction and the scalar decay lemma give norm_2(S_t f)<=C_H e^t t^(-d/4) norm_1(f), for L2 inputs. |
| prop:heat-two-infinity-explicit | Self-adjoint duality gives a pairing bound against every L2 test. A sign times a positive-measure level-set indicator proves the essential bound; no L1 dual representation or heat kernel is assumed. |
| cor:eigenfunction-essential-bound | Apply the heat estimate to S_t u=e^(-lambda t)u and choose t=d/(4(lambda+1)). This gives norm_infinity(u)<=(e C_N(lambda+1))^(d/4) norm_2(u), including every vector in a multiple eigenspace. A closure maximum is identified only if a continuous representative is already available. |
| prop:bounded-gradient-representative | An actual weak gradient bounded by L yields an L-Lipschitz closure representative. Inward pullback and positive convolution retain the gradient bound; the local volume bound converts L2-Cauchy convergence of approximants to uniform convergence. This proves the representative bridge, not the needed gradient estimate. |
| lem:fixed-domain-uniform-upgrade | At an attained absolute maximum, a Lipschitz function stays large on a ball of controlled mass. Separate its two possible radii for an explicit L2-to-supremum bound. Apply it to differences to upgrade a fixed-domain L2 limit under a common Lipschitz bound. |

Every statement, prerequisite and proof is in [the editable supplement](proofs/detailed_proofs.tex); the exact copies and dependency edges are in proof-index.json and proof-step-plan.json. The first four and last two units belong in the proposed Foundations/DomainSobolev file; the six intervening semigroup units belong in Foundations/NeumannHeat. This placement introduces no import from the spectral file to heat.

## Exact pinned Mathlib source matches

The actual checkout was rechecked at `db584cd6d46c92f209a44c0f1c829460d327499d`, with Lean 4.33.0 pinned by the existing project. [The source record](proofs/mathlib-nash-source.txt) contains the relevant declarations and line numbers. These declarations supply primitives; the twelve composite results are proved mathematically in the supplement and have not been typechecked.

| Existing declaration | Pinned source | Hypotheses and application |
|---|---|---|
| finite_cover_balls_of_compact; alias IsCompact.finite_cover_balls | [Topology/MetricSpace/Pseudo/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/MetricSpace/Pseudo/Basic.lean#L265) | An IsCompact set in a pseudometric space and a strictly positive radius. Apply to closure D with radius epsilon/2. The source declaration is at the root namespace, not inside Metric. The separated maximal family is then constructed by the finite argument in the supplement. |
| MeasureTheory.Measure.addHaar_affineSubspace | [Measure/Lebesgue/EqHaar.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L199) | A finite-dimensional real normed space with Borel structure and an additive Haar measure; the affine subspace must differ from top. Distinct centers give a nonzero tie-hyperplane normal, proving that premise. |
| MeasureTheory.Measure.addHaar_ball_of_pos | [Measure/Lebesgue/EqHaar.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L445) | Haar measure and strictly positive radius give ball-volume scaling by the radius to finrank. Use dimension d and positive finite unit-ball volume, converting ENNReal measure to real only after finiteness is established. |
| Metric.measure_ball_pos | [Measure/OpenPos.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/OpenPos.lean#L213) | An IsOpenPosMeasure and positive radius. Ambient Euclidean volume has this property; the probability lower bound is derived from m/Z, not from an unproved global full-support instance for restricted measure. |
| hasDerivAt_tsum_of_isPreconnected | [Calculus/SmoothSeries.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/SmoothSeries.lean#L89) | An open preconnected set, derivatives of every summand, a summable uniform derivative bound, and summability at one point. Use (delta,infinity), bound c_j^2/(e delta) and point 2delta. The use is entirely a scalar series calculation. |
| Real.hasDerivAt_rpow_const; HasDerivAt.rpow_const | [SpecialFunctions/Pow/Deriv.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean#L435) | For the negative exponent use a nonzero, indeed positive, argument. Prove positivity on each earlier interval before applying the chain rule to y^(-alpha). |
| monotoneOn_of_deriv_nonneg; antitoneOn_of_deriv_nonpos | [Calculus/Deriv/MeanValue.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L410) | Convex real interval, continuity on it, differentiability on its interior and the derivative sign. All these hold on the compact positive-time intervals in the scalar decay proof. |

The earlier [convex-domain](MATHLIB_CONVEX_DOMAIN_REDUCTION.md) and [weak-form](MATHLIB_WEAK_FORM_REDUCTION.md) records supply the checked source primitives behind graph approximation, convolution, Parseval and compact spectral construction. The current update does not repeat their source search or perform an exhaustive new Mathlib audit.

## Precisely what remains

Essential boundedness is now a proved input to a possible sharp gradient argument. It does not make the output of the spectral heat series continuous on the closure. The new representative theorem requires an actual essential gradient bound. The fixed-domain convergence estimate requires a common Lipschitz constant.

The paper's estimate norm(gradient S_t f)_infinity<=norm(f)_infinity/sqrt(2t) is still missing: construction of the requisite smooth Neumann heat solution, the boundary/maximum-principle argument and a noncircular passage to the nonsmooth convex domains remain obligations. The current Nash constants are generally unsuitable for the dimension and wing limits. Reflected/killed stochastic constructions, their identification with the actual forms, pointwise positivity and the matching general-domain upper theorem also remain unresolved. None is admitted as a new axiom or as infrastructure the user has authorized us to build.

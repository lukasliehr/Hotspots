> **Current completion update:** the selected mathematical route is complete; see [READINESS_AUDIT.md](READINESS_AUDIT.md), [READY_ROUTE.md](READY_ROUTE.md) and [MATHLIB_DETERMINISTIC_LOWER.md](MATHLIB_DETERMINISTIC_LOWER.md). Earlier unresolved-status descriptions below record prior milestones. The explicit later constructions and analytic replacements determine current scope; no Lean completion is claimed.

> **Later route update:** [MATHLIB_NEUMANN_REGULARITY.md](MATHLIB_NEUMANN_REGULARITY.md) supplies the actual finite-order Neumann heat realization, sharp gradient estimate, closure heat continuity, uniform core/wing bounds, barrel heat/maxima passage and analytic OU mixing. Earlier unresolved descriptions of those premises below are historical. The finite weighted-base hot/cold construction and remaining process/identification dependencies are still incomplete. Current stage: mathematical preparation only.

# Gaussian heat proof of the required asymptotic upper bound

**The upper conclusions needed by the exact Showcase main theorem now have a complete written mathematical route.** The new argument proves eventual boundedness of the original signed-ratio sets and the asymptotic upper estimate sqrt(e). It uses the constructed actual weak Dirichlet form, explicit Gaussian integrals and existing Mathlib primitives.

The preceding restricted Poisson rearrangement premise (P) is no longer needed. It remains an unproved optional alternative and is not a prerequisite of the current route. No sharp ball eigenvalue theorem, Bessel asymptotics, isoperimetric/coarea theorem, domain heat kernel, smooth Neumann heat realization or stochastic process is imported for this upper proof.

This does **not** complete the main theorem's lower construction. Its actual pointwise heat regularity and stochastic estimates remain obligations. No Lean implementation, scaffold or checker run was produced.

## The actual objects and logical order

D is the original bounded nonempty open convex Euclidean domain. V0(D) is the graph closure of ambient compact smooth test pairs, already constructed inside the exact weak-gradient graph. Its positive Dirichlet eigenvalues and complete L2 basis are the actual variational spectrum. H_t denotes that spectrum's deterministic semigroup.

The constant one belongs to L2(D). It does not belong to V0(D), and H_t1 is not asserted equal to one. The proof only uses 0<=H_t1<=1, positivity, the semigroup law, positive-time form membership and strong continuity at zero. All are now explicitly proved for this exact Dirichlet space.

The full Neumann first eigenfunction is the original Showcase witness. Its supplied closure continuity and the already proved strict gap mu_N(D)<lambda_D(D), in d>=2, give the actual weak majorant psi/B<=u_(mu,D), where B is its positive signed frontier maximum. The majorant solves the subcritical equation in 1+V0(D), as already constructed by Riesz. No first eigenfunction is replaced by a different representative or a simple-eigenvalue assumption.

## Eleven new proof units

| Label | Complete written deduction | Proposed later file |
|---|---|---|
| lem:dirichlet-heat-order | Riesz resolvents preserve positivity and [0,1]. The order ideal admits (u-1)_+ despite one not being Dirichlet. Euler powers converge in L2 to the actual semigroup; truncation continuity passes order. Parseval gives exp(-lambda_D*t) L2 decay. | Foundations/NeumannHeat |
| lem:spectral-heat-time-derivative | The derivative series has multipliers lambda_j*exp(-lambda_j*t). A scalar mean-value bound, summable coefficient tails and Parseval give strong L2 differentiation and continuity on positive times. Energy coefficients identify the weak heat equation for every actual form test. | Foundations/NeumannHeat |
| lem:positive-part-square-derivative | The scalar Taylor remainder for (r_+)^2 is bounded by the squared increment. Integrate it and apply the L2 difference quotient to obtain derivative norm(q_+)^2=2*inner(q_+,q prime), including behavior on the zero level. | Foundations/NeumannHeat |
| lem:gaussian-domain-integral | Finite products of the existing scalar Gaussian integral prove total mass one and the exact negative-quadratic tilt. Explicit differentiation gives the heat equation. Compact parameter bounds justify differentiation under the domain integral and its L2 derivative. An interior-ball tail bound proves the initial L2 limit to one. | External/HotSpotsUpperBound |
| prop:dirichlet-gaussian-domination | For q=H_t1-v(t), the order ideal puts q_+ in V0 because v>=0. The weak spectral equation and compact Green testing give derivative norm(q_+)^2=-2*energy(q_+). Scalar monotonicity and the initial L2 limit force q_+=0. | External/HotSpotsUpperBound |
| lem:gaussian-volume-concentration | Compare the explicit radial Gaussian integral on D to that on its equal-volume ball by subtracting the two set differences. The tilted Gaussian integral yields H_T1<=exp(-d*kappa(c)) at T=c*R^2/(2*d), where kappa(c)=(log(c)-1+1/c)/2>0. | External/HotSpotsUpperBound |
| lem:dirichlet-heat-block-bound | Positivity and the deterministic semigroup law iterate H_T1<=delta to H_(n*T+s)1<=delta^n for 0<=s<=T. | External/HotSpotsUpperBound |
| prop:dirichlet-heat-resolvent-integral | Finite Hilbert-valued integrals I_L=integral_0^L exp(mu*t)*H_t1 have explicit eigenbasis coefficients. Parseval shows mu*I_L converges exponentially in L2 to u_(mu,D)-1. | External/HotSpotsUpperBound |
| prop:subcritical-bound-from-heat | Pair finite heat integrals with nonnegative L2 tests, integrate the time-block bounds and sum a geometric series. Positive-part dual testing and the L2 limit give an essential bound for the actual subcritical solution. No pointwise infinite-time integral is assumed. | External/HotSpotsUpperBound |
| thm:convex-upper-gaussian | Combine mu_N*R^2<=d+2 with the one-time heat estimate to get a bound depending only on c,d for every exact ratio witness. The cube supplies nonemptiness before invoking real-sSup laws. An explicit Archimedean dimension threshold makes all denominators positive. | External/HotSpotsUpperBound |
| cor:upper-gaussian-discharge | For fixed c>1 the dimension bound tends to exp(c/2). Choose c=1+2*log(1+eta/(2*sqrt(e))) to prove the required eventual upper estimate. Only the final implication to equality uses the still-unproved lower main conjunct. | External/HotSpotsUpperBound |

## Explicit estimates and quantifiers

Fix c>1 and write kappa=(log(c)-1+1/c)/2>0. For d>=2 put

- delta_d=exp(-d*kappa),
- E_d=exp(c*(d+2)/(2*d)),
- B_d(c)=E_d/(1-delta_d*E_d), on the tail where the denominator is positive.

Choose a natural N>=2 with N*kappa>3*c/2+log(2). Such N exists since kappa>0. For every d>=N, E_d<=exp(3*c/2) and delta_d*E_d<1/2. Every domain and every eigenfunction in the exact ratio class then satisfy HS<=B_d(c). This threshold depends only on c, not on the domain or its volume.

For each fixed c>1, delta_d tends to zero geometrically, E_d tends to exp(c/2), and B_d(c) tends to exp(c/2). Letting c approach one through the explicit accuracy-dependent choice proves: for every eta>0, eventually C_cvx(d)<sqrt(e)+eta.

Taking c=2 supplies a single fixed tail on which every ratio set is bounded above. The original real-supremum definition is therefore legitimate for the upper and lower order comparisons on that tail. No property of the initial finitely many dimensions is used by the limit.

The original paper's broader input:upper additionally asks for boundedness in every positive dimension. That extra low-dimensional statement has not been proved by this route. It is unnecessary for the unchanged main theorem, whose sequence limit only uses a tail. The main theorem itself has not been weakened.

## Why the comparison is rigorous in the weak setting

The Dirichlet heat output is only used as its actual L2/form class. Its strong time derivative is proved directly from the spectral coefficients. The comparison function v(t,x)=integral_D G_t(x-y) is an explicitly constructed ambient smooth function; its classical regularity follows by differentiating a known kernel over a bounded integration set.

At each fixed positive time, q_+ is an admissible Dirichlet test by the proved order ideal. The proof differentiates the squared positive-part L2 norm, not a superlevel set or its boundary. It therefore needs no Sard theorem or regularity of nodal sets.

For the heat integrals, all integration is initially over a compact time interval in the complete Hilbert space L2(D). Scalar products commute with those integrals by an existing continuous-linear-map theorem. A.e. order estimates are tested separately at each time; no common exceptional set over an uncountable family of chosen representatives is assumed. The spectral gap then supplies the actual L2 limit. Positive-part tests recover a.e. bounds from these Hilbert-space statements.

The final a.e. majorant transfers to the signed closure maximum because the Showcase witness is already continuous there. Neither essential boundedness alone nor an unproved general eigenfunction regularity theorem is used.

## Pinned Mathlib evidence

The actual source revision was rechecked at db584cd6d46c92f209a44c0f1c829460d327499d. [mathlib-gaussian-upper-source.txt](proofs/mathlib-gaussian-upper-source.txt) records exact signatures and line ranges. These are read-only source matches, not new elaboration checks.

| Existing source | Exact use and hypotheses |
|---|---|
| [GaussianIntegral.lean, lines 116 and 211](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L116) | integrable_exp_neg_mul_sq and integral_gaussian. The kernel uses b=1/(4*t)>0 in the exponential; the tilt uses b=theta+1/(4*t)>0. The normalization contains pi. Finite coordinate products yield the Euclidean formulas; no multivariate heat theorem is assumed. |
| [ParametricIntegral.lean, line 210](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ParametricIntegral.lean#L210) and [line 288](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ParametricIntegral.lean#L288) | hasFDerivAt_integral_of_dominated_of_fderiv_le and hasDerivAt_integral_of_dominated_loc_of_deriv_le. On a compact neighborhood with positive time, kernel derivatives are continuous and uniformly bounded for y in closure(D). The constant bound is integrable under the finite restricted measure. |
| [Bochner/ContinuousLinearMap.lean, line 69](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L69) | ContinuousLinearMap.integral_comp_comm. The domain Hilbert space is complete; each finite-time integrand is continuous, bounded and Bochner integrable. Pairing with an eigenvector or a nonnegative L2 test is a continuous linear functional. |
| [SpecificLimits/Basic.lean, line 188](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecificLimits/Basic.lean#L188) | tendsto_pow_atTop_nhds_zero_of_lt_one. Prove 0<exp(-kappa(c))<1 before applying it to the dimension sequence. |
| [Pow/Deriv.lean, line 435](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean#L435) | Real.hasDerivAt_rpow_const. The Gaussian's time base is positive and hence nonzero, so its negative real exponent is allowed. Spatial derivatives only involve a quadratic polynomial and the exponential. |
| [Lebesgue/EqHaar.lean, line 445](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L445) | MeasureTheory.Measure.addHaar_ball_of_pos supplies the equal-volume ball at any center. Prove R>0 and finite volumes before real measure subtraction and division. |

Earlier records supply the Hilbert/Riesz/Parseval primitives, exact weak/source bridge, compact graph construction, truncations, Euclidean coordinate measure identification, scalar integration and elementary real calculus. No new general PDE or stochastic infrastructure is posited.

The focused source search found only incidental textual mentions for isoperimetry, Brunn–Minkowski, coarea and rearrangement. The current route avoids those theories, so absence of a named Talenti theorem is no longer a blocker for the main upper assertion. This search is not an exhaustive proof of library absence.

For historical context, [Steinerberger's upper-bound paper](https://arxiv.org/abs/2106.03677) establishes uniform hot-spots bounds for smooth domains. The present supplement does not import that theorem: it supplies the deterministic weak-form deductions above for the actual Showcase class.

## Current status and progress

The required upper estimate and eventual ratio-set boundedness are now supplied mathematically. Their formal implementation and kernel verification remain deferred, as requested. The optional Poisson comparison is labeled superseded in the proof-step metadata. The original broader upper node remains a provenance record, with its exact sufficient replacement attached.

The upper/assembly work-area estimate advances from 40% to 90%; the remaining part is final dependency/application closure with the lower construction. All other weights and area estimates are unchanged. The weighted provisional score is 67.25%, reported at the established coarse resolution as **about 70%**. This is a preparation estimate, not a correctness probability.

Actual smooth Neumann heat realization, further boundary heat estimates and the lower construction's stochastic arguments or a complete deterministic replacement remain unresolved. The full main theorem is not yet autoformalization ready under the user's constraints.


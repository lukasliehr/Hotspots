# Further proof steps for autoformalization

These 217 steps refine the existing 115-node blueprint. The TeX proofs are authoritative mathematical text; the JSON plan repeats their statements and proofs, records dependencies, and gives acceptance conditions. None is kernel checked. Prerequisite packages are obligations to discharge, never declarations to add as axioms.

Read proofs/proof-step-plan.json alongside proofs/proof-index.json. The latter contains all 225 supplement statements. This larger plan includes unused alternatives. READY_ROUTE.md selects the complete current mathematical route; proofs/dependency-instantiations.json records its reviewed conditional applications. No kernel verification is claimed.

The local characteristic proof specializes the original generic transport input to the radial-sign case actually used by the wings. An agent can use this specialization after verifying the application and updating dependencies; it must not mark the broader original input proved by that specialization.

The local proposed-file graph has 33 modules and is also acyclic. The validator checks its union with the main 44-module plan. Scalar interval weak/AC facts, the elementary Lipschitz weak-derivative fact and the exact form/source equivalence belong before spectrum in DomainSobolev; spectrum does not import the later heat or transport files.

## Implementation order

### 1. lem:interval-zero

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:interval-zero`.

- Use arbitrary locally integrable real functions and tests with compact support strictly inside the open interval.
- Construct the primitive of the zero-integral test and prove its entire closed support stays in the interval.
- Conclude a.e. equality using the open-set fundamental lemma, without silently requiring global integrability.

### 2. lem:interval-ac

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:interval-zero`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:interval-ac`.

- Begin with the actual distributional weak derivative pair in L2, not an assumed classical derivative.
- Construct the AC representative on the closed interval and prove both endpoint evaluation bounds.
- Prove the converse integration-by-parts identity and uniqueness including the endpoints.

### 3. lem:bounded-flow-construction

Proposed location: `HotSpots/Foundations/WeakTransport.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:bounded-flow-construction`.

- Construct Picard iterates on a complete compact-interval continuous-function space with a fixed contraction step.
- Repeat that same step for every initial point to cover every finite time.
- Derive uniqueness, the composition law and the explicit Gronwall bound.
- Supply linear ODE uniqueness on compact intervals from the same integral inequality.

### 4. lem:interval-regularity

Proposed location: `HotSpots/Core/IntervalSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:bounded-flow-construction`, `lem:interval-ac`.

Prerequisite packages: `basic-analysis`, `ordinary-ode`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:interval-regularity`.

- Treat Neumann and mixed test spaces separately; mixed tests have the zero trace at the left endpoint.
- Apply the representative theorem first to f and then to the weighted flux, obtaining C2 via its integral equation.
- Use affine admissible tests to derive boundary conditions and prove both weak/classical directions.

### 5. lem:weak-test-functionals

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:weak-test-functionals`.

Context and hypotheses: E is a real Euclidean space of positive finite dimension. D is a nonempty open subset, mu is volume restricted to D, and H_D is the exact pair graph defined by all ambient smooth compact tests with support in D. L2 objects are a.e. classes; the product uses the Hilbert 2-norm.

- Use restricted Lebesgue L2 classes and the Euclidean 2-norm sum; prove both test factors are L2 even on an unbounded open set.
- Prove integral well-definedness, linearity and the displayed continuity bound before constructing the kernel.
- Reduce only constant directions to a finite orthonormal basis; retain every compact smooth scalar test.

### 6. lem:weak-gradient-unique

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:weak-test-functionals`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:weak-gradient-unique`.

Context and hypotheses: E is a real Euclidean space of positive finite dimension. D is a nonempty open subset, mu is volume restricted to D, and H_D is the exact pair graph defined by all ambient smooth compact tests with support in D. L2 objects are a.e. classes; the product uses the Hilbert 2-norm.

- Apply the open-set fundamental lemma to each zero-extended gradient-coordinate difference; discharge local integrability and support conditions.
- Use a finite union of null sets to conclude vector equality.
- Preserve a.e. invariance of both components, including arbitrary ambient values outside the domain.

### 7. prop:weak-gradient-hilbert

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:weak-gradient-unique`, `lem:weak-test-functionals`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:weak-gradient-hilbert`.

Context and hypotheses: E is a real Euclidean space of positive finite dimension. D is a nonempty open subset, mu is volume restricted to D, and H_D is the exact pair graph defined by all ambient smooth compact tests with support in D. L2 objects are a.e. classes; the product uses the Hilbert 2-norm.

- Build the exact weak-pair subspace as the intersection of the continuous test-functional kernels, using existing Lp quotients.
- Use WithLp 2 (Prod L2Scalar L2Vector), not the default sup-norm product.
- Prove both projection bounds and first-coordinate injectivity from gradient uniqueness.
- Conclude full weak-gradient closedness; do not assert smooth H1 density from closedness.

### 8. lem:weak-gradient-weighted

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:weak-gradient-hilbert`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:weak-gradient-weighted`.

Context and hypotheses: E is a real Euclidean space of positive finite dimension. D is a nonempty open subset, mu is volume restricted to D, and H_D is the exact pair graph defined by all ambient smooth compact tests with support in D. L2 objects are a.e. classes; the product uses the Hilbert 2-norm. The measurable weight has bounds 0 < m <= w <= M < infinity a.e. on D. H_(D,w) keeps the unweighted weak derivative identity; its inner product and energy use w times mu.

- Assume measurable strictly positive lower and finite upper bounds; prove equality of null sets and equivalence of the two L2 norms.
- Keep the distributional derivative identity unweighted; only scalar product and energy use the weight.
- Prove completeness and the form/inclusion bounds, and handle positive probability normalization.

### 9. lem:interval-compactness-explicit

Proposed location: `HotSpots/Core/IntervalSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:interval-ac`, `lem:weak-gradient-weighted`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:interval-compactness-explicit`.

Context and hypotheses: A>0, I=(0,A) in the real line, and w is continuous and strictly positive on [0,A]. H_(I,w) is the exact weak-pair graph with its weighted norm. Endpoint evaluation uses the unique continuous AC representative, not arbitrary ambient representative values.

- Use the unique continuous AC representatives of the exact one-dimensional weak pairs.
- Apply Arzela-Ascoli with explicit uniform bound and one-half Holder modulus, then pass uniform convergence to weighted L2.
- Prove the mixed trace subspace is the kernel of bounded endpoint evaluation and contains all compact tests.
- No multidimensional Rellich or trace theorem is an input to this interval result.

### 10. lem:smooth-weak-gradient

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:weak-gradient-weighted`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:smooth-weak-gradient`.

Context and hypotheses: E is a real Euclidean space of positive finite dimension. D is a nonempty open subset, mu is volume restricted to D, and H_D is the exact pair graph defined by all ambient smooth compact tests with support in D. L2 objects are a.e. classes; the product uses the Hilbert 2-norm.

- Integrate the compactly supported C1 product in each coordinate using FTC/Fubini, then recover all directions.
- Check classical gradient integrability explicitly; noncompact ambient smoothness alone does not imply L2 membership.
- Admit the constant test only when restricted volume is finite.

### 11. lem:zero-gradient-constant

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:smooth-weak-gradient`.

Prerequisite packages: `basic-analysis`, `local-lipschitz-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:zero-gradient-constant`.

Context and hypotheses: E is a real Euclidean space of positive finite dimension. D is a nonempty open subset, mu is volume restricted to D, and H_D is the exact pair graph defined by all ambient smooth compact tests with support in D. L2 objects are a.e. classes; the product uses the Hilbert 2-norm. D is connected for the a.e. constancy assertion; the bounded-domain weighted conclusion uses the positive weight bounds of lem:weak-gradient-weighted.

- Mollify only where kernel supports remain inside the open domain and differentiate using the actual compact-test weak identity.
- Obtain a.e. local constants from test-integral convergence, with the explicit compact-neighborhood error bound; do not assume domain H1 mollifier density.
- Use positive-volume intersections for consistency of constants, connectedness for one common value, and a countable subcover for the global a.e. conclusion.
- Use positive weights to pass zero energy to zero gradient.

### 12. prop:neumann-resolvent

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:smooth-weak-gradient`, `lem:weak-gradient-weighted`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:neumann-resolvent`.

Context and hypotheses: E is a real Euclidean space of positive finite dimension. D is a nonempty open subset, mu is volume restricted to D, and H_D is the exact pair graph defined by all ambient smooth compact tests with support in D. L2 objects are a.e. classes; the product uses the Hilbert 2-norm. The measurable weight has bounds 0 < m <= w <= M < infinity a.e. on D. H_(D,w) keeps the unweighted weak derivative identity; its inner product and energy use w times mu. V is a closed linear subspace of H_(D,w) containing all compact test pairs. J is its bounded injective first-coordinate map, and T=J composed with its Hilbert adjoint.

- Construct h_f by Riesz on the actual complete closed form subspace and set T = J composed with its Hilbert adjoint.
- Prove symmetry, positivity, operator bound and injectivity; for injectivity use compact tests and the fundamental lemma, not an unproved H1 density theorem.
- Keep compactness conditional on the actual inclusion J; a closed graph alone is not compact.
- Prove both directions of tau = 1/(1+lambda), including the form-domain lift.
- For mixed uses prove separately that the trace-defined subspace is closed and contains compact tests.

### 13. thm:compact-form-spectrum

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:zero-gradient-constant`, `prop:neumann-resolvent`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:compact-form-spectrum`.

Context and hypotheses: E is a real Euclidean space of positive finite dimension. D is a nonempty open subset, mu is volume restricted to D, and H_D is the exact pair graph defined by all ambient smooth compact tests with support in D. L2 objects are a.e. classes; the product uses the Hilbert 2-norm. The measurable weight has bounds 0 < m <= w <= M < infinity a.e. on D. H_(D,w) keeps the unweighted weak derivative identity; its inner product and energy use w times mu. V is a closed linear subspace of H_(D,w) containing all compact test pairs. J is its bounded injective first-coordinate map, and T=J composed with its Hilbert adjoint. Compactness of J is an explicit theorem hypothesis, not a consequence of graph closedness. The spectral basis and ordered mu_j are those constructed from this specific T.

- Use the infinite-dimensional ContinuousLinearMap compact spectral theorem; do not accidentally use the finite-dimensional theorem earlier in the same file.
- Derive finiteness above every positive eigenvalue threshold and an ordered countable eigenbasis with multiplicities.
- Prove the lifted Hilbert basis and exact form-domain coefficient characterization, including the converse.
- Prove both min-max inequalities using the first eigenvectors and dimension counting.
- Use the connected-domain zero-gradient result for the Neumann constant kernel. Actual J compactness remains an explicit hypothesis.

### 14. lem:spectral-heat-explicit

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `thm:compact-form-spectrum`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:spectral-heat-explicit`.

Context and hypotheses: E is a real Euclidean space of positive finite dimension. D is a nonempty open subset, mu is volume restricted to D, and H_D is the exact pair graph defined by all ambient smooth compact tests with support in D. L2 objects are a.e. classes; the product uses the Hilbert 2-norm. The measurable weight has bounds 0 < m <= w <= M < infinity a.e. on D. H_(D,w) keeps the unweighted weak derivative identity; its inner product and energy use w times mu. V is a closed linear subspace of H_(D,w) containing all compact test pairs. J is its bounded injective first-coordinate map, and T=J composed with its Hilbert adjoint. Compactness of J is an explicit theorem hypothesis, not a consequence of graph closedness. The spectral basis and ordered mu_j are those constructed from this specific T.

- Construct the L2-convergent series and prove semigroup, contraction, self-adjointness and strong continuity from coefficient estimates.
- Use the form-domain coefficient characterization to obtain the weak-gradient energy bound with constant 1/(2 e t).
- Do not claim order preservation, heat-kernel regularity or diffusion identification from the diagonal spectral series alone.

### 15. prop:interval-spectral-realization

Proposed location: `HotSpots/Core/IntervalSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:interval-ac`, `lem:interval-compactness-explicit`, `lem:interval-regularity`, `lem:spectral-heat-explicit`, `prop:neumann-resolvent`, `thm:compact-form-spectrum`.

Prerequisite packages: `basic-analysis`, `ordinary-ode`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:interval-spectral-realization`.

Context and hypotheses: A>0, I=(0,A), w is C1 and strictly positive on [0,A]. Use the full exact interval weak-pair graph or its closed subspace with AC representative value zero at 0. The compact inclusion is supplied by lem:interval-compactness-explicit, not assumed as an unresolved prerequisite.

- Instantiate the constructed resolvent and compact spectrum on the actual full/mixed interval spaces.
- Use weak-to-classical ODE regularity to establish eigenspace simplicity.
- Prove the absolute-value ground minimizer is an actual mixed weak eigenfunction by quadratic variation, then use ODE uniqueness for strict positivity.
- Normalize at the positive endpoint and prove derivative positivity by the flux integral.
- Do not depend on prop:interval-uniform while constructing its spectral prerequisite.

### 16. lem:weight-minmax

Proposed location: `HotSpots/Core/IntervalSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:interval-spectral-realization`.

Prerequisite packages: `interval-spectral-form`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:weight-minmax`.

- State common form domains and positive lower/upper weight bounds before invoking min-max.
- Keep the Neumann zero eigenvalue in the spectral ordering or use variance as the infimum over constants.
- Do not transfer a fixed weighted mean-zero condition unchanged to a different measure.
- The earlier interval spectral interface now has a construction in prop:interval-spectral-realization; instantiate it instead of adding an existence axiom.

### 17. lem:root

Proposed location: `HotSpots/Core/IntervalSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:root`.

- Prove the unique positive baseline root by monotonicity and endpoint signs.

### 18. lem:interval-classical

Proposed location: `HotSpots/Core/IntervalSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:bounded-flow-construction`, `lem:root`, `prop:interval-spectral-realization`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:interval-classical`.

- Verify each explicit solution and use linear ODE uniqueness to classify all initial data.
- Keep the classical statement separate from its actual weak spectral application.

### 19. prop:interval-uniform

Proposed location: `HotSpots/Core/IntervalSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:interval-ac`, `lem:interval-classical`, `lem:interval-regularity`, `lem:root`, `lem:weight-minmax`, `prop:interval-spectral-realization`.

Prerequisite packages: `interval-spectral-form`, `basic-analysis`, `ordinary-ode`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:interval-uniform`.

- Keep one uniform positive gap for every epsilon in the chosen closed parameter interval.
- Construct the positive A-normalized ground representative and prove full C1 convergence, not only subsequential convergence.
- Justify the spectral form-energy identity and use sup(lambda*exp(-2*lambda)) = 1/(2*e) for one-unit smoothing.
- Prove the uniform-in-a Neumann lower bound and all displayed infinity operator estimates.
- Derive the mixed minimizer weak equation by variation in the whole mixed form domain. The mean-zero Rayleigh lemma for the Neumann problem does not directly apply.
- The earlier interval spectral interface now has a construction in prop:interval-spectral-realization; instantiate it instead of adding an existence axiom.

### 20. lem:conditional-kernel

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:conditional-kernel`.

- Specify and bound the positive normalizing integral and all differentiation dominators.
- Record the negative covariance sign and negative rank-one term in the marginal Hessian.
- For C1,1 inputs state the Hessian identity a.e., and use fixed constants before the dimension limit.

### 21. lem:convex-inner-buffer

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:convex-inner-buffer`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume.

- Use a positive interior ball and 0<t<1; prove a uniform buffer about the closure, not only that interior points stay inside.
- Justify the closure point case with a strictly positive radius margin and a nearby interior point.
- Keep the factor 1/(2t) in the explicit buffer and prove the expanded set is bounded and open.

### 22. lem:local-l2-mollification

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:local-l2-mollification`.

Context and hypotheses: E is a positive finite-dimensional Euclidean space; K is bounded measurable and F is a globally L2 function with finite-dimensional Hilbert codomain. For the weak-gradient assertion use a bounded open neighborhood O of the compact closure of D, an explicit buffer b>0, and a kernel scale 0<delta<b. Zero extension is for convolution only.

- Obtain uniform small-translation continuity on a bounded set by approximating on one fixed compact ball containing all small translates.
- Use Jensen and Fubini for the exact convolution approximation estimate.
- Zero-extend both components only to define convolution; do not claim this extension has a global weak gradient.
- Keep kernel support strictly within the proved neighborhood buffer when transferring the weak derivative onto the kernel.
- Prove the mollification is ambient smooth with compact support.

### 23. lem:affine-l2-continuity

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:convex-inner-buffer`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:affine-l2-continuity`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume. Choose an interior ball B(a,r) in D and 0<t<1, and put H_t(x)=a+t(x-a), O_t=H_t^{-1}(D).

- Prove the pullback descends to a.e. classes by nonsingular affine change of variables.
- Use determinant factor t^d and inclusion H_t(D) in D to bound its L2 operator norm.
- Approximate using ambient bounded continuous functions for restricted finite volume, then use uniform continuity on the compact closure.
- Do not assume Sobolev extension or approximation while proving this L2 statement.

### 24. lem:weak-affine-pullback

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:affine-l2-continuity`, `lem:convex-inner-buffer`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:weak-affine-pullback`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume. Choose an interior ball B(a,r) in D and 0<t<1, and put H_t(x)=a+t(x-a), O_t=H_t^{-1}(D).

- Transport compact smooth tests to D and compute the t^{-1} test derivative and Jacobian explicitly.
- Use the gradient t times G composed with H_t; omitting t gives the wrong weak identity.
- Prove convergence of both components on D from the preceding L2 pullback result.

### 25. thm:convex-smooth-density

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:convex-inner-buffer`, `lem:local-l2-mollification`, `lem:weak-affine-pullback`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:convex-smooth-density`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume.

- First shrink, then choose a mollifier scale separately for each shrunken pair, using its explicit positive buffer.
- Produce a single sequence whose values and gradients both converge in L2; pass to weighted norms using the upper bound.
- The approximants are ambient smooth restrictions. Their supports are not required to lie inside D, since that would impose Dirichlet data.

### 26. prop:conditional-weak

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:conditional-kernel`, `prop:weak-gradient-hilbert`, `thm:convex-smooth-density`.

Prerequisite packages: `domain-sobolev`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:conditional-weak`.

- Use an actual H1-dense smooth sequence from an available domain result.
- Show conditional means and covariance expressions converge in their respective L2 spaces.
- Use closedness to identify the limiting weak gradient; do not just apply a smooth chain rule to H1 functions.
- Weak-gradient closedness is now available from prop:weak-gradient-hilbert; the convex-domain density theorem now discharges the smooth-density premise for the actual convex domains.
- For the actual convex domains use cor:convex-density-discharge to instantiate the retained density premises. Do not infer the same density result for an arbitrary nonconvex domain.

### 27. lem:interval-curvature-gap

Proposed location: `HotSpots/Core/IntervalSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:interval-regularity`, `prop:interval-spectral-realization`.

Prerequisite packages: `basic-analysis`, `interval-spectral-form`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:interval-curvature-gap`.

Context and hypotheses: Finite interval a<b; C2 real potential U on its closure with U_second>=rho>0. The measure is normalized exp(-U), and the inequality concerns all actual H1 functions.

- Translate the constructed interval realization and obtain a C2 first-positive eigenfunction with two Neumann endpoint conditions.
- Use its equation to upgrade to C3, then differentiate and test the equation for q=u_prime, whose endpoint values vanish.
- Prove q is nonzero before dividing, then use the variational first-positive characterization and mean subtraction. Do not impose endpoint conditions on arbitrary variance tests.

### 28. lem:gaussian-radial-gap

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:interval-ac`, `lem:interval-curvature-gap`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:gaussian-radial-gap`.

Context and hypotheses: n>=1, R>0; probability on (0,R) with density r^(n-1) exp(-r^2)/Z. h is locally AC up to R and h,h_prime have finite weighted L2 norms.

- Apply the interval curvature bound only on (epsilon,R), where the weight has a positive lower bound and the potential is C2.
- Check U_second=2+(n-1)/r^2>=2 and pass normalizers, both squared norms and the mean as epsilon decreases to zero.
- Do not assume a value or boundary condition at the singular origin.

### 29. lem:gaussian-radial-moment

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:gaussian-radial-gap`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:gaussian-radial-moment`.

Context and hypotheses: The normalized radial probability of lem:gaussian-radial-gap, for every integer n>=1.

- Integrate the derivative of r^n exp(-r^2), including the n=1 endpoint case.
- Divide by the positive normalization and retain the nonnegative boundary term to obtain the upper bound n/2.

### 30. lem:gaussian-ibp-rotation

Proposed location: `HotSpots/Foundations/SphereGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`, `gaussian-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:gaussian-ibp-rotation`.

- Use the ordinary Euclidean norm, including on the block space of dimension 2p; do not use the default product sup norm.
- Prove vanishing finite-interval Gaussian boundary terms and absolute integrability before Fubini.
- Prove the Gaussian rotation marginal and E(norm(X)^2)=p from the actual product Gaussian law.

### 31. lem:polar-probability

Proposed location: `HotSpots/Foundations/SphereGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:gaussian-ibp-rotation`.

Prerequisite packages: `basic-analysis`, `polar-measure`, `gaussian-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:polar-probability`.

- Normalize the existing sphere measure by its positive finite mass, p times unit-ball volume.
- Use the actual theorem exponent p-1 and its sphere-first product order.
- Remove only the null origin and explicitly handle its arbitrary direction value.
- Derive radial-direction independence by weighting the polar product with the radial Gaussian density.

### 32. lem:gaussian-poincare-smooth

Proposed location: `HotSpots/Foundations/SphereGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:gaussian-ibp-rotation`.

Prerequisite packages: `basic-analysis`, `gaussian-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:gaussian-poincare-smooth`.

- State bounded first and second derivatives, so the covariance derivative and both integration-by-parts steps have polynomial dominators.
- Record both Hessian terms and their exact cancellation.
- Use equality of marginal laws and Cauchy-Schwarz, without assuming X and U_t independent.
- Integrate sin(t) on [0,pi/2] to retain the exact constant one.

### 33. lem:lipschitz-mollifier

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`, `local-lipschitz-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:lipschitz-mollifier`.

- Use a global real Lipschitz extension and existing integration by parts as the preferred route.
- Prove agreement of weak and a.e. classical gradients and their Euclidean norm bound.
- Keep the convolution support inside the open domain and record its unit integral and approximation bound.
- Check derivative signs when transferring differentiation from the kernel onto the weak derivative.
- Place this elementary Lipschitz weak-derivative fact before spectrum in DomainSobolev; transport imports it. The weighted local Green proof also uses it, so it must not require a later transport or spectral module.

### 34. lem:gaussian-poincare-lipschitz

Proposed location: `HotSpots/Foundations/SphereGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:gaussian-poincare-smooth`, `lem:lipschitz-mollifier`.

Prerequisite packages: `basic-analysis`, `local-lipschitz-calculus`, `gaussian-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:gaussian-poincare-lipschitz`.

- Each mollification has bounded second derivative for fixed positive scale and gradient bounded by the same Lipschitz constant.
- Prove convergence of mollified derivatives at differentiability points from the first-order remainder; uniform function convergence alone is insufficient.
- Use absolute continuity of the Gaussian law to transfer the Lebesgue null set, then dominated convergence for the energies.

### 35. lem:sphere-homogeneous

Proposed location: `HotSpots/Foundations/SphereGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:sphere-homogeneous`.

- Define the tangent gradient by Euclidean orthogonal projection and prove independence of the ambient extension.
- Prove the homogeneous extension is globally Lipschitz, including at the origin.
- Compute the derivative of normalization away from zero and the orthogonal squared-gradient decomposition.

### 36. prop:sphere-gap-explicit

Proposed location: `HotSpots/Foundations/SphereGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:gaussian-poincare-lipschitz`, `lem:polar-probability`, `lem:sphere-homogeneous`.

Prerequisite packages: `basic-analysis`, `gaussian-calculus`, `polar-measure`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:sphere-gap-explicit`.

- Subtract the spherical mean before applying the homogeneous extension.
- Use radial independence for the zero Gaussian mean and the factor p in its squared L2 norm.
- Use the degree-one extension, not the degree-zero extension which gives a different constant.
- Require p>=2 before dividing by p-1; state the smooth class and let the actual domain density argument handle general H1.

### 37. prop:gaussian-ball-gap

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:gaussian-radial-gap`, `lem:gaussian-radial-moment`, `lem:polar-probability`, `prop:sphere-gap-explicit`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`, `polar-measure`, `gaussian-calculus`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:gaussian-ball-gap`.

Context and hypotheses: n>=2, R>0, normalized density exp(-|y|^2) on the centered Euclidean ball. The claimed variance constant is n/(2(n-1)), uniform in R.

- Write the actual measure as normalized sphere times the radial law and split total variance in that order.
- Prove the angular derivative of the radial mean by dominated differentiation; apply vector Cauchy-Schwarz with the radial second moment.
- Apply the proved sphere gap, combine orthogonal radial and tangent gradients, and pass from ambient smooth functions to every actual weak pair by convex graph density.

### 38. lem:c1-multiplier-explicit

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:weak-gradient-hilbert`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:c1-multiplier-explicit`.

Context and hypotheses: Bounded nonempty open convex domain; a measurable weight bounded above and away from zero; b in C1 with bounded value and gradient. The function f is an arbitrary actual graph function.

- Approximate f by ambient smooth graph functions; verify the C1 product weak identity using compact support, zero extension and coordinatewise FTC.
- Do not substitute a merely C1 multiplier times a smooth test into an identity requiring smooth tests.
- Pass both product components in L2 and apply graph closedness; include the constant-one specialization.

### 39. prop:small-log-gradient-gap

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:c1-multiplier-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:small-log-gradient-gap`.

Context and hypotheses: On a bounded open convex domain pi has bounded positive density and variance constant C>0. h>0 is C1 with upper/lower bounds, pi(h)=1 and |grad log h|<=delta; nu=h*pi. Choose s>0 and d=1-C*delta^2*(2+1/s)/4>0.

- Subtract the nu mean, set eta=sqrt h and g=eta*f, and use the proved C1 multiplier rule.
- Prove <g,eta>=0 and Var_pi(g)>=a^2*||g||^2 using a=pi(eta); control 1-a^2 by applying the original variance bound to eta.
- Track both delta-squared terms after the gradient Young inequality; divide only by the stated positive d. No uniform closeness of h to one is assumed.

### 40. prop:core-marginal-direct

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:conditional-kernel`, `prop:gaussian-ball-gap`, `prop:small-log-gradient-gap`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:core-marginal-direct`.

Context and hypotheses: The actual B_n=B(0,2 sqrt n), n>=2, A=4, fixed b>=2,D_star>0,K1>=0; a_n in C1 with 2<=a_n<=b and |grad a_n|<=K1/sqrt n. The actual marginal is proportional to exp(-|y|^2) Z_n(y).

- Prove positive lower and finite upper bounds for Z_n and its normalization.
- Compute grad log Z_n=-(conditional mean of x)*grad a_n with a finite-interval dominator; use delta^2=A^2*K1^2/n.
- Instantiate Gaussian-ball and small-log-gradient bounds with the exact c_n,s_n,d_n,m_n formulas.
- For n>=4 and sqrt n>=L1 prove d_n>=1/2, 1/2<=m_n<=3 and m_n-1/2<=(3+L1)/sqrt n. This does not claim the general sharp Hessian inequality.

### 41. prop:core-variance-explicit

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:conditional-kernel`, `lem:interval-classical`, `lem:weight-minmax`, `prop:conditional-weak`, `prop:core-marginal-direct`, `prop:interval-spectral-realization`, `thm:convex-smooth-density`.

Prerequisite packages: `domain-sobolev`, `interval-spectral-form`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:core-variance-explicit`.

Context and hypotheses: Actual half core (0,4) times the centered ball B(0,2 sqrt n); fixed b,D_star,K1, locally C1,1 a_n in [2,b] with gradient bound K1/sqrt n. Use the explicit d_n>0 and m_n from prop:core-marginal-direct, not an assumed general strongly convex gap.

- Prove the actual conditional Neumann gap from the unperturbed interval spectrum and weight comparison, with no endpoint restriction on the variance test.
- Pass the slice inequality by convex graph density and convergence of conditional variances.
- Use the constructed marginal constant m_n and the conditional weak-gradient formula with s_n=n^(-1/2).
- Obtain both displayed coefficients and a nonnegative common error tending to zero. All constants are fixed before taking n to infinity.

### 42. lem:cylinder-slices-explicit

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:interval-ac`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:cylinder-slices-explicit`.

Context and hypotheses: A>0, B is a bounded nonempty open convex set in Euclidean R^n, and D=(0,A) times B with Euclidean product norm and Lebesgue product measure. The trace is on the x=0 or x=A face and uses AC fiber representatives. Equivalent weights satisfy measurable 0<m<=w<=M<infinity.

- Choose a smooth approximation with summable squared errors and use Tonelli to obtain convergence for a.e. fiber.
- Apply closedness of the exact interval graph to the limiting section pair, then its AC representative theorem.
- Do not intersect exceptional sets over an uncountable family of tests or evaluate an arbitrary a.e. class on one chosen fiber.

### 43. lem:bounded-c1-chain

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:smooth-weak-gradient`, `prop:weak-gradient-hilbert`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:bounded-c1-chain`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume.

- Use a globally bounded scalar derivative and finite volume to obtain value and gradient L2 membership.
- Compose ambient smooth approximants, split the two gradient errors and use dominated convergence on the term multiplied by the limiting gradient.
- Apply actual graph closedness; do not simply apply the classical chain rule to a weak representative.

### 44. lem:level-set-truncations

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:bounded-c1-chain`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:level-set-truncations`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume.

- Prove the gradient vanishes on each fixed level set by a shrinking scalar cutoff and gradient uniqueness at the zero function.
- Construct the absolute-value gradient by smooth square-root regularization; use the level-set result for indicator gradient formulas.
- Prove graph continuity of positive and negative parts using an a.e. subsequence and the zero-level gradient identity.
- Keep statements a.e. and transfer norms to positive bounded weights.

### 45. prop:cylinder-endpoint-trace

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:cylinder-slices-explicit`, `lem:level-set-truncations`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:cylinder-endpoint-trace`.

Context and hypotheses: A>0, B is a bounded nonempty open convex set in Euclidean R^n, and D=(0,A) times B with Euclidean product norm and Lebesgue product measure. The trace is on the x=0 or x=A face and uses AC fiber representatives. Equivalent weights satisfy measurable 0<m<=w<=M<infinity.

- Prove endpoint measurability through a.e. limits of smooth traces and boundedness through the integrated interval estimate.
- Use the unique AC section representatives and establish independence of approximation.
- Prove agreement with continuous closure representatives only when that continuity is supplied.
- Prove truncation commutation and the exact AC endpoint integration-by-parts formula.
- This constructs only the two longitudinal cylinder faces, not a generic curved-boundary trace.

### 46. lem:convex-cell-poincare

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:convex-cell-poincare`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume.

- Prove positive finite cell volume and the exact double-integral variance formula.
- Split the segment parameter at 1/2 and change the x variable on one half and the y variable on the other to avoid a divergent Jacobian.
- Keep the explicit nonsharp factor 2^(d-1) times squared diameter.
- Pass the inequality from ambient smooth functions by the newly proved convex density theorem.

### 47. thm:convex-compact-inclusion

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:convex-cell-poincare`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:convex-compact-inclusion`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume.

- Use an orthonormal-coordinate grid and prove only finitely many cells meet the bounded domain.
- Prove the discarded faces are null and each nonempty open cell intersection is convex with positive volume.
- Construct the averaging map as a bounded finite-rank L2 operator and prove the explicit mesh error.
- Use finite nets and L2 completeness to prove compactness; transfer it to equivalent weighted norms.
- The dimension-dependent estimate is for fixed-domain compactness, not the sharp or dimension-uniform spectral gap.

### 48. cor:cylinder-mixed-realization

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:cylinder-endpoint-trace`, `prop:neumann-resolvent`, `thm:compact-form-spectrum`, `thm:convex-compact-inclusion`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:cylinder-mixed-realization`.

Context and hypotheses: A>0, B is a bounded nonempty open convex set in Euclidean R^n, and D=(0,A) times B with Euclidean product norm and Lebesgue product measure. The trace is on the x=0 or x=A face and uses AC fiber representatives. Equivalent weights satisfy measurable 0<m<=w<=M<infinity.

- Define the mixed space as the kernel of the actual endpoint trace and prove compactness of its inclusion.
- Check compact interior tests belong and no nonzero constant belongs.
- Obtain the positive lowest eigenvalue from the constructed spectrum and preserve all mixed tests on that face only.
- Prove stability under the exact truncations used later without assuming the constant test belongs to the mixed domain.

### 49. prop:weak-eigen-bridge

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:smooth-weak-gradient`, `lem:weak-gradient-unique`, `prop:weak-gradient-hilbert`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:weak-eigen-bridge`.

Context and hypotheses: E is a real Euclidean space of positive finite dimension. D is a nonempty open subset, mu is volume restricted to D, and H_D is the exact pair graph defined by all ambient smooth compact tests with support in D. L2 objects are a.e. classes; the product uses the Hilbert 2-norm. Specialize E to Space d with d >= 1, and w=1. Firstness and simplicity refer to an actual nonzero eigenpair; simplicity includes firstness. No new target hypothesis is added by choosing a sufficiently large positive dimension.

- Use the literal existing Showcase definitions, including MemLp, all ambient compact tests/directions and all unrestricted H1 pairs in the eigenidentity.
- Prove representative/class maps both ways and nontriviality using injectivity.
- Firstness includes positivity and the eigenpair assertion; simplicity includes firstness plus one-dimensionality.
- Preserve a.e. scalar equality rather than pointwise equality on the ambient space.

### 50. cor:convex-neumann-realization

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:neumann-resolvent`, `prop:weak-eigen-bridge`, `thm:compact-form-spectrum`, `thm:convex-compact-inclusion`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:convex-neumann-realization`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume.

- Instantiate the prior resolvent and compact spectral results with the actual compact inclusion just proved.
- Use connectedness for the simple zero eigenspace and identify the next eigenvalue as the least positive one.
- For weight one invoke the exact Showcase bridge; retain its unrestricted Neumann test class.
- Do not infer continuity on the closure or simplicity of the first positive eigenvalue.

### 51. lem:form-ground-nonnegative

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:convex-neumann-realization`, `cor:cylinder-mixed-realization`, `lem:level-set-truncations`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:form-ground-nonnegative`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume. Use measurable weights 0<m<=w<=M<infinity. V is the full graph or the proved cylinder trace-zero subspace, with the actual compact eigenbasis. Order and infinity bounds are a.e./essential, not pointwise boundary assertions.

- Apply absolute value to a minimizer for the lowest eigenvalue in the whole chosen form space.
- Use the level-set gradient identity to prove exact equality of energies, and trace commutation for mixed membership.
- Prove the weak eigenidentity of the minimizer by quadratic variation.
- Do not apply this to the first positive Neumann eigenvector: absolute value generally destroys its mean-zero condition.
- Conclude only nonnegativity and nonzero norm, not strict positivity or simplicity.

### 52. lem:core-mixed-explicit

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:cylinder-mixed-realization`, `lem:form-ground-nonnegative`, `prop:cylinder-endpoint-trace`, `prop:interval-spectral-realization`, `prop:interval-uniform`.

Prerequisite packages: `basic-analysis`, `interval-spectral-form`, `convex-domain-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:core-mixed-explicit`.

Context and hypotheses: A=4, B=B_n is a bounded nonempty open ball, 2<=a_n(y)<=b is measurable with b finite, epsilon>=0, and V_n=|y|^2+a_n(y)x+epsilon*x^2. The mixed boundary condition is zero trace at x=0. pi_n is proportional to exp(-|y|^2) on B; p_n=pi_n{a_n!=2}<1. lambda_n is the actual lowest mixed form eigenvalue, not an assumed regular eigenfunction parameter.

- Construct the actual cylinder mixed form and choose a nonnegative ground state by lem:form-ground-nonnegative; do not assume strict positivity or simplicity.
- Use a.e. AC slices and the proved endpoint trace for the longitudinal integration by parts. No mixed smooth density is required.
- Check the scalar interval eigenfunction is an actual cylinder test by a C1 endpoint extension.
- Show the integral against the positive interval eigenfunction is positive using nonnegative nonzero L2 norm.
- Define pi_n as the Gaussian density normalized on the transverse ball and retain the exact factor 1-p_n in the denominator.
- Use the already constructed interval spectral convergence for epsilon=D_*/n.

### 53. lem:coupling-explicit

Proposed location: `HotSpots/Analysis/ConvexNeumann.lean`. Status: conditional_local_argument; named_foundations_still_required.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `reflected-sde`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:coupling-explicit`.

- Use the same Brownian path so the difference has locally bounded variation.
- Check both normal signs and regulator support; prove the squared-distance inequality as a measure inequality.
- Regularize the distance by sqrt(distance_squared + alpha_squared) so zeros cause no division error.

### 54. prop:actual-hot-explicit

Proposed location: `HotSpots/Core/Normalization.lean`. Status: conditional_local_argument; named_foundations_still_required.

Dependencies: `lem:coupling-explicit`, `prop:hot`.

Prerequisite packages: `reflected-sde`, `stochastic-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:actual-hot-explicit`.

- Build both strong solutions on a space with independent Brownian coordinates and independent stationary OU initial data.
- Continue the actual transverse motion after killing with OU drift using the same transverse noise.
- Choose t0 from fixed statistic margins, then n0, and prove constants are uniform over actual initial points.

### 55. lem:projection-explicit

Proposed location: `HotSpots/Core/ProductMixing.lean`. Status: conditional_local_argument; named_foundations_still_required.

Dependencies: `lem:core-mixed-explicit`, `prop:interval-uniform`.

Prerequisite packages: `transverse-heat-mixing`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:projection-explicit`.

- Prove the exact three-term operator identity with exp(Delta_n*t), not a separate exp(lambda_0*t) loss.
- Bound the rank-one projection norm uniformly by a positive denominator.
- Choose fixed K>1 and exhibit all three errors as sequences tending to zero.

### 56. lem:normalization-explicit

Proposed location: `HotSpots/Core/Normalization.lean`. Status: conditional_local_argument; named_foundations_still_required.

Dependencies: `lem:projection-explicit`, `prop:actual-hot-explicit`, `prop:hot`.

Prerequisite packages: `reflected-sde`, `stochastic-calculus`, `diffusion-semigroup-identification`, `core-spectral-form`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:normalization-explicit`.

- Compare killed observables on a common probability space up to plateau exit or killing.
- Prove the stopped supermartingale inequality with zero killing value and zero reflecting derivative.
- Retain reaction amplification in every bad-event error and prove it vanishes.
- The Gaussian integral is unnormalized: retain c_n times Gamma(B_n), then explicitly bound the omitted mass.
- Obtain both inequalities for c_n and uniformity in the Gaussian variance parameter.

### 57. lem:brownian-exit

Proposed location: `HotSpots/Core/TransverseHeat.lean`. Status: conditional_local_argument; named_foundations_still_required.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `stochastic-calculus`, `diffusion-semigroup-identification`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:brownian-exit`.

- Use a submartingale maximum over the entire time interval and its Gaussian quadratic exponential moment.
- Pass from finite grids to continuous time including the non-strict threshold.
- Compare coupled observables via the first-hit event, not an endpoint-only tail.

### 58. lem:transport-commutator

Proposed location: `HotSpots/Foundations/WeakTransport.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:lipschitz-mollifier`.

Prerequisite packages: `local-lipschitz-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:transport-commutator`.

- Prove the residual bound by subtracting the convolution of a dot grad(F), which is zero a.e.
- Use translation invariance for each fixed convolution center.
- Apply the chain rule to smooth F_delta along a compact interior curve, then let delta tend to zero.
- Never restrict an a.e. identity directly to a single characteristic curve.

### 59. prop:characteristics-explicit

Proposed location: `HotSpots/Foundations/WeakTransport.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:lipschitz-mollifier`, `lem:transport-commutator`.

Prerequisite packages: `ordinary-ode`, `local-lipschitz-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:characteristics-explicit`.

- Include the radial-sign hypothesis; this specializes the original transport input to the actual wing geometry.
- Construct a globally bounded Lipschitz extension using projection onto the ball and prove radial invariance.
- Truncate the backward curve away from z=0 before mollifying, then pass to the continuous entrance trace.
- Prove existence as well as uniqueness; check the a.e. PDE of the formula by differentiability along local characteristics.
- Extend equality to the whole closed cylinder by continuity.

### 60. lem:clipping

Proposed location: `HotSpots/Core/Clipping.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `def:scalar`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:clipping`.

- Partition at both breakpoints; handle zero coefficients and boundary values explicitly.

### 61. lem:hcalc

Proposed location: `HotSpots/Core/Statistics.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:clipping`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:hcalc`.

- Keep C1,1 and a.e. second derivatives distinct from everywhere classical second derivatives.

### 62. lem:wing-flow-explicit

Proposed location: `HotSpots/Wings/Transport.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:clipping`, `lem:hcalc`, `prop:characteristics-explicit`.

Prerequisite packages: `ordinary-ode`, `wing-compactness`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:wing-flow-explicit`.

- Fix n before sending m to infinity and ensure r_m >= 1/2 on the entire ball.
- Give a common Lipschitz bound and a vanishing uniform difference for the vector fields.
- Verify the explicit clipping ODE in all three coordinate regions, including the junctions.
- Keep characteristic times in [0,1] and use uniqueness of all subsequential limits for full convergence.

### 63. prop:spherical-projection-explicit

Proposed location: `HotSpots/Foundations/SphereGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:lipschitz-mollifier`, `lem:polar-probability`, `prop:sphere-gap-explicit`, `prop:weak-gradient-hilbert`, `thm:convex-smooth-density`.

Prerequisite packages: `domain-sobolev`, `polar-measure`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:spherical-projection-explicit`.

- Define the angular average as an L2 operator via Fubini; avoid evaluating an arbitrary a.e. representative on a fixed ray.
- Prove idempotence, L2 orthogonality, derivative formulas and energy orthogonality separately.
- Check the weak derivative across the fiber axis using a locally Lipschitz representative and the null-axis fact.
- Keep R(x) as an integration bound; no differentiation of this bound occurs in the projection derivative identities.
- Use ambient smooth density and closedness to pass the contraction, energy splitting and angular gap to all domain H1 functions.
- Weak-gradient closedness is now available from prop:weak-gradient-hilbert; the convex-domain density theorem now discharges the smooth-density premise for the actual convex domains.
- For the actual convex domains use cor:convex-density-discharge to instantiate the retained density premises. Do not infer the same density result for an arbitrary nonconvex domain.

### 64. lem:angular-exclusion-explicit

Proposed location: `HotSpots/Barrel/AngularGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:spherical-projection-explicit`.

Prerequisite packages: `weak-neumann-form`, `domain-sobolev`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:angular-exclusion-explicit`.

- Use (I-P)u as the actual unrestricted Neumann form test.
- Prove projection commutes with the weak eigenfunction identity before using its range.
- State a strict eigenvalue threshold and derive a positive eventual margin for every sufficiently large p.
- Apply to every first eigenfunction, including multiplicity; do not assume simplicity while proving radiality.
- For the actual convex domains use cor:convex-density-discharge to instantiate the retained density premises. Do not infer the same density result for an arbitrary nonconvex domain.

### 65. prop:radial-pullback-explicit

Proposed location: `HotSpots/Barrel/RadialSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:spherical-projection-explicit`, `prop:weak-gradient-hilbert`, `thm:convex-smooth-density`.

Prerequisite packages: `domain-sobolev`, `polar-measure`, `local-lipschitz-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:radial-pullback-explicit`.

- Assume the base is nonempty and the radius has a positive lower bound; justify both probability normalizations.
- Approximate a radial H1 function by projecting ambient smooth approximants.
- Derive the profile derivatives by the a.e. chain rule for the Lipschitz radius and bound differences in weighted L2.
- Identify limiting weak derivatives on compact subsets away from s=0 and prove the exact energy identity by strong convergence.
- Construct the profile using the polar L2 isometry, not point evaluation of an a.e. function at a chosen angle.
- Weak-gradient closedness is now available from prop:weak-gradient-hilbert; the convex-domain density theorem now discharges the smooth-density premise for the actual convex domains.
- For the actual convex domains use cor:convex-density-discharge to instantiate the retained density premises. Do not infer the same density result for an arbitrary nonconvex domain.

### 66. lem:energy

Proposed location: `HotSpots/Barrel/RadialSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:energy`.

- Use the actual Euclidean square and the exact radial probability moments.

### 67. lem:radial

Proposed location: `HotSpots/Barrel/RadialSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:radial`.

- Retain finite-endpoint terms with their correct sign before passing to the infinite interval.

### 68. lem:radial-density-estimates

Proposed location: `HotSpots/Barrel/RadialSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:energy`, `lem:radial`, `prop:radial-pullback-explicit`.

Prerequisite packages: `domain-sobolev`, `polar-measure`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:radial-density-estimates`.

- Apply the scalar radial Poincare inequality only to smooth-in-s approximants and pass both sides in L2.
- Prove the averaged x-derivative identity with radial compact cutoffs tending to one; no derivative of those cutoffs occurs.
- Use positive density bounds to obtain an ordinary base H1 function.
- Require Lip(R)<1 and substitute R_max^2<=2Tp only after the exact energy-square inequality.
- For the actual convex domains use cor:convex-density-discharge to instantiate the retained density premises. Do not infer the same density result for an arbitrary nonconvex domain.

### 69. lem:weak-eigen-identities

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:smooth-weak-gradient`, `lem:zero-gradient-constant`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:weak-eigen-identities`.

Context and hypotheses: E is a real Euclidean space of positive finite dimension. D is a nonempty open subset, mu is volume restricted to D, and H_D is the exact pair graph defined by all ambient smooth compact tests with support in D. L2 objects are a.e. classes; the product uses the Hilbert 2-norm. The measurable weight has bounds 0 < m <= w <= M < infinity a.e. on D. H_(D,w) keeps the unweighted weak derivative identity; its inner product and energy use w times mu. D has finite volume. The zero-kernel conclusion additionally assumes connectedness, and the signed closure-extrema conclusion additionally assumes boundedness and continuity on the closure.

- Test the actual eigenfunction against itself, the constant pair and other eigenfunctions; justify every integral.
- Keep the all-H1 Neumann test class. Mixed problems cannot use the constant test.
- Derive closure sign extrema only with boundedness/continuity; do not infer a positive frontier maximum.

### 70. cor:interval-spectral-discharge

Proposed location: `HotSpots/Core/IntervalSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:interval-spectral-realization`, `prop:interval-uniform`.

Prerequisite packages: `basic-analysis`, `ordinary-ode`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:interval-spectral-discharge`.

Context and hypotheses: Use A=4 and the parameter ranges of prop:interval-uniform: sufficiently small epsilon>=0 for the mixed weight exp(-2x-epsilon*x^2), and 2<=a<=b for the Neumann comparison weight exp(-a*x-epsilon*x^2). Normalize each measure by its positive finite mass; the spectral semigroup is the constructed variational series.

- Instantiate every spectral hypothesis of the earlier uniform interval proposition with the newly constructed form and semigroup.
- Handle normalization by scaling both form and scalar product.
- Conclude the actual interval analytic estimates; leave killed/reflected diffusion identification explicitly separate.

### 71. prop:resolvent-order-explicit

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:cylinder-mixed-realization`, `lem:level-set-truncations`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:resolvent-order-explicit`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume. Use measurable weights 0<m<=w<=M<infinity. V is the full graph or the proved cylinder trace-zero subspace, with the actual compact eigenbasis. Order and infinity bounds are a.e./essential, not pointwise boundary assertions.

- Construct the s-dependent resolvent by Riesz with the equivalent L2-plus-s-energy norm.
- Test against the negative part and against (u-1)_+ with their actual gradient formulas and mixed trace membership.
- Prove the spectral coefficient formula and both L2 and essential-Linfinity contractions.
- Use the constant pair only for the full Neumann identity R_s 1=1; mixed spaces give only 0<=R_s 1<=1.

### 72. cor:heat-order-explicit

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:spectral-heat-explicit`, `prop:resolvent-order-explicit`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:heat-order-explicit`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume. Use measurable weights 0<m<=w<=M<infinity. V is the full graph or the proved cylinder trace-zero subspace, with the actual compact eigenbasis. Order and infinity bounds are a.e./essential, not pointwise boundary assertions.

- Prove convergence of N-fold resolvents to the actual spectral semigroup by its coefficient formula and dominated Parseval.
- Pass a.e. order bounds using L2-closedness of order intervals.
- Use the constant eigenfunction and self-adjointness for Neumann mass preservation.
- Do not infer pointwise boundary regularity, a heat kernel or diffusion identification from these order properties.

### 73. lem:geometry

Proposed location: `HotSpots/Barrel/Geometry.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:geometry`.

- Prove the entire closed barrel and boundary decomposition, including intersections.

### 74. cor:convex-density-discharge

Proposed location: `HotSpots/Assembly/ShowcaseBridge.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:geometry`, `prop:conditional-weak`, `prop:radial-pullback-explicit`, `prop:spherical-projection-explicit`, `prop:weak-gradient-hilbert`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`, `polar-measure`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:convex-density-discharge`.

Context and hypotheses: E has positive finite Euclidean dimension; D is nonempty, bounded, open and convex. Weak pairs and graph norms are exactly those already constructed from Showcase-style tests; unless weighted explicitly, measure is restricted Lebesgue volume.

- Check actual barrel convexity, boundedness and positive radius before instantiating ambient smooth density.
- Discharge the exact density and closedness premises of the angular/radial and product-core gradient arguments.
- Keep all other local hypotheses and do not claim density for arbitrary nonconvex domains or every mixed boundary condition.

### 75. lem:smooth-multiplier-explicit

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:cylinder-endpoint-trace`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:smooth-multiplier-explicit`.

Context and hypotheses: D bounded open Euclidean; actual weak L2 pair; ambient smooth multiplier with bounded value and gradient. Cylinder trace conclusion only on the previously defined product domain.

- Use the compact test eta times psi in the actual weak identity and prove integrability of both product-gradient terms.
- For compact support, preserve support strictly inside D. For cylinder traces identify the AC fiber product before endpoint evaluation.

### 76. lem:log-energy-explicit

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:bounded-c1-chain`, `lem:smooth-multiplier-explicit`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:log-energy-explicit`.

Context and hypotheses: D bounded nonempty open convex of positive dimension; measurable 0<m<=W<=M; u>=0 a.e.; lambda>=0; weak eigenidentity for all compactly supported graph functions.

- Construct the globally C1 bounded-derivative reciprocal extension explicitly for each positive epsilon.
- Prove eta squared divided by u+epsilon is an admissible graph test with compact support, not merely a measurable function.
- Keep the nonnegative lambda term and the uniform-in-epsilon local energy constant 4M/m.

### 77. prop:ground-positive-ae

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:convex-cell-poincare`, `lem:log-energy-explicit`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:ground-positive-ae`.

Context and hypotheses: Same actual weighted weak local eigenfunction as lem:log-energy-explicit; strictly positive L2 norm. Positivity concluded only a.e., without a continuous representative.

- Use both orders of the A times B variance integral to obtain its positive logarithmic lower bound.
- Prove each relatively compact ball has either zero or positive-a.e. solution and propagate via an open disjoint cover of the connected domain.
- Use a countable ball cover for the final a.e. conclusion; do not take an uncountable union of null sets.

### 78. thm:lowest-simple-explicit

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:level-set-truncations`, `prop:ground-positive-ae`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:lowest-simple-explicit`.

Context and hypotheses: Bounded positive weight on a bounded nonempty open convex domain; V closed linear graph subspace containing every compactly supported graph function and stable under positive/negative parts; lowest Rayleigh infimum attained without a mean-zero condition.

- Use the exact zero-level gradient result to prove absolute value preserves total energy.
- Derive the full V eigenidentity by quadratic variation, including for the two sign-part minimizers.
- Rule out sign changes and then a nonzero orthogonal ground state using strict a.e. positivity and the positive-integral criterion.
- Do not apply the theorem to the mean-zero Neumann subspace or claim everywhere positivity.

### 79. lem:cylinder-gluing-explicit

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:cylinder-endpoint-trace`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:cylinder-gluing-explicit`.

Context and hypotheses: C=(-A,A) times B with Euclidean product norm, A>0 and B bounded nonempty open convex; actual graph pairs on each half; half endpoint traces at x=0.

- Retain the common-face term Tr(f_minus)-Tr(f_plus) and prove it vanishes under trace equality.
- For transverse tests, cut off only in x and pass dominated convergence; no x derivative of the cutoff enters.
- Prove trace matching for restrictions of a full weak pair by ambient smooth density, not an assumed gluing theorem.

### 80. prop:cylinder-parity-explicit

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:cylinder-gluing-explicit`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:cylinder-parity-explicit`.

Context and hypotheses: Same cylinder; measurable even weight W with fixed positive lower and upper bounds. Distinguish full normalized measure, normalized half measure, and unnormalized volume.

- Transport the compact-test weak identity by the coordinate reflection and record the reflected weak gradient.
- Prove odd extension belongs to the graph exactly when the half trace is zero; even extension always belongs.
- Prove both L2 and energy orthogonality; account for factor two before normalization and factor one afterwards.

### 81. lem:parity-eigen-explicit

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:cylinder-parity-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:parity-eigen-explicit`.

Context and hypotheses: The actual weighted cylinder and even/odd graph identifications; full half Neumann tests for even extension and zero-at-zero half mixed tests for odd extension.

- Split every full graph test into its two parities and apply the half equation only to the matching admissible component.
- Prove both directions of the weak eigenfunction correspondence, with nonzero norm preserved and no classical boundary condition assumed.

### 82. lem:core-cutoff-construction

Proposed location: `HotSpots/Core/Potential.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:core-cutoff-construction`.

Context and hypotheses: Fixed beta,d_star>0 and a later c0>0. The function Theta:R3->[0,1] is smooth, zero on the stated hot box and one on the three specified plateau half-spaces.

- Build a smooth transition from a nonnegative nonzero compact bump in (0,1) and prove positivity of its integral.
- Check all three affine scales and the product formula; obtain bounded first and second derivatives.
- For each cold threshold prove the displayed uniform neighborhood lies in a plateau, including points satisfying only one cold inequality.

### 83. lem:detector

Proposed location: `HotSpots/Core/Detector.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:detector`.

- Construct the compact bump away from the clipping breakpoint and retain uniform parameter margins.

### 84. lem:mgf

Proposed location: `HotSpots/Core/Statistics.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:mgf`.

- Use uniform exponential moments, a centered quadratic remainder and finite independence.

### 85. lem:gaussstats

Proposed location: `HotSpots/Core/Statistics.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:mgf`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:gaussstats`.

- Use the explicit Gaussian quadratic integral uniformly in variance.

### 86. lem:core-mass-explicit

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:core-cutoff-construction`, `lem:detector`, `lem:gaussstats`.

Prerequisite packages: `basic-analysis`, `gaussian-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:core-mass-explicit`.

Context and hypotheses: Independent centered variance-1/2 Gaussian coordinates; pi_n is their conditional law on B(0,2 sqrt n). a_n uses the fixed detector and explicit cutoff.

- Bound failure of the hot box by the three fixed deviations and apply the existing Gaussian statistic concentration proofs plus a union bound.
- Use the exact second moment n/2 and Markov to prove the conditioning denominator is at least 7/8 for every n>=1.
- Identify the normalized ball density and obtain fixed C,c>0, then prove p_n<1 eventually.

### 87. cor:core-parity-gap-explicit

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:cylinder-mixed-realization`, `lem:core-mass-explicit`, `lem:core-mixed-explicit`, `lem:parity-eigen-explicit`, `prop:core-variance-explicit`, `thm:lowest-simple-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:core-parity-gap-explicit`.

Context and hypotheses: Even weighted cylinder with an attained lowest half mixed eigenvalue lambda_D and a half Neumann gap gamma>lambda_D. This general deduction is instantiated on the actual core using the proved marginal/variance route, exceptional-mass bound and mixed comparison.

- Prove positivity of lambda_D from mixed compact realization, and its a.e. simplicity from thm:lowest-simple-explicit.
- Show the even component of every full mean-zero test restricts to a half mean-zero function.
- Use strict gap separation to exclude the entire even eigenspace at lambda_D, including when other eigenvalues have multiplicity.
- For the actual core use gamma_n=1/max(C_x,n,C_y,n); prove its limit exceeds lambda_0 and intersect the eventual tails with the mixed comparison. The required marginal bound is now proved in prop:core-marginal-direct.

### 88. lem:barrel-ray-slices

Proposed location: `HotSpots/Barrel/OuterTrace.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:geometry`, `lem:interval-ac`, `lem:polar-probability`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`, `polar-measure`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:barrel-ray-slices`.

Context and hypotheses: D bounded nonempty open convex in R^k, k>=1; p>=2; R positive concave Lipschitz on closure D with positive min and finite max; actual barrel weak pair, normalized volume mu, base law proportional to R^p, normalized sphere law and beta_p.

- Choose a smooth approximation with summable squared graph errors and pull them back by the polar measure identity.
- Use one null exceptional set from Tonelli and countably many intervals [1/ell,1], then interval weak closedness and the AC representative theorem.
- Prove endpoint measurability, representative independence and the factor R(x) in the derivative. Do not assert trace L2 boundedness before the next lemmas.

### 89. lem:radial-anchored-explicit

Proposed location: `HotSpots/Barrel/OuterTrace.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:radial`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:radial-anchored-explicit`.

Context and hypotheses: Positive integer p; beta_p density p*s^(p-1); h locally AC on (0,1], h in L2(beta_p), finite integral s^2*abs(h_prime)^2.

- Keep the endpoint value h(1), not an arbitrary mean; derive the full anchored inequality before the trace bound.
- Integrate on finite transformed intervals, retain the nonpositive endpoint term and handle a zero squared norm before division.

### 90. prop:barrel-outer-trace-explicit

Proposed location: `HotSpots/Barrel/OuterTrace.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:barrel-ray-slices`, `lem:level-set-truncations`, `lem:radial-anchored-explicit`.

Prerequisite packages: `basic-analysis`, `polar-measure`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:barrel-outer-trace-explicit`.

Context and hypotheses: Barrel and ray representatives from lem:barrel-ray-slices; trace space L2 of nu times normalized sphere. No Hausdorff surface measure or vertical trace object is assumed.

- Prove the trace norm estimate with constants 2 and 8*R_star^2/p^2 for the actual weak pair.
- Prove linearity, positivity, commutation with each truncation and vanishing for compactly supported graph functions.
- Identify evaluation of an already given continuous closure representative only a.e. on the parameter space.

### 91. cor:barrel-mixed-realization-explicit

Proposed location: `HotSpots/Barrel/OuterTrace.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:radial-anchored-explicit`, `prop:barrel-outer-trace-explicit`, `thm:compact-form-spectrum`, `thm:convex-compact-inclusion`, `thm:lowest-simple-explicit`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:barrel-mixed-realization-explicit`.

Context and hypotheses: The actual barrel trace kernel V_Gamma, normalized volume, radius upper bound R_star>0 and p>=2.

- Derive the gap p^2/(4*R_star^2) directly from the anchored ray inequality for every trace-zero graph function.
- Check closedness, L2 density, compact inclusion and truncation stability of this particular trace kernel before spectral instantiation.
- Apply generic lowest-form simplicity with its compact-support inclusion verified; do not add a condition on the vertical boundary.

### 92. lem:barrel-radial-green-explicit

Proposed location: `HotSpots/Barrel/OuterTrace.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:smooth-weak-gradient`, `prop:barrel-outer-trace-explicit`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`, `polar-measure`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:barrel-radial-green-explicit`.

Context and hypotheses: Barrel as above; ambient C2 radial b0 on R^p, b(x,w)=b0(w)=B(abs(w)); arbitrary actual graph test v.

- Prove the radial boundary coefficient is p*B_prime(R)/R for normalized volume and the chosen parameter trace measure.
- Justify the zero endpoint at radius zero from B_prime(0)=0 and B_prime(r)=O(r), initially for smooth v.
- Pass bulk, energy and boundary terms by full graph density and boundedness of the constructed trace; do not invoke an unsupported curved divergence theorem.

### 93. prop:barrel-comparison-explicit

Proposed location: `HotSpots/Barrel/OuterTrace.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:barrel-mixed-realization-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:barrel-comparison-explicit`.

Context and hypotheses: Actual barrel mixed trace kernel and gap gamma=p^2/(4*R_star^2); real lambda<gamma; z graph function with nonnegative trace and nonnegative weak residual against every nonnegative mixed test.

- Prove the negative part is an admissible trace-zero test and record both negative signs in its energy/L2 pairings.
- Conclude a.e. nonnegativity from the strict gap; extend to closure only under an explicit continuous representative hypothesis.

### 94. prop:barrel-barrier-control-explicit

Proposed location: `HotSpots/Barrel/OuterTrace.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:barrel-radial-green-explicit`, `prop:barrel-comparison-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:barrel-barrier-control-explicit`.

Context and hypotheses: Paper barrel with R_star^2<=2*T*p, T>0; L>=0, C0>L+1, p/(8*T)>L and 2*C0^2*T/p<=C0-L-1; eigenvalue 0<=lambda<=L; bounded essential outer trace.

- Compute the p-coordinate Laplacian and verify each displayed inequality and denominator condition.
- Use the proved radial Green identity for all mixed weak tests; no corner or vertical boundary normal is assumed.
- Apply comparison to Q*b plus/minus u and handle Q=0 explicitly. Preserve essential-supremum versus pointwise scope.

### 95. cor:barrel-residual-comparison-explicit

Proposed location: `HotSpots/Barrel/OuterTrace.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:barrel-barrier-control-explicit`, `prop:barrel-comparison-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:barrel-residual-comparison-explicit`.

Context and hypotheses: Same explicit barrel barrier parameters; delta, eta>=0; trace error bounded by delta and weak residual bounded by eta times integral v for every nonnegative mixed graph test.

- Compare (delta+eta)*b plus/minus z, checking the trace and weak residual inequalities separately.
- Include delta=eta=0 and do not claim the heat regularity or residual calculation has been established.

### 96. cor:barrel-trace-average-l2

Proposed location: `HotSpots/Barrel/OuterTrace.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:barrel-ray-slices`, `lem:radial-anchored-explicit`, `prop:barrel-outer-trace-explicit`.

Prerequisite packages: `basic-analysis`, `polar-measure`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:barrel-trace-average-l2`.

Context and hypotheses: Actual barrel weak graph function radial in w a.e.; parameter trace and beta_p radial average. Eigenfunction normalization and energy identity used only for the final specialization.

- Use Fubini and uniqueness of AC ray representatives to show the endpoint trace is angle independent a.e.
- Prove the squared trace-average bound 4*R_star^2/p^2 times transverse energy and specialize to 8*T*lambda_p/p.
- Do not upgrade the L2 conclusion to uniform convergence without the missing pointwise regularity estimates.

### 97. cor:core-variance-rate

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:core-marginal-direct`, `prop:core-variance-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:core-variance-rate`.

Context and hypotheses: The actual anisotropic variance coefficients in prop:core-variance-explicit, with L1=A^2*K1^2, n>=4 and sqrt n>=L1; D_star,K1 remain fixed.

- Bound the transverse coefficient error by (6+L1)/sqrt n.
- Use exp(t)-1<=t*exp(t) and m_n<=3 for the longitudinal coefficient, retaining the explicit fixed constant.
- Show both errors are nonnegative and take their maximum.

### 98. lem:core-cutoff-bounds

Proposed location: `HotSpots/Core/Potential.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:core-cutoff-construction`, `lem:hcalc`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:core-cutoff-bounds`.

Context and hypotheses: Use the fixed smooth compact detector and the constructed Theta; n>=1,b>2. Define a_n by the three empirical statistics on all of Euclidean n-space, and estimate on the larger ball of radius 3 sqrt n.

- Derive S1^2=72+L_f^2 and S2^2=8+M_f^2 from the three component derivatives; track K1,K2 with the factor b-2.
- Prove local C1,1 regularity across every coordinate break y_i=+/-1 and the a.e. Hessian bound.
- Separately prove the derivative bounds on every affine line after finitely many crossings. Constant coordinates at a break contribute zero excess derivatives; do not apply an a.e. ambient bound to an arbitrary exceptional line.

### 99. lem:core-convex-explicit

Proposed location: `HotSpots/Core/Potential.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:core-cutoff-bounds`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:core-convex-explicit`.

Context and hypotheses: Actual V_n=a_n(y)|x|+(D_star/n)x^2+|y|^2 with D_star>K1^2/2. Assume n>=1 and n>=(A+1)K2 and work on (-A-1,A+1) times B(0,3 sqrt n).

- Partition each segment at all nonconstant x=0 and y_i=+/-1 crossings; treat x identically zero separately.
- Complete the displayed square to prove the second directional derivative is nonnegative on each piece.
- At x=0 prove the upward derivative jump is 2*a_n*|alpha|, and use C1 continuity at transverse breaks to conclude convexity of every line restriction.
- Integrate the explicit piecewise gradient bounds for a fixed-n Lipschitz bound on a neighborhood of the closed core.

### 100. cor:core-spectral-discharge

Proposed location: `HotSpots/Core/SpectralGap.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:core-parity-gap-explicit`, `lem:core-convex-explicit`, `lem:core-cutoff-bounds`, `lem:core-cutoff-construction`, `lem:core-mass-explicit`, `lem:core-mixed-explicit`, `prop:core-variance-explicit`.

Prerequisite packages: `basic-analysis`, `core-spectral-form`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:core-spectral-discharge`.

Context and hypotheses: Choose the actual fixed detector, explicit cutoff,b>2 and D_star>K1^2/2, before taking n to infinity. The full form is the actual weak Neumann form on (-4,4) times B_n.

- Instantiate all weighted graph and compact-form constructions using the positive bounded weights at each fixed n.
- Combine the proved variance coefficients and exceptional-mass mixed comparison to obtain strict gap separation eventually.
- Use parity and lowest mixed simplicity to prove full firstness and a.e. simplicity; give an odd positive-a.e. half representative and weighted L2 normalization.
- Intersect finitely many eventual tails so the assertion holds for every sufficiently large integer n. Do not infer closure continuity, pointwise positivity or maximum normalization.

### 101. lem:core-extension-explicit

Proposed location: `HotSpots/Wings/Geometry.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:core-convex-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:core-extension-explicit`.

Context and hypotheses: Nonempty compact convex K in finite-dimensional Euclidean space, convex L-Lipschitz v on K, L>=0. Use the minimum of v(a)+L*norm(z-a). In the application K is the closed core and coordinate reflection preserves K and v.

- Obtain a finite attained minimum from continuity and compactness for each z; do not assume a supporting hyperplane or subgradient.
- Use Lipschitz continuity for agreement, two minimizing-point comparisons for the global Lipschitz bound, and the convex combination of two minimizers for convexity.
- Prove reflection invariance by substitution in the minimum and make the extension positive on the required bounded enlarged cylinder by an explicit additive shift.

### 102. lem:wing-geometry-explicit

Proposed location: `HotSpots/Wings/Geometry.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:core-extension-explicit`, `lem:hcalc`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:wing-geometry-explicit`.

Context and hypotheses: Fix n first and then m>0 with m^2>=4*max g_n on the larger ball of radius 3 sqrt n. The shifted extension is at least one on a neighborhood of the finite enlarged cylinder. ell is a positive real parameter.

- Prove r_m>=1/2 and r_m<=1 on the larger ball, and verify convexity and C1,1 regularity of g_n.
- Complete the square in the scalar supremum formula for Psi_m; prove monotonicity in z before composing with the convex positive-part coordinate.
- Bound derivatives on a finite neighborhood and prove core agreement and evenness of the maximum potential.
- Fix C^2/2 above the extension maximum before ell varies; prove purity for z>=C/sqrt ell and monotonicity of every wing fiber.

### 103. lem:wing-gaussian-tail

Proposed location: `HotSpots/Wings/Confinement.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:wing-geometry-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:wing-gaussian-tail`.

Context and hypotheses: 0<=a<L, ell>0 and 0<r<=1. The actual total normalization is Z_ell, and Z_0 is the positive fixed shifted-core normalization.

- Use z=a+t and the positive sqrt(ell) substitution; bound the rescaled tail by one on [0,1] and exp(-s/2) on [1,infinity).
- Prove the tail bound including the factor exp(-ell*a^2/(2r)); integrate both actual wings to obtain 0<=Z_ell-Z_0<=6*volume(B_n)/sqrt ell.
- Keep attaching interfaces null and prove Z_0 is finite and strictly positive.

### 104. lem:wing-gaussian-gap

Proposed location: `HotSpots/Wings/Confinement.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:cylinder-slices-explicit`, `lem:interval-ac`, `prop:cylinder-endpoint-trace`, `prop:interval-spectral-realization`.

Prerequisite packages: `basic-analysis`, `interval-spectral-form`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:wing-gaussian-gap`.

Context and hypotheses: Finite interval a<L with a>=0, positive ell and r in (0,1]; Gaussian weight exp(-ell*z^2/(2r)). The inequality concerns every AC q with q(a)=0 and finite L2 derivative.

- Use the actual interval mixed realization and a nonnegative continuous lowest state; test against z-a.
- Retain the nonnegative terminal contribution u(L)w(L), prove the integral against z-a is strictly positive, and divide to obtain lambda_D>=ell/r.
- Pass through the variational characterization to every admissible AC q, then apply on actual cylinder sections. Do not impose an unproved terminal condition on q or assume zero-trace smooth density.

### 105. lem:cylinder-entrance-zero

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:cylinder-gluing-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:cylinder-entrance-zero`.

Context and hypotheses: Bounded nonempty open convex B; a<c<b. A graph pair on (c,b) times B has zero entrance trace. Extend the value and all gradient components by zero to the longer cylinder.

- For the longitudinal derivative use a.e. AC integration by parts and the zero interface trace.
- For each transverse derivative use longitudinal compact cutoffs with zero transverse derivative and dominated convergence.
- Prove exact norm/energy preservation under the given weight, then use the extended graph test in the full eigenidentity. No boundary condition is imposed on the full eigenfunction at c.

### 106. prop:wing-comparison-explicit

Proposed location: `HotSpots/Wings/Confinement.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:level-set-truncations`, `lem:wing-gaussian-gap`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:wing-comparison-explicit`.

Context and hypotheses: Pure wing Q=(a,L_m) times B_n, a>=0; lambda<ell. u is an actual graph function with nonnegative entrance trace and a nonnegative weak residual against all nonnegative zero-entrance tests.

- Use trace commutation to make u_minus an admissible mixed test.
- Apply the exact truncation identity and the proved pure-wing gap to force its norm to zero; no surface divergence theorem is assumed.

### 107. lem:wing-barrier-explicit

Proposed location: `HotSpots/Wings/Confinement.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:cylinder-entrance-zero`, `lem:wing-geometry-explicit`, `prop:wing-comparison-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:wing-barrier-explicit`.

Context and hypotheses: Actual geometry, a=C/sqrt ell<L_m, finite eigenvalue bound 0<=lambda<=L, beta*C>=2(L+1), ell>L and beta*L_m/sqrt ell<=1. Entrance absolute trace is bounded by H>=0.

- For b=1+beta*z/sqrt ell, prove the weak identity retaining the nonnegative terminal trace integral.
- Check all bounded coefficients and trace integrability at each fixed ell; use the exact inequality beta*sqrt ell*z/r_m-lambda*b>=2.
- Use entrance-zero extension for the restricted eigenidentity and apply comparison to H*b plus/minus F.
- Upgrade the resulting a.e. bound to the closure only when a continuous representative is given; treat the negative wing by reflection.

### 108. prop:wing-mass-energy

Proposed location: `HotSpots/Wings/Confinement.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:wing-gaussian-gap`, `lem:wing-gaussian-tail`, `lem:wing-geometry-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:wing-mass-energy`.

Context and hypotheses: Fix n,m and the pure-region constant C, with a=C/sqrt ell<L_m. F is an arbitrary actual full graph function; all displayed integrals are unnormalized. Core lower and upper weights w_minus,w_plus are fixed.

- On each AC fiber prove the transition estimate using monotonicity of the weight and weighted endpoint control.
- Subtract the entrance value only as a scalar fiber function; use the anchored gap and relative Gaussian tail bound without requiring a transverse gradient of that trace.
- Track K=2C+12 and J=C^2+12C+2, then add the two wings.
- Identify attaching values with actual core traces and prove the displayed weighted trace estimate from the interval of length 2A.
- Use Z_ell tending to Z_0>0 to deduce vanishing wing mass for any family with bounded probability norm and energy. Small geometric mass alone is not used for this conclusion.

### 109. lem:wing-odd-rayleigh

Proposed location: `HotSpots/Wings/Confinement.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:core-spectral-discharge`, `lem:wing-gaussian-tail`, `prop:cylinder-parity-explicit`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:wing-odd-rayleigh`.

Context and hypotheses: Actual core simple odd first eigenfunction u has probability L2 norm one; no pointwise regularity is assumed. The full wing form has an actual first-positive spectrum for each fixed positive ell.

- Approximate u in core graph norm by ambient smooth functions and take their odd parts; prove convergence using reflection isometry.
- Each fixed approximant is an admissible mean-zero full test with bounded values and derivatives on the fixed full cylinder.
- For each approximant first let ell tend to infinity, controlling wing energy by its own finite supremum; only afterwards let the approximation error tend to zero.
- Conclude the eigenvalue upper limit and a finite eventual bound without assuming transverse H1 regularity of an eigenfunction trace.

### 110. prop:wing-core-compactness

Proposed location: `HotSpots/Wings/SpectralLimit.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:wing-gaussian-tail`, `prop:wing-mass-energy`, `thm:compact-form-spectrum`, `thm:convex-compact-inclusion`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:wing-core-compactness`.

Context and hypotheses: A sequence ell_j tends to infinity, and F_j have uniformly bounded probability norms and energies on the fixed enlarged cylinder. Core and full normalizations are distinguished.

- Restrict the exact weak graph and obtain core graph bounds from agreement of weights and Z_ell/Z_0 tending to one.
- Use compact inclusion for strong core L2 convergence. Recover graph membership and energy lower semicontinuity using finite partial sums in the constructed core spectral basis.
- Use mass-energy confinement, not small wing measure alone, to pass unit norms and zero means.
- For two sequences use a common subsequence and Cauchy-Schwarz on their vanishing wing norms to preserve orthogonality.

### 111. thm:wing-spectral-l2

Proposed location: `HotSpots/Wings/SpectralLimit.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:core-spectral-discharge`, `lem:wing-odd-rayleigh`, `prop:wing-core-compactness`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:wing-spectral-l2`.

Context and hypotheses: For fixed sufficiently large core dimension n and fixed admissible real m, ell varies through positive reals. lambda_ell is the actual full first positive eigenvalue.

- Choose probability-unit eigenfunctions, test with one and themselves to obtain mean zero and energy=lambda_ell.
- Combine the upper limit and core compactness to prove every eigenvalue cluster limit is lambda_n.
- Identify equality in the core Rayleigh inequality by its spectral coefficients; use a.e. core simplicity to obtain the two signed unit limits.
- Use a sequence escaping every real tail if convergence failed; retain the original fixed-parameter order.

### 112. cor:wing-simple-odd

Proposed location: `HotSpots/Wings/SpectralLimit.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:wing-core-compactness`, `thm:lowest-simple-explicit`, `thm:wing-spectral-l2`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:wing-simple-odd`.

Context and hypotheses: The actual wing eigenvalues and core L2 convergence theorem; u is the probability-unit odd core eigenfunction positive a.e. on its positive half. u_zero denotes only the measurable zero extension used for L2 comparison.

- If simplicity failed on every tail, extract two full orthonormal first eigenfunctions and contradict the one-dimensional limiting core eigenspace.
- Use exact reflection and simplicity to obtain parity; rule out every-tail even choices by their nonzero odd core limits.
- Identify the odd restriction as the lowest actual mixed state, then use the proved a.e. positivity and simplicity to orient it.
- Positive core correlation excludes the negative unit limit and proves full-family core L2 convergence; explicitly split the varying-measure norm for convergence to u_zero.
- Do not claim u_zero is H1 or infer pointwise positivity, uniform convergence or maximum normalization.

### 113. lem:convex-local-volume

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:convex-inner-buffer`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:convex-local-volume`.

Context and hypotheses: Fix d>=1, a bounded nonempty open convex D, B(a,r) contained in D, closure D contained in the closed radius-R ball, and 0<r<=R. The positive weight bounds are a.e.; nu=w/Z is a probability.

- Construct the interior ball for centers on closure D using approximation by points of D; convexity alone does not permit assuming every closure point lies in D.
- Use theta=rho/(2(R+r)) and track c_0 exactly, including positivity and finite Euclidean ball volume.
- Transfer the volume bound to nu using m/Z; constants depend on the fixed domain and weight.

### 114. lem:convex-voronoi-cells

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:convex-local-volume`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:convex-voronoi-cells`.

Context and hypotheses: Use the preceding fixed-domain constants and 0<epsilon<=R+r. Cells are open sets, so actual ambient compact smooth tests restrict to them.

- Construct a finite maximal epsilon-separated family using a finite epsilon/2-ball cover and a finite counting bound.
- Define strict nearest-center cells and prove they are nonempty open convex sets of diameter at most 2epsilon.
- Prove the omitted ties form a finite union of proper affine hyperplanes; retain the condition that centers are distinct.
- Use D intersect B(center,epsilon/2) for the lower cell mass b epsilon^d. Do not assign this lower bound to clipped grid cells.

### 115. prop:convex-averaging-nash

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:convex-cell-poincare`, `lem:convex-voronoi-cells`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:convex-averaging-nash`.

Context and hypotheses: An arbitrary actual weak pair on the weighted convex domain; unweighted and nu-weighted means must be distinguished. All norms in the statement use nu.

- Restrict the weak pair to each open cell and apply the proved nonsharp cell Poincare bound there.
- Use the minimizing property of the weighted mean and the factor M/m to prove the exact A=2^(d+1)M/m.
- Prove orthogonality to the finite averaging projection and its Pythagorean identity.
- Bound the projection by its positive minimum cell mass; sum squares of nonnegative cell integrals before replacing them by the square of the total.

### 116. thm:convex-nash-explicit

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:convex-averaging-nash`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:convex-nash-explicit`.

Context and hypotheses: All actual weak pairs, d>=1; X=norm_2^2, Y=norm_1^2, E=energy. The inhomogeneous norm term is retained for the Neumann zero mode.

- Separate the zero a.e. function before dividing by X or Y.
- When epsilon_*=(2BY/X)^(1/d)<=s apply the averaging estimate and absorb exactly X/2.
- When epsilon_*>s use the defining ratio to control X^(2/d) by (2B)^(2/d)s^(-2)Y^(2/d).
- Track C_N=(2B)^(2/d)max(2A,s^(-2)); no homogeneous Neumann Nash inequality is asserted.

### 117. lem:heat-l1-explicit

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:heat-order-explicit`, `lem:spectral-heat-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:heat-l1-explicit`.

Context and hypotheses: Use the actual full Neumann or constructed mixed cylinder semigroup on L2(nu), with finite probability nu. Inputs remain in L2.

- Apply positive linearity to both inequalities -abs(f)<=f<=abs(f).
- Use self-adjointness with the L2 constant one and the proved bound 0<=S_t 1<=1.
- In the mixed case do not assume 1 belongs to the form domain or that mass is preserved.
- State an L1 norm inequality for L2 inputs; no new abstract L1 operator construction is needed.

### 118. lem:heat-energy-derivative

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:spectral-heat-explicit`, `thm:compact-form-spectrum`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:heat-energy-derivative`.

Context and hypotheses: The actual constructed compact form, its ordered eigenbasis and heat series; f in L2(nu), eta>=0, t>0. Energy is that of the unique graph lift.

- Use Parseval to express Y_eta as a scalar nonnegative series.
- On (delta,infinity), dominate absolute derivatives by c_j^2/(e delta), a summable sequence.
- Check openness, preconnectedness, summability at 2delta and the derivative theorem hypotheses; then choose delta<t.
- Use the proved form-domain energy series to identify the derivative; no classical heat equation or heat kernel is assumed.

### 119. lem:nash-scalar-decay

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:nash-scalar-decay`.

Context and hypotheses: A differentiable nonnegative real function on positive times, c>0 and alpha>0. No value at time zero is specified.

- Deduce monotonicity from the derivative sign by the mean value theorem.
- For y(t)>0 use positivity at every earlier positive time before differentiating y^(-alpha).
- Integrate the derivative lower bound by the mean value theorem and discard the nonnegative initial inverse power.
- Let the earlier positive time tend to zero; treat y(t)=0 separately.

### 120. prop:heat-one-two-explicit

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:heat-energy-derivative`, `lem:heat-l1-explicit`, `lem:nash-scalar-decay`, `thm:convex-nash-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:heat-one-two-explicit`.

Context and hypotheses: The same full Neumann or mixed cylinder form and the explicit convex Nash constant. Inputs belong to L2 of the probability measure.

- If norm_1(f)=0 prove f=0 as an L2 class before dividing.
- Damp by e^(-t), so the energy derivative contains exactly energy plus norm_2 squared.
- Use L1 contraction and Nash to obtain the scalar differential inequality with coefficient 2/(C_N H^(4/d)).
- Track the square root to C_H=(d C_N/4)^(d/4), and do not assert uniformity across dimensions or weights.

### 121. prop:heat-two-infinity-explicit

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:heat-one-two-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:heat-two-infinity-explicit`.

Context and hypotheses: The same actual self-adjoint semigroup, g in L2(nu), t>0; all conclusions are a.e. estimates.

- Obtain the dual pairing estimate against every h in L2 using the proved L1-to-L2 inequality.
- If the essential bound fails, select a positive-measure level set with threshold K+1/k.
- Test by sign(v) times that level-set indicator, which is bounded and belongs to L2 because nu is finite.
- Conclude the a.e. bound without assuming a kernel or an abstract L1 duality theorem.

### 122. cor:eigenfunction-essential-bound

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:spectral-heat-explicit`, `prop:heat-two-infinity-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:eigenfunction-essential-bound`.

Context and hypotheses: Every eigenvector of the actual full Neumann or constructed mixed cylinder form, lambda>=0. Simplicity is not a hypothesis.

- Apply S_t u=e^(-lambda t)u and the essential smoothing estimate.
- Choose t=d/(4(lambda+1)) and simplify to (e C_N(lambda+1))^(d/4).
- Only if a continuous closure representative is already given, use positivity on nonempty open subsets to identify its absolute maximum with the essential norm.
- Do not infer a spatial gradient estimate or a continuous representative merely from the essential value bound.

### 123. prop:bounded-gradient-representative

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:convex-inner-buffer`, `lem:convex-local-volume`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:bounded-gradient-representative`.

Context and hypotheses: An actual weak pair on a bounded open convex domain, with an a.e. Euclidean gradient norm bound L>=0. The gradient bound is a premise still to be supplied for the relevant eigenfunctions.

- Repeat inward pullback and nonnegative mollification with the cutoff equal to one on every convolution ball meeting closure D.
- Retain the exact gradient bound tL<=L while choosing radii that give convergence in the actual graph norm.
- Use segment integration on closure D to give each smooth approximant the same Lipschitz bound.
- Prove uniform Cauchy convergence from L2 Cauchy convergence and the uniform lower volume bound; do not infer pointwise convergence directly from L2.
- Identify the scalar class, prove uniqueness on the closure, and identify its essential absolute norm under equivalent bounded positive weights.

### 124. lem:fixed-domain-uniform-upgrade

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:convex-local-volume`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:fixed-domain-uniform-upgrade`.

Context and hypotheses: A fixed bounded nonempty open convex domain and fixed positive bounded weight, with beta=m c_0/Z. h is already L-Lipschitz on closure D.

- At an attained absolute maximum H, use rho=min(s,H/(2(L+1))) and prove Q^2>=beta H^2 rho^d/4.
- Separate the two radius cases and keep both explicit constants and exponents.
- Apply the inequality to differences to turn an L2-Cauchy sequence with common Lipschitz bound into a uniform-Cauchy sequence.
- Identify its given L2 limit and preserve the common Lipschitz constant.
- Do not transfer these fixed-weight constants to the changing full-wing weight, and do not claim that this lemma provides the uniform Lipschitz premise.

### 125. lem:compact-interior-approximation

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:level-set-truncations`, `lem:local-l2-mollification`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:compact-interior-approximation`.

Context and hypotheses: A bounded nonempty open convex D in Euclidean d-space, d>=1, an actual weak pair (h,H), and a compact F contained in D with h=0 a.e. on D minus F. Compact support strictly inside D is essential.

- Use the exact zero-level gradient identity to prove H also vanishes a.e. outside F.
- Construct a cutoff equal to one on a neighborhood of F as 1 minus a finite product of 1 minus ball bumps; prove its full topological support lies inside D.
- Test with eta times an arbitrary ambient compact smooth function to prove the actual global weak identity of both zero extensions.
- Produce a uniform support buffer from a finite interior ball cover of F, then convolve with nonnegative normalized kernels whose supports fit inside this buffer.
- Prove ambient graph convergence on one fixed compact ball, nonnegativity of all approximants when h>=0 a.e., and weighted convergence by the upper weight bound.

### 126. lem:weighted-local-green

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:bounded-c1-chain`, `lem:compact-interior-approximation`, `lem:lipschitz-mollifier`.

Prerequisite packages: `basic-analysis`, `local-lipschitz-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:weighted-local-green`.

Context and hypotheses: A globally Lipschitz potential U on the bounded convex D, w=exp(-U), a measurable a.e. drift gradient b_U of norm at most K, an ambient smooth psi, and a compactly supported actual H1 test h.

- First prove finite upper and positive lower weight bounds from the Lipschitz bound on the bounded nonempty domain.
- Apply the elementary Lipschitz weak-derivative result to U. Use a tangent-affine C1 extension of exp(-q) outside an interval containing the range of U before applying the bounded-derivative graph chain rule.
- For each coordinate test the weak identity of w with h_j times partial_i psi, which is a smooth compact test.
- Sum and rearrange with the exact sign -Delta psi plus inner(b_U,gradient psi).
- Pass to compact actual tests using both-component convergence and bounded coefficients; no boundary integration formula is assumed.

### 127. lem:exponential-ball-barrier

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:weighted-local-green`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:exponential-ball-barrier`.

Context and hypotheses: d>=1, Lip(U)<=K, a in D, 0<r<R, closedBall(a,R) contained in D, delta>0. The smooth barrier is defined on all ambient Euclidean space.

- Use k=(d+K R+1)/(2r^2)>0 and compute each first and second coordinate derivative explicitly.
- On r<=norm(x-a)<=R bound the drift inner product by K R and obtain the strictly negative residual -2k delta exp(-k norm(x-a)^2).
- Retain a.e. qualification for the drift derivative and prove the pointwise sign of the smooth barrier inside and outside the radius-R ball.
- No curvature theorem or classical maximum principle is a prerequisite.

### 128. prop:positive-ball-propagation

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:compact-interior-approximation`, `lem:exponential-ball-barrier`, `lem:level-set-truncations`, `lem:weighted-local-green`, `lem:zero-gradient-constant`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:positive-ball-propagation`.

Context and hypotheses: An actual weak pair with a continuous nonnegative scalar representative on D, and a weak supersolution inequality for nonnegative ambient compact smooth tests only. The representative is at least delta on the smaller closed ball.

- Extend the inequality to nonnegative compact actual tests using the positive compact approximation theorem and Cauchy-Schwarz.
- Take h=(psi-u)_+ and verify it is an actual weak pair, zero on the inner ball and outside the outer ball; its support is compact inside D.
- Use the exact positive-part gradient formula to identify its energy with the difference of two weak pairings.
- Apply the local Green identity and the annular residual sign only where h>0, and use the supersolution inequality for the other term.
- From zero energy get an a.e. constant, use the inner ball to force it to zero, then use continuity to conclude u>=psi everywhere.

### 129. thm:continuous-weak-strong-minimum

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:positive-ball-propagation`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:continuous-weak-strong-minimum`.

Context and hypotheses: A bounded nonempty open convex domain, bounded Lipschitz potential, an actual weak supersolution, and a continuous scalar representative that is nonnegative a.e.

- Upgrade nonnegativity to every point using continuity and positive volume of nonempty open sets.
- The positive set is relatively open. At any relative closure point x, choose a positive point a within b of x and a radius-2b ball centered at a, contained in the domain via a radius-4b ball at x.
- Use continuity at a to provide the smaller positive closed ball and apply the explicit propagation lemma to x.
- Conclude that the positive set is relatively closed and apply connectedness; distinguish the identically zero alternative.
- The continuity premise remains necessary for this proof path and is not inferred from a.e. positivity or an essential value bound.

### 130. cor:ground-pointwise-bridge

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:bounded-gradient-representative`, `thm:continuous-weak-strong-minimum`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:ground-pointwise-bridge`.

Context and hypotheses: A nonzero actual weak pair, lambda>=0, nonnegative scalar class and the local eigenidentity for every compact smooth test. Supply either a continuous representative on D or an actual finite essential gradient bound.

- The nonnegative eigenvalue and scalar class make the local eigenidentity a weak supersolution inequality.
- Use gradient uniqueness to exclude a nonzero pair with zero scalar class, then rule out the zero alternative of the strong minimum theorem.
- Under a finite gradient bound invoke the constructed closure representative theorem; continuity gives nonnegativity at closure points.
- Use an interior positive value to prove the attained closure maximum is positive before dividing.
- Scale both weak components and preserve every test identity already supplied, including full Neumann or mixed tests. Do not apply this statement globally to a sign-changing first positive Neumann state.

### 131. cor:odd-eigenfunction-normalization

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:ground-pointwise-bridge`, `prop:bounded-gradient-representative`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:odd-eigenfunction-normalization`.

Context and hypotheses: The actual full Neumann identity on C=(-A,A) times a bounded nonempty open convex B, an even Lipschitz potential, nonzero a.e.-odd u, nonnegativity on the positive half, and a finite essential full-gradient bound.

- Construct the unique closure representative and use reflection preserving null sets to upgrade a.e. oddness to pointwise oddness.
- Restrict the actual graph and local compact-test identity to the positive half. Prove that half scalar class is nonzero using oddness and nullity of the middle hyperplane.
- Apply the pointwise ground-state bridge on the half, then use continuity for the weak closure signs and oddness for the zero middle trace.
- Prove the signed closure maximum equals the absolute maximum by reflection and is strictly positive before normalizing.
- Check that scaling preserves the full weak eigenidentity, the unchanged eigenvalue firstness predicate and a.e. eigenspace simplicity.
- This proves normalization of each eigenfunction under its gradient premise, not uniform bounds or convergence of normalizing maxima in a parameter family.

### 132. lem:hilbert-weak-subsequence

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `thm:compact-form-spectrum`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:hilbert-weak-subsequence`.

Context and hypotheses: A real Hilbert space with a countable orthonormal basis; application to the fixed-domain scalar/vector L2 direct sum with the gradient factor scaled by sqrt(h).

- Prove separability using finite rational basis combinations before applying the sequential weak-star compactness theorem.
- Use Riesz to transport a bounded vector sequence to one fixed dual ball and identify the subsequential functional limit as an inner product with a vector.
- Prove the norm lower bound by testing against the limit vector, treating zero separately, and prove weak-plus-norm convergence by the squared-distance identity.
- Obtain a countable basis for the application from the actual scalar spectrum and the finite Euclidean coordinate basis.

### 133. prop:inner-domain-resolvent

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:hilbert-weak-subsequence`, `lem:weak-gradient-weighted`, `lem:weak-test-functionals`, `prop:resolvent-order-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:inner-domain-resolvent`.

Context and hypotheses: Full Neumann actual graphs on bounded convex D_j contained in D; every compact subset of D is eventually contained in D_j. Fixed positive bounded weight w, h>0 and f in L2(D,w).

- Zero-extend value and gradient separately only as L2 functions, never as an asserted weak pair across the artificial boundary.
- Use self-testing to bound the fixed scalar/vector Hilbert norm and extract a weak subsequence.
- Pass compact interior gradient tests using eventual compact containment; divide compact test functions by w for the weighted weak pairings.
- Restrict every actual full-domain test pair to D_j and pass its resolvent identity. This is necessary to retain the full Neumann test quantifier.
- Use self-testing again to obtain norm convergence and hence strong convergence of both components.
- Apply the argument to every subsequence and use contradiction to conclude convergence of the whole sequence; nestedness is not assumed.

### 134. lem:weight-resolvent-bound

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:weak-gradient-weighted`, `prop:resolvent-order-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:weight-resolvent-bound`.

Context and hypotheses: A fixed full Neumann domain and equivalent weights with abs(w_prime/w-1)<=delta<1; h>0 and a common scalar datum.

- Subtract the variational equations in the primed form and retain the exact residual (w_prime-w)((f-u)e-h gradient u dot gradient e).
- Self-testing and weighted product Cauchy-Schwarz give the graph norm difference bound 2 delta/(1-delta) times the base L2 datum norm.
- Handle zero graph norm before division.
- Compare the two L2 norms to bound every primed resolvent power by sqrt((1+delta)/(1-delta)) in the base norm.

### 135. lem:uniform-euler-heat

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:spectral-heat-explicit`, `prop:resolvent-order-explicit`, `thm:compact-form-spectrum`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:uniform-euler-heat`.

Context and hypotheses: All actual compact forms with nonnegative eigenvalues, arbitrary multiplicities, N>=1 and t>0.

- Establish uniform convergence of (1+x/N)^(-N) to exp(-x) for every x>=0, not just for each fixed eigenvalue.
- For x<=R use q-q^2/2<=log(1+q)<=q; for x>=R use monotonicity and first choose R, then N.
- Include the zero eigenvalue and bound the nonempty scalar supremum by one.
- Apply Parseval for the common scalar error eta_N, which is independent of domain, weight and spectrum.

### 136. thm:actual-heat-stability

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:uniform-euler-heat`, `lem:weight-resolvent-bound`, `prop:inner-domain-resolvent`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:actual-heat-stability`.

Context and hypotheses: First the inner-domain hypotheses at fixed weight, then uniform relative weight convergence at a fixed domain; fixed positive time in both statements.

- View restriction-resolvent-zero-extension as a contraction on the fixed L2 space and prove its fixed powers converge by telescoping.
- Use restriction after zero extension being the identity only on the smaller-domain L2 space.
- Take the domain or weight limit with the Euler exponent N fixed, then let N tend to infinity using the uniform scalar bound.
- In the changing-weight case prove operator norm convergence in the base norm, using the uniform power bound and the converted primed Euler error.
- Do not assume eigenfunction stability, matching eigenbases, heat kernels or pointwise convergence.

### 137. lem:smooth-convex-potential

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:smooth-convex-potential`.

Context and hypotheses: A convex K-Lipschitz real potential on bounded nonempty open convex D; K>=0.

- Extend by continuity to the compact convex closure, and prove the convex Lipschitz global extension by explicit compact minimization.
- Keep this proof independent of the application-specific wing extension lemma to avoid a foundational import from the wing construction.
- Convolve with a nonnegative compact smooth probability kernel and justify every derivative locally with a compact dominator.
- Integrate convexity and the Lipschitz inequality to preserve both, and give the global K epsilon error, including K=0.
- Deduce the uniform relative exponential weight error exp(K epsilon)-1.

### 138. lem:smooth-convex-exhaustion

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:smooth-convex-potential`, `prop:inner-domain-resolvent`.

Prerequisite packages: `basic-analysis`, `convex-domain-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:smooth-convex-exhaustion`.

Context and hypotheses: Bounded nonempty open convex D in positive Euclidean dimension; inner radius r>0 and outer radius R after translation.

- Verify absorbency and all gauge hypotheses without a symmetry assumption; give both norm bounds and the exact strict sublevel identity.
- Use a_j=1/(8(j+1)), convolution radius r a_j, q_j=p_j+a_j norm(x)^2 and c_j=1-2a_j.
- Prove nonemptiness, convexity, compact closure contained in D, and eventual containment of every compact subset of D; no nestedness assertion is needed.
- Prove the supporting-gradient inequality and use q_j(0)<c_j to show the gradient is nonzero on the entire level.
- Identify closure and boundary exactly and apply the smooth implicit function theorem with nonzero scalar normal derivative and its explicit reciprocal inverse.

### 139. lem:inner-lipschitz-limit

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `prop:bounded-gradient-representative`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:inner-lipschitz-limit`.

Context and hypotheses: Actual inner-domain scalar representatives bounded by M and L-Lipschitz with common constants, and scalar zero-extension L2 convergence to a given class.

- At a fixed interior point use an eventually common interior ball; a pointwise discrepancy forces a positive lower bound on the L2 distance.
- Construct pointwise limits at all interior points and pass the two-point Lipschitz inequality.
- Use bounded dominated convergence to identify this limit with the given L2 class.
- Extend uniquely to the closure and prove uniqueness using positive volume of interior balls; take D_j=D for the fixed-domain version.
- Do not take a weak derivative of a zero extension across the changing boundary.

### 140. lem:convex-parabolic-comparison

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:smooth-convex-exhaustion`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:convex-parabolic-comparison`.

Context and hypotheses: A bounded regular sublevel of a smooth convex defining function, bounded continuous drift, and an explicitly supplied C1-in-time C2-in-space subsolution on a closed time strip.

- An interior radius-r ball and the supporting-gradient inequality imply inner(x-a,normal)>=r on the boundary.
- Use H_epsilon=H-epsilon(norm(x-a)^2+C(t-s)) with C=2d+2KR+1 to make both the parabolic residual and outward derivative strictly negative.
- At a compact boundary maximum, use the inward normal curve and its first derivative to contradict the outward sign.
- At an interior spatial maximum retain the nonnegative left time derivative at the terminal time, the zero gradient and nonpositive Laplacian.
- Exclude a maximum above the initial bound, then send epsilon to zero. No imported parabolic maximum principle is used.

### 141. lem:smooth-neumann-bernstein

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:convex-parabolic-comparison`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:smooth-neumann-bernstein`.

Context and hypotheses: An explicitly given smooth solution on all positive-time closed strips of a convex regular sublevel domain, smooth convex potential, Neumann condition and common absolute bound M.

- Write each coordinate derivative of the heat equation and each square-product identity to derive the two Bochner expressions with exact signs.
- Prove Hessian nonnegativity from the one-dimensional second difference of a smooth convex function.
- Differentiate the Neumann identity along a tangent level-set curve and differentiate the normalized defining-function gradient to prove the boundary sign.
- Use H=(time-s) norm(gradient v)^2+v^2/2 on s<=time<=t, apply the direct comparison lemma, then send s down to zero.
- Do not assert existence of the smooth solution; no time-zero compatibility is needed for this conditional calculus lemma.

### 142. cor:gradient-smooth-reduction

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: conditional_reduction_with_premise_constructed_in_later_step; not_typechecked.

Dependencies: `cor:eigenfunction-essential-bound`, `cor:heat-order-explicit`, `lem:inner-lipschitz-limit`, `lem:lipschitz-mollifier`, `lem:smooth-convex-exhaustion`, `lem:smooth-convex-potential`, `lem:smooth-neumann-bernstein`, `lem:spectral-heat-explicit`, `lem:weak-gradient-unique`, `lem:zero-gradient-constant`, `thm:actual-heat-stability`.

Prerequisite packages: `basic-analysis`, `smooth-neumann-realization`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:gradient-smooth-reduction`.

Context and hypotheses: Full Neumann heat on a bounded convex domain with convex Lipschitz potential; the finite C4 smooth-domain premise is constructed separately in thm:actual-neumann-finite-smooth-realization and instantiated in cor:actual-neumann-gradient-discharge.

- Use the finite C4 premise exactly; its actual construction is thm:actual-neumann-finite-smooth-realization, never an axiom.
- For each fixed smooth potential approximate the domain from inside, use a.e. heat contraction plus continuity to get the same value bound, and apply smooth Bernstein.
- Pass the sharp Lipschitz constant through the proved domain heat limit, then through the proved weight heat limit, in this order.
- Use the elementary Lipschitz weak-derivative lemma and uniqueness to obtain the actual essential gradient bound.
- For actual eigenfunctions first use the already-proved essential value bound, then the actual semigroup identity, then choose t=1/(2 lambda). Keep the lambda=0 constant case separate.
- No mixed-boundary gradient bound, zero-time C-strong continuity, boundary derivative estimate or stochastic identification is concluded.

### 143. lem:dirichlet-graph-explicit

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:compact-interior-approximation`, `lem:level-set-truncations`, `prop:weak-gradient-hilbert`, `thm:convex-compact-inclusion`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:dirichlet-graph-explicit`.

Context and hypotheses: Unweighted actual graph on bounded nonempty open convex D in dimension d>=1; V0(D) is the graph-norm closure of compact ambient smooth test pairs.

- Define one fixed closed linear subspace V0(D); do not replace the original full Neumann form with this subspace.
- Use compact interior graph approximation to include compactly supported actual pairs.
- Use graph continuity of positive and negative parts and closedness to prove truncation and absolute-value stability.
- Restrict the compact full graph inclusion to V0(D).
- For a containing box (-R,R)^d integrate a compact test from the zero endpoint in one coordinate, apply Cauchy-Schwarz and Fubini, and pass the resulting 4R^2 bound to the graph closure.
- Handle d=1 without an extra spatial integral, and use positive domain volume to exclude nonzero constants.

### 144. lem:continuous-zero-dirichlet

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-graph-explicit`, `lem:level-set-truncations`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:continuous-zero-dirichlet`.

Context and hypotheses: An actual weak pair with a continuous closure representative equal to zero on the entire frontier.

- Use h_delta=(h-delta)_+-(-h-delta)_+ with gradient indicator(abs(h)>delta) H.
- The closed closure-level set abs(h)>=delta is compact and disjoint from the frontier, hence contained in the open domain.
- Apply compact-pair membership even if the level set is empty.
- The scalar error is bounded by delta; dominated convergence and zero-level gradient vanishing give convergence of the gradient.
- Conclude V0 membership by closedness. Do not assert an unproved general boundary trace equivalence.

### 145. prop:dirichlet-first-explicit

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-graph-explicit`, `lem:level-set-truncations`, `prop:neumann-resolvent`, `thm:compact-form-spectrum`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:dirichlet-first-explicit`.

Context and hypotheses: The unweighted actual compact-test closure V0(D), with compact inclusion and the proved coercive bound.

- Instantiate the existing constructed resolvent and compact spectrum on this closed subspace containing all compact tests.
- Use the containing-box inequality for strict positivity and an actual nonzero smooth bump for a finite upper bound.
- Take the absolute value of a minimizer using proved closure stability and exact gradient energy preservation.
- Vary in every V0 direction to obtain the weak eigenidentity; this is a Dirichlet identity, not the unrestricted Neumann identity.
- Prove the nonnegative state has a strictly positive integral before dividing by its mean in later steps. No pointwise regularity of this state is used.

### 146. lem:plane-wave-green

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-graph-explicit`, `lem:smooth-weak-gradient`, `lem:weighted-local-green`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:plane-wave-green`.

Context and hypotheses: Real cosine and sine waves of a fixed Euclidean frequency xi, and an arbitrary actual compact-test closure element h.

- Compute all coordinate derivatives, the Laplacian and boundedness needed for actual graph membership.
- Prove the Green pairing first for compact tests and pass to all V0 tests in both graph components.
- Retain the sum Q(c,c)+Q(s,s)=0; neither summand is individually assumed zero.
- Do not claim a plane wave satisfies the Neumann boundary condition.

### 147. lem:finite-plane-wave-independence

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:finite-plane-wave-independence`.

Context and hypotheses: A finite family of pairwise distinct real Euclidean frequencies and a nonempty open domain; complex scalars only for the elementary exponential calculation.

- Choose a direction avoiding the finite union of proper frequency-difference hyperplanes, using their nullity and a positive-volume ball.
- Restrict a putative relation to a line interval inside D and absorb the fixed-point exponential into each coefficient.
- For each selected frequency apply successively derivative minus i times each other frequency projection; prove by finite induction the resulting product multiplier.
- Use nonzero distinct-frequency factors and nonvanishing of the exponential to annihilate every coefficient, including the one-element and empty-family cases.
- Upgrade an a.e. zero continuous finite sum to pointwise zero by positive-volume balls.
- Use real pairs of real weak functions for the spectral argument; a new complex Sobolev theory is unnecessary.

### 148. thm:first-neumann-strict-dirichlet

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:finite-plane-wave-independence`, `lem:plane-wave-green`, `prop:dirichlet-first-explicit`, `thm:compact-form-spectrum`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:first-neumann-strict-dirichlet`.

Context and hypotheses: Unweighted actual full Neumann and Dirichlet compact-form spectra on bounded nonempty open convex D in dimension d>=2.

- Assume lambda_N>=lambda_D and use the actual energy series on mean-zero pairs to prove Q>=0 and identify its zero set with the finite lambda_D Neumann eigenspace.
- Use the nonnegative Dirichlet ground state with positive mean to subtract the means of cosine and sine waves.
- Apply the Dirichlet Green identities for zero cross terms, and use the sum of the two quadratic forms to conclude that each mean-zero remainder belongs to that finite eigenspace.
- Choose 2q+1 explicit distinct frequencies sqrt(lambda_D)*(e1+j e2)/sqrt(1+j^2) for the q-dimensional space spanned by the Dirichlet state and the eigenspace.
- Contradict real independence of the wave pairs in a 2q-dimensional real product. The dimension-two hypothesis is essential for arbitrarily many equal-length frequencies.
- Do not use boundary differentiability, heat regularity, unique continuation or a library Dirichlet-Neumann comparison theorem.

### 149. lem:representatives

Proposed location: `HotSpots/Foundations/EigenfunctionBoundary.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:representatives`.

Context and hypotheses: A nonempty bounded open domain in positive Euclidean dimension and continuous closure representatives.

- Prove nonempty compact closure and frontier; a bounded interior ray gives a frontier point.
- Identify attained maxima with the exact sSup of the image sets.
- Upgrade a.e. equality to equality on the entire closure using a positive-volume open intersection.
- Supply the exact ratio-set witnesses without silently assuming frontier-maximum positivity.
- Use this elementary bridge before the later positive-denominator theorem in the same proposed boundary file.

### 150. thm:first-frontier-signs

Proposed location: `HotSpots/Foundations/EigenfunctionBoundary.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:continuous-zero-dirichlet`, `lem:level-set-truncations`, `lem:representatives`, `lem:weak-eigen-identities`, `prop:weak-eigen-bridge`, `thm:first-neumann-strict-dirichlet`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:first-frontier-signs`.

Context and hypotheses: Any actual first positive Neumann eigenfunction in dimension d>=2 with the closure continuity already required by the Showcase ratio witness; multiplicity unrestricted.

- Use the full constant test for mean zero and prove both sign parts are nonzero from the positive squared norm.
- If the signed frontier maximum were nonpositive, the continuous positive part would have zero boundary values and therefore belong to V0(D).
- Test the full Neumann equation against that positive part and use the exact truncation identity to obtain its Rayleigh quotient lambda_N.
- Contradict the strict Dirichlet comparison; repeat for -u and use frontier inclusion for the closure maximum.
- Use the supplied closure continuity, not an unproved heat theorem or an essential-bound-to-continuity inference.

### 151. lem:interval-first-cosine

Proposed location: `HotSpots/Core/IntervalSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:interval-regularity`, `prop:interval-spectral-realization`, `thm:compact-form-spectrum`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:interval-first-cosine`.

Context and hypotheses: Unweighted interval (a,b) with L=b-a>0, actual weak Neumann spectrum and all actual H1 tests.

- Translate the test identities to (0,L) explicitly and apply the constructed weak-to-C2 interval regularity theorem.
- Verify cos(pi*(x-a)/L) satisfies the classical equation and both endpoint derivative conditions, then use the converse for all weak tests.
- Bound the actual first eigenvalue above by pi^2/L^2. For a first state use constant energy of the difference from C*cos(sqrt(lambda)*(x-a)) to prove its formula.
- Use the right Neumann endpoint and sine positivity on (0,pi) to force sqrt(lambda)*L=pi.
- Prove both signed maxima equal abs(C)>0, and derive the actual interval variance inequality by mean subtraction and the spectral gap.

### 152. lem:cube-variance-explicit

Proposed location: `HotSpots/Foundations/EigenfunctionBoundary.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:interval-first-cosine`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:cube-variance-explicit`.

Context and hypotheses: The unit Euclidean cube in dimension d>=1, of volume one, and its actual weak graph.

- Prove the inequality first for ambient smooth restrictions by induction in dimension.
- Integrate out the last coordinate, expand the square and explicitly cancel the zero conditional-mean cross term.
- Use the interval gap for the fiber variance, the induction hypothesis for the averaged function and Cauchy-Schwarz for each averaged derivative.
- Justify differentiation under the finite coordinate integral on a compact neighborhood.
- Pass both scalar mean-zero norms and gradient norms through actual smooth graph density. No product Sobolev space identification is assumed.

### 153. lem:isometry

Proposed location: `HotSpots/Foundations/EigenfunctionBoundary.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:isometry`.

Context and hypotheses: A surjective linear isometry of finite-dimensional real Euclidean spaces, with Euclidean volume and the sum inner product on a product.

- Use determinant absolute value one and linear change of variables to preserve restricted integrals and both L2 components.
- Transport every ambient compact smooth test and every constant direction, then prove the converse with the inverse isometry.
- Transport every actual Neumann test pair and all competing positive eigenpairs, keeping firstness and a.e. simplicity exact.
- Transport closure and frontier value sets to preserve the signed ratio.
- Place this elementary bridge before its boundary/cube applications in EigenfunctionBoundary; it needs no later assembly theorem.

### 154. prop:cube-ratio-one

Proposed location: `HotSpots/Foundations/EigenfunctionBoundary.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:cube-variance-explicit`, `lem:isometry`, `lem:smooth-weak-gradient`, `prop:weak-eigen-bridge`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:cube-ratio-one`.

Context and hypotheses: For each d>=1, the unit cube in the exact EuclideanSpace model and u(x)=cos(pi*x_1); the mathematical first coordinate becomes index 0 of Fin d.

- Verify nonempty open bounded convex geometry, actual graph membership and nonzero squared integral.
- Prove the weak eigenidentity by coordinate integration for ambient smooth tests, then use full graph density to admit every actual H1 test.
- For every competing positive eigenpair use its zero mean, self-testing and the cube variance inequality to prove lambda>=pi^2.
- Show that the closure and frontier each attain value one and that no value exceeds one; retain signed maxima.
- Transport product-coordinate calculations along the exact Euclidean isometry and supply all original ratio-set witnesses.
- Do not impose simplicity; it is not required by the existing all-eigenspaces ratio set.

### 155. cor:ratio-basics-discharge

Proposed location: `HotSpots/Foundations/EigenfunctionBoundary.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:interval-first-cosine`, `lem:isometry`, `lem:representatives`, `prop:cube-ratio-one`, `prop:weak-eigen-bridge`, `thm:first-frontier-signs`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:ratio-basics-discharge`.

Context and hypotheses: Every positive dimension and every witness of the unchanged Showcase convexHotSpotsRatios predicate.

- Use frontier signs for d>=2 with the witness closure continuity.
- For d=1 identify the bounded nonempty open convex real set as (inf I,sup I), prove its endpoints finite and strictly ordered, and use the interval first-state formula.
- Use compact attained maxima and the strictly positive denominator to prove every signed ratio is a finite real number at least one.
- Use the explicit cube to prove 1 belongs to every positive-dimensional ratio set.
- Do not infer a lower bound on the real sSup without boundedness above. The external upper estimate remains a separate obligation.
- This discharges the mathematical ratio-basics input with no heat prerequisite and no multiplicity restriction.

### 156. lem:dirichlet-order-ideal

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-graph-explicit`, `lem:level-set-truncations`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:dirichlet-order-ideal`.

Context and hypotheses: Unweighted actual graph on bounded nonempty open convex D; V0 is the compact-test graph closure. Inequalities are almost everywhere.

- Approximate g in V0 by positive parts of ambient compact smooth pairs, using graph continuity of truncations.
- For 0<=h<=g, prove min(h,g_j) is an actual pair vanishing off the compact interior support of g_j and hence belongs to V0.
- Use min(h,g_j)=(h+g_j-abs(h-g_j))/2 and graph continuity of absolute values to pass to h; identify equal scalar pairs by gradient uniqueness.
- Deduce membership of (f-z)_+ when f_+ belongs to V0 and z is nonnegative in V0. No arbitrary Neumann zero extension is assumed.

### 157. prop:dirichlet-poisson-inverse

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-graph-explicit`, `lem:level-set-truncations`, `prop:dirichlet-first-explicit`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:dirichlet-poisson-inverse`.

Context and hypotheses: Actual unweighted V0(D), first Dirichlet eigenvalue lambda_D>0, arbitrary f in real L2(D).

- Prove that energy is a positive definite complete inner product on V0, with both norm-comparison inequalities to the existing graph norm.
- Bound the functional integral(f*h) in energy norm and use the existing Riesz theorem to construct K_D f with the exact identity for every V0 test.
- Self-test and the Rayleigh bound give energy norm <=norm(f)/sqrt(lambda_D) and scalar norm <=norm(f)/lambda_D; include zero-vector cases.
- Prove uniqueness by energy testing, then derive linearity from uniqueness.
- Use the actual negative part as test to prove positivity, and positivity of differences to prove order preservation. Do not postulate a classical solution operator.

### 158. prop:subcritical-dirichlet-solution

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:level-set-truncations`, `prop:dirichlet-poisson-inverse`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:subcritical-dirichlet-solution`.

Context and hypotheses: For each fixed actual D and 0<=mu<lambda_D(D), use the affine graph space 1+V0(D).

- Construct the complete inner product a_mu=energy-mu*L2 from (1-mu/lambda_D)*energy<=a_mu<=energy, with its strictly positive coefficient.
- Apply Riesz to h maps to mu*integral(h) to construct the unique z in V0 and u=1+z satisfying the exact equation.
- Use z_- as test to prove u>=1. Derive z=mu*K_D u by uniqueness of the actual inverse.
- Define iterates from the constant one, prove nonnegativity and monotonicity, and prove the geometric L2 error bound by induction.
- Treat mu=0 and the zeroth power explicitly; the proof needs L2 convergence only, not uniform convergence or elliptic regularity.
- For mu<=nu<lambda_D test the difference equation against its negative part to prove parameter monotonicity.

### 159. prop:neumann-dirichlet-majorant

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:continuous-zero-dirichlet`, `lem:dirichlet-order-ideal`, `prop:subcritical-dirichlet-solution`, `prop:weak-eigen-bridge`, `thm:first-frontier-signs`, `thm:first-neumann-strict-dirichlet`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:neumann-dirichlet-majorant`.

Context and hypotheses: d>=2; arbitrary actual first positive Neumann witness psi with the closure continuity required by Showcase, with unrestricted multiplicity.

- Obtain B=max_frontier psi>0 and mu<lambda_D from the preceding actual ratio-basics proofs.
- Use continuous zero frontier values of (psi/B-1)_+ to put that pair in V0.
- The actual subcritical solution is 1+z with z>=0; use the order ideal to admit (psi/B-1-z)_+ as a test in both equations.
- Subtract the full Neumann and Dirichlet identities and use exact sign-part gradients to force the test to vanish by the strict Dirichlet gap.
- Transfer any almost-everywhere upper bound to all interior points by positive-volume balls and then to the closure by continuity. Preserve signed maxima and division by positive B.

### 160. lem:volume-inertia-bound

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:smooth-weak-gradient`, `thm:compact-form-spectrum`.

Prerequisite packages: `basic-analysis`, `polar-measure`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:volume-inertia-bound`.

Context and hypotheses: d>=1; V=volume(D)>0 finite; R>0 is the equal-volume radius. mu_N is the first positive eigenvalue of the actual full Neumann form.

- Justify positive finite V and unit-ball volume, and construct the positive radius R with V=omega_d*R^d.
- Define the centroid by coordinate integrals. The affine coordinate tests are actual weak pairs of mean zero and gradients e_i.
- Apply the actual spectral Rayleigh inequality to each coordinate, including the zero-class case, and sum to get mu_N*inertia<=d*V.
- Compare D with the ball centered at the centroid. Their two set differences have equal finite volume; radius squared is respectively >=R^2 and <=R^2 there.
- Use actual Euclidean polar measure, with sphere mass d*omega_d, to evaluate the ball inertia as d*V*R^2/(d+2). Remove the null origin and justify integrability.
- Combine the two inequalities and divide only by positive quantities to conclude mu_N*R^2<=d+2. No sharp Neumann-ball theorem is imported.

### 161. lem:ball-dirichlet-coercivity

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-graph-explicit`, `prop:dirichlet-first-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:ball-dirichlet-coercivity`.

Context and hypotheses: Actual compact-test Dirichlet space on B(0,R), R>0, d>=1.

- For compact smooth tests prove 2*integral(h*x dot grad(h))=-d*integral(h^2) by coordinate integration by parts.
- Expand the square of grad(h)+alpha*x*h and use radius<=R; optimize at alpha=d/(2*R^2).
- Pass the two squared norms through graph convergence to every V0 pair, then take the attained Rayleigh minimum.
- For d>=6 use d^2-4*d-8=(d-6)*(d+2)+4>0 to obtain the strict comparison with (d+2)/R^2.

### 162. lem:ball-exponential-majorant

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:ball-dirichlet-coercivity`, `lem:continuous-zero-dirichlet`, `lem:smooth-weak-gradient`, `prop:subcritical-dirichlet-solution`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:ball-exponential-majorant`.

Context and hypotheses: d>=6, R>0, 0<=mu*R^2<=d+2; a_d=(d-sqrt(d^2-4*d-8))/4.

- Check the discriminant is positive and less than d^2, so a_d>0; verify 2*a_d*d-4*a_d^2=d+2.
- Use the elementary ball Dirichlet bound to construct the actual subcritical solution at mu.
- Construct the ambient smooth exponential of the quadratic radius. Its restriction is an actual pair and v-1 has continuous zero boundary values, hence belongs to V0.
- Compute every coordinate derivative and the residual (-Delta-mu)v; radius<=R and the parameter inequality make it nonnegative.
- Extend compact integration by parts to all V0 tests by graph convergence, using L2 bounds for the smooth gradient and residual.
- Test the difference from the actual solution with its positive part and use a_mu coercivity to prove u<=v<=exp(a_d) almost everywhere. No classical regularity of u is assumed.

### 163. lem:ball-poisson-polynomials

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:continuous-zero-dirichlet`, `lem:smooth-weak-gradient`, `prop:dirichlet-poisson-inverse`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:ball-poisson-polynomials`.

Context and hypotheses: Actual inverse on B(0,R), d>=1,R>0, and a finite real polynomial in the squared Euclidean radius.

- Write the explicit finite inverse polynomial with denominator (2*k+2)*(d+2*k), proving every denominator is positive.
- Prove the Laplacian identity by differentiating (sum x_i^2)^(k+1), including the origin and the case k=0.
- The polynomial vanishes on the frontier; use the continuous-zero-boundary lemma and graph extension of compact Green testing to identify it with the actual inverse.
- For nonnegative input, prove the radial derivative equals -r^(1-d)*integral_0^r(t^(d-1)*G(t)); use FTC away from zero and continuity at zero for radial monotonicity.
- Induct from the constant one to supply polynomial, nonnegative, radially nonincreasing representatives for every ball iterate used in premise (P).

### 164. lem:tail-order-l2-limit

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:tail-order-l2-limit`.

Context and hypotheses: Two finite measure spaces, real measurable L2 functions; f preceq g means comparison of strict superlevel measures for every real threshold.

- For fixed alpha and epsilon>0 write both error-set inclusions explicitly, shifting thresholds from alpha+2*epsilon to alpha+epsilon to alpha.
- Bound each error measure by squared L2 error divided by epsilon^2; convert ENNReal to real only after finite bounds are available.
- First pass the index limit, then epsilon=1/k with positive integers and measure continuity from below. No uniform convergence or convergence of level-set boundaries is assumed.
- For a common affine map with positive slope rescale the real threshold. Handle zero slope separately using equality of total masses.
- Use all real thresholds so constants, affine shifts and the threshold zero are covered without an implicit extension.

### 165. lem:upper-barrier-asymptotic

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:upper-barrier-asymptotic`.

Context and hypotheses: Natural dimensions d>=6; the explicit scalar exponent a_d and the number exp(1/2).

- Rationalize with the positive denominator to obtain (d+2)/(d+sqrt(d^2-4*d-8)).
- Use d>0 and the nonnegative square-root product identity to divide by d and obtain (1+2/d)/(1+sqrt(1-4/d-8/d^2)).
- Apply elementary limits and square-root continuity to the numerator and denominator, whose limiting denominator is two.
- Use exponential continuity; identify exp(1/2) with sqrt(exp(1)) by positivity and its squared value.
- Only dimensions d>=6 enter; arbitrary initial values do not affect convergence atTop.

### 166. cor:upper-talenti-reduction

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: conditional_on_larger_interface; not_typechecked.

Dependencies: `cor:ratio-basics-discharge`, `lem:ball-dirichlet-coercivity`, `lem:ball-exponential-majorant`, `lem:ball-poisson-polynomials`, `lem:tail-order-l2-limit`, `lem:upper-barrier-asymptotic`, `lem:volume-inertia-bound`, `prop:dirichlet-poisson-inverse`, `prop:neumann-dirichlet-majorant`, `prop:subcritical-dirichlet-solution`, `prop:weak-eigen-bridge`.

Prerequisite packages: `basic-analysis`, `poisson-tail-comparison`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:upper-talenti-reduction`.

Context and hypotheses: d>=6; exact Showcase ratios with arbitrary multiplicities. This corollary explicitly assumes the unproved Poisson comparison (P).

- Keep (P) visible: it compares the actual Poisson inverses for nonnegative L2 input on D and a nonnegative radially nonincreasing polynomial input on the equal-volume ball at every real threshold.
- Use the source/form firstness bridge and the strict same-domain Dirichlet gap; use the volume bound and elementary ball gap to prove the parameter is subcritical on both domains.
- Induct on the actual iterations from the constant one, applying (P) only after the ball-polynomial lemma supplies all its hypotheses, and then applying the common affine map.
- Pass both L2 limits using the proved tail-order lemma; combine with the explicit ball supersolution and the continuous signed Neumann majorant.
- Bound every element of the original ratio set, and use the cube member for nonemptiness before either real-sSup inequality.
- For the conditional final implication, intersect d>=6 with both the lower-witness and scalar-upper tails. Simplicity is needed only by the lower main conjunct, not the ratio set.
- Do not claim any bound in dimensions two through five, a proof of the broader original upper input, or a complete main theorem. Premise (P) is neither an existing Mathlib fact nor an allowed new axiom.
- The later cor:upper-gaussian-discharge supplies the needed upper conclusion independently. This conditional alternative and its premise are optional; do not make completion of the main theorem wait on them.

### 167. lem:dirichlet-heat-order

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-graph-explicit`, `lem:dirichlet-order-ideal`, `lem:spectral-heat-explicit`, `prop:dirichlet-first-explicit`, `thm:compact-form-spectrum`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:dirichlet-heat-order`.

Context and hypotheses: The unweighted actual compact-test closure V0(D), its previously constructed positive Dirichlet spectrum, and real L2(D).

- Instantiate the existing actual compact spectrum and spectral heat construction on V0, preserving its entire L2 eigenbasis.
- Construct the positive-time resolvent by Riesz in L2+s*energy; use the actual negative part to prove positivity.
- Admit (u-1)_+ through the proved order ideal, since it lies between zero and u_+. Test the equation to prove preservation of [0,1].
- Use linearity and finite-measure constants for order preservation and all symmetric essential bounds.
- Pass finite Euler resolvent powers to the actual spectral heat operator in L2 and pass order through the Lipschitz truncations.
- Use lambda_j>=lambda_D>0 for the exponential L2 norm bound; never claim the constant one lies in V0 or that H_t1=1.

### 168. lem:spectral-heat-time-derivative

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:spectral-heat-explicit`, `thm:compact-form-spectrum`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:spectral-heat-time-derivative`.

Context and hypotheses: Any already constructed compact form with nonnegative spectrum and its actual L2 heat operator; f is arbitrary in L2, t>0.

- Construct the derivative series with coefficient lambda_j*exp(-lambda_j*t) and its bound 1/(e*t).
- For difference quotients near t0 use the scalar mean value theorem and a uniform time lower bound t0/2.
- Bound squared coefficient errors by a constant times the summable coefficients of f; finite-head/tail estimates prove L2 derivative convergence.
- Use the same method for continuity of the derivative series on positive times.
- Identify its scalar product with each actual form test through the energy coefficient formula, obtaining the exact weak heat equation. This provides no spatial classical regularity.

### 169. lem:positive-part-square-derivative

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:positive-part-square-derivative`.

Context and hypotheses: Real L2 on a measure space and a path differentiable in L2 at the time in question.

- Prove the scalar function (r_+)^2 is differentiable including at zero and has derivative 2*r_+ with Lipschitz constant two.
- Integrate its scalar segment derivative to bound the Taylor remainder by the squared increment.
- Integrate that bound over space, justifying all products by L2 Cauchy-Schwarz.
- Along the L2 path divide the remainder by abs(time increment) and bound it by abs(increment)*norm(difference quotient)^2.
- Obtain derivative 2*inner(q_+,q prime) and norm continuity. Do not differentiate a moving spatial superlevel set.

### 170. lem:gaussian-domain-integral

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:isometry`, `lem:smooth-weak-gradient`.

Prerequisite packages: `basic-analysis`, `gaussian-calculus`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:gaussian-domain-integral`.

Context and hypotheses: d>=1, bounded nonempty open convex D, G_t(z)=(4*pi*t)^(-d/2)*exp(-norm(z)^2/(4*t)), t>0.

- Use orthonormal coordinates and the existing one-dimensional Gaussian integral with positive coefficient to prove total mass one and the exact tilted integral for theta>=0.
- Identify coordinate product volume with actual Euclidean volume, as in the existing source bridge; use finite product integration with all finiteness conditions.
- Compute the time derivative and every second coordinate derivative of the explicit kernel and verify time derivative equals the Laplacian.
- On compact positive-time/space parameter sets and y in closure(D), give a finite common bound for each kernel derivative; it is integrable under finite restricted volume.
- Differentiate under that bound to prove spatial regularity across the frontier, the classical heat equation and 0<=v<=1 for v(t,x)=integral_D G_t(x-y).
- Use uniform continuity of the time derivative on closure(D) to prove the restricted L2 derivative, and the smooth weak-gradient lemma to give actual graph membership.
- For each interior ball use G_t=2^(d/2)*G_(2t)*exp(-norm(z)^2/(8*t)) to bound its missing mass. Dominated convergence proves v(t) tends to one in L2(D), with no boundary value at time zero.

### 171. prop:dirichlet-gaussian-domination

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-heat-order`, `lem:dirichlet-order-ideal`, `lem:gaussian-domain-integral`, `lem:positive-part-square-derivative`, `lem:spectral-heat-time-derivative`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:dirichlet-gaussian-domination`.

Context and hypotheses: Compare the actual Dirichlet heat output H_t1 to the explicit Gaussian integral v(t) on the same bounded convex D.

- The pair q=H_t1-v(t) is an actual full-graph pair and q_+<= (H_t1)_+ because v>=0; the order ideal therefore admits q_+ into V0.
- Use the strong L2 time derivatives for both terms, the exact spectral weak heat equation and compact Green testing for v extended to all V0 tests.
- Apply the positive-part square derivative at each fixed time to get derivative norm(q_+)^2=-2*energy(q_+)<=0.
- Apply scalar monotonicity on [s,t] with s>0, then send s to zero using strong continuity and the Gaussian initial L2 limit.
- Conclude the almost-everywhere domination for each t>0. No boundary trace of the heat output, domain heat kernel or stochastic identification may be assumed.

### 172. lem:gaussian-volume-concentration

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:gaussian-domain-integral`, `prop:dirichlet-gaussian-domination`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:gaussian-volume-concentration`.

Context and hypotheses: Equal-volume radius R>0, dimension d>=1 and a fixed real c>1; T=c*R^2/(2*d).

- At each center x compare the kernel integral on D to its integral on B(x,R) using equality of the two set-difference volumes and radial monotonicity of the explicit Gaussian.
- Use only a direct comparison of an explicit integrand; do not import Talenti or a Poisson rearrangement theorem.
- Bound the Gaussian mass in radius R by exp(theta*R^2)*(1+4*theta*T)^(-d/2), using the proved tilted integral.
- Choose theta=(c-1)/(4*T)>0, and compute the exact exponent -d*(log(c)-1+1/c)/2.
- Prove kappa(c)>0 by its scalar derivative on (1,c); conclude delta_d is strictly between zero and one and combine with the actual Gaussian domination.

### 173. lem:dirichlet-heat-block-bound

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-heat-order`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:dirichlet-heat-block-bound`.

Context and hypotheses: Actual Dirichlet heat, T>0, 0<=delta<1 and H_T1<=delta almost everywhere.

- Induct using positivity and the semigroup law to prove H_(n*T)1<=delta^n for every natural n.
- Apply H_s for 0<=s<=T and use H_s1<=1 to cover every time block.
- Treat n=0 with the usual zeroth power even if delta=0. Constants are L2 inputs, not claimed form-domain elements.
- Use deterministic operator composition only; no probabilistic Markov or stopping-time theorem is a prerequisite.

### 174. prop:dirichlet-heat-resolvent-integral

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-heat-order`, `prop:subcritical-dirichlet-solution`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:dirichlet-heat-resolvent-integral`.

Context and hypotheses: 0<=mu<lambda_D(D), actual u_mu=1+z, and the finite L2-valued integral I_L over [0,L].

- Justify Bochner integrability from strong continuity and the finite-interval norm bound. Pairings with fixed L2 vectors commute by continuous linearity.
- Test the subcritical equation against each actual Dirichlet eigenvector to obtain z_j=mu*b_j/(lambda_j-mu), where b_j=inner(1,e_j).
- Compute each coefficient of the finite heat integral by the scalar exponential antiderivative.
- Use the positive spectral gap lambda_D-mu and Parseval to obtain the explicit exponentially vanishing L2 error; include mu=0.
- Use finite-time Hilbert integrals and their L2 limit only; do not assume a jointly measurable family of chosen pointwise heat representatives.

### 175. prop:subcritical-bound-from-heat

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-heat-block-bound`, `prop:dirichlet-heat-resolvent-integral`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:subcritical-bound-from-heat`.

Context and hypotheses: 0<=mu<lambda_D, T>0, 0<=delta<1, H_T1<=delta and delta*exp(mu*T)<1.

- Handle mu=0 directly from uniqueness of the boundary-one solution.
- For mu>0 pair the finite heat integral up to N*T with any nonnegative L2 test, then integrate the scalar time-block estimates.
- Evaluate the time integral and bound the finite geometric sum with ratio delta*exp(mu*T)<1.
- Turn all nonnegative-test inequalities into actual almost-everywhere bounds by testing with the positive or negative part of the L2 difference from a constant.
- Pass those order bounds through the proved L2 limit to z and derive M=exp(mu*T)*(1-delta)/(1-delta*exp(mu*T)).
- For E>=exp(mu*T) and delta*E<1 use positive-denominator comparisons to deduce the simpler bound E/(1-delta*E). Do not interchange unconstructed pointwise infinite-time integrals.

### 176. thm:convex-upper-gaussian

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:ratio-basics-discharge`, `lem:gaussian-volume-concentration`, `lem:volume-inertia-bound`, `prop:neumann-dirichlet-majorant`, `prop:subcritical-bound-from-heat`, `prop:weak-eigen-bridge`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:convex-upper-gaussian`.

Context and hypotheses: Fix c>1. All dimensions d>=2 with delta_d(c)*E_d(c)<1; every original continuous first Neumann ratio witness, of any multiplicity.

- Use the exact source/form firstness equivalence and signed majorant to obtain mu=mu_N(D), B>0 and mu<lambda_D(D).
- Choose the equal-volume radius and T=c*R^2/(2*d); the proved volume Rayleigh bound gives exp(mu*T)<=E_d.
- Combine the actual one-time Gaussian estimate with the finite heat-integral bound to bound the actual subcritical solution.
- Transfer the bound to the signed closure/frontier ratio using its supplied continuity. The bound must depend only on c,d and cover every original ratio witness.
- Use the cube member and the established uniform bound before invoking real-sSup order laws.
- Give a common threshold via E_d<=exp(3*c/2) and a natural N>=2 satisfying N*kappa(c)>3*c/2+log(2); then delta_d*E_d<1/2.
- This theorem uses no smooth Neumann heat realization, Poisson comparison, sharp ball eigenvalue, general domain heat kernel or stochastic construction.

### 177. cor:upper-gaussian-discharge

Proposed location: `HotSpots/External/HotSpotsUpperBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:ratio-basics-discharge`, `thm:convex-upper-gaussian`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:upper-gaussian-discharge`.

Context and hypotheses: The unchanged C_cvx natural-dimension sequence and original ratio sets, with the fully proved Gaussian upper route.

- For fixed c>1 prove E_d tends to exp(c/2), delta_d tends to zero geometrically, and B_d(c) tends to exp(c/2) on its positive-denominator tail.
- For eta>0 set L=sqrt(exp(1))=exp(1/2) and c=1+2*log(1+eta/(2*L)); verify c>1 and exp(c/2)=L+eta/2.
- Intersect the scalar convergence and dimension-bound tails to obtain C_cvx(d)<L+eta. The c=2 case gives a fixed tail of bounded ratio sets.
- The upper conclusion is independent of the lower construction. Only the final implication to equality assumes the existing first main conjunct.
- In that implication, admit every constructed simple witness into the original all-multiplicities set and intersect with the boundedness tail before lower real-sSup comparison.
- Do not claim bounds in every small dimension or a proof of the first main conjunct. The unproved Poisson premise (P) is not a dependency of this route.

### 178. lem:local-weak-difference-quotients

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:hilbert-weak-subsequence`, `lem:interval-ac`, `lem:weak-gradient-unique`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:local-weak-difference-quotients`.

- Use finite arrays of distributional L2 coordinate derivatives with closed test identities; prove completeness and uniqueness.
- Prove the difference bounds by AC slices and Jensen, and the converse by Hilbert weak subsequences and translated compact tests.
- Admit half-box tests meeting the physical flat boundary; prove their pushforward and zero extension across artificial chart edges.
- Prove triangular graph-coordinate transport by Fubini, interior mollification and weak chain rules.

### 179. lem:finite-box-extension-embedding

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:local-weak-difference-quotients`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:finite-box-extension-embedding`.

- Construct local smooth density by positive normal translation and a smaller-radius mollifier; do not assume high-order traces.
- Solve the finite reflection system sum c_j (-j)^q=1 for 0<=q<m, and prove that matching jets remove boundary distributions.
- Use repeated coordinate fundamental theorems to prove the sufficient H^(d+k) to C^k bound; no imported domain Sobolev embedding.
- Use a finite smooth partition and bounded linear local extensions, separately for each finite order.

### 180. lem:neumann-boundary-h2

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:local-weak-difference-quotients`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:neumann-boundary-h2`.

- Keep general vector data G in H1: they are needed after tangential differentiation.
- Use the admissible test -delta_minus_h(eta^2 delta_h u), expand the shifted coefficient exactly and absorb with ellipticity.
- Recover the pure normal second derivative from the distributional equation; include dimension one.

### 181. prop:neumann-elliptic-finite-regularity

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:finite-box-extension-embedding`, `lem:local-weak-difference-quotients`, `lem:neumann-boundary-h2`, `lem:smooth-convex-exhaustion`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:neumann-elliptic-finite-regularity`.

- Induct on the order using f_a=partial_a f and G_a=partial_a G-(partial_a A) grad u; retain the unrestricted flat-face tests.
- Recover the highest pure normal derivative from the scalar equation only after the derivatives containing a tangent direction are available.
- Use the explicit graph-chart coefficient w J^-1 J^-T and finite chart norm comparisons.
- For finite spectral sums prove the H^(2r) bound by the L2 norms of A^j v, including the H1 self-test bound.

### 182. thm:actual-neumann-finite-smooth-realization

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:finite-box-extension-embedding`, `prop:neumann-elliptic-finite-regularity`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:actual-neumann-finite-smooth-realization`.

- Begin with the actual compact-form eigenbasis and full weak Neumann tests.
- Derive the classical normal condition by rectangular integration in graph charts and arbitrary flat-face test values.
- Control spectral tails by Parseval and sup z^(r+q) exp(-s z); no eigenvalue-counting or summability assumption.
- Apply bounded finite-order extension operators to finite spectral sums and their time derivatives on a larger positive-time strip.
- Supply a C^k extension for each finite k; do not assert a single infinite-order extension theorem.
- Upgrade the actual essential contraction bound by closure continuity.

### 183. cor:actual-neumann-gradient-discharge

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:gradient-smooth-reduction`, `lem:smooth-neumann-bernstein`, `thm:actual-neumann-finite-smooth-realization`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:actual-neumann-gradient-discharge`.

- Check that C4 suffices for every derivative in the Bernstein calculation.
- Apply the existing inner-domain then changing-weight convergence argument to the newly constructed actual heat representative.
- Derive the full eigenfunction gradient bound by its actual heat identity and t=1/(2 lambda).

### 184. lem:neumann-quadratic-moment

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:actual-neumann-gradient-discharge`, `lem:positive-part-square-derivative`, `thm:actual-heat-stability`, `thm:actual-neumann-finite-smooth-realization`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:neumann-quadratic-moment`.

- Prove the smooth-domain quadratic supersolution inequality for all nonnegative full graph tests via nonnegative approximation.
- Use positive-part L2 differentiation from time zero, not an unproved uniform initial limit.
- Pass through the inner-domain and potential limits with the common constant 2d+2K diameter(D).
- Treat frontier starting points by uniform convergence of the quadratic inputs.

### 185. cor:neumann-continuous-heat-discharge

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:actual-neumann-gradient-discharge`, `lem:neumann-quadratic-moment`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:neumann-continuous-heat-discharge`.

- Apply positivity to the explicit modulus bound epsilon+2M distance^2/r^2 and the quadratic moment inequality.
- Prove sup-norm strong continuity at zero and then joint continuity by the semigroup law.
- Split off one fixed positive heat step to map L2 derivatives boundedly into closure-continuous Lipschitz functions.
- Retain the actual all-tests weak equations; no normal derivative at corners is asserted.

### 186. prop:wing-bound

Proposed location: `HotSpots/Wings/Confinement.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:wing-barrier-explicit`, `lem:wing-geometry-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:wing-bound`.

- Supply the actual relative Lipschitz bound separately, then perform the explicit absorption.

### 187. cor:core-wing-pointwise-discharge

Proposed location: `HotSpots/Wings/SpectralLimit.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:actual-neumann-gradient-discharge`, `cor:core-spectral-discharge`, `cor:odd-eigenfunction-normalization`, `cor:wing-simple-odd`, `lem:fixed-domain-uniform-upgrade`, `prop:wing-bound`, `thm:wing-spectral-l2`.

Prerequisite packages: `basic-analysis`, `weak-neumann-form`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:core-wing-pointwise-discharge`.

- Apply the full Neumann bound before using the positive-half mixed orientation; no general mixed regularity theorem is used.
- Use eigenvalue convergence to fix the uniform relative Lipschitz constant before ell varies.
- Combine the wing absorption bound with a fixed core local-volume lower bound to bound full probability-L2-normalized suprema.
- Upgrade the signed core L2 limit uniformly and prove convergence of the full maxima before rescaling.
- Keep full-cylinder precompactness distinct from identification of the wing profile.

### 188. lem:barrel-outer-zero-extension

Proposed location: `HotSpots/Barrel/OuterTrace.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:barrel-ray-slices`, `lem:compact-interior-approximation`, `prop:barrel-outer-trace-explicit`.

Prerequisite packages: `basic-analysis`, `weak-neumann-form`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:barrel-outer-zero-extension`.

- Use a positive concave Lipschitz radius and the actual radial parameter trace kernel.
- Prove the collar estimate from the AC identity with zero terminal trace, keeping constants fixed for each p.
- Cut off near the outer graph and show the derivative error tends to zero in the full graph norm.
- Extend both components by zero into D times R^p; retain unrestricted base-boundary tests.

### 189. prop:barrel-heat-residual-weak

Proposed location: `HotSpots/Barrel/HeatLift.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:neumann-continuous-heat-discharge`, `lem:barrel-outer-zero-extension`.

Prerequisite packages: `basic-analysis`, `weak-neumann-form`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:barrel-heat-residual-weak`.

- Use ordinary unweighted base heat, even when the input eigenfunction is weighted.
- Prove graph membership and joint measurability for the time-composed weak gradient.
- Extend outer-zero tests to the fixed cylinder before applying the full-test base heat identity fiberwise.
- Integrate in the fiber coordinates and cancel the first time derivatives to obtain the exact residual.
- Keep the epsilon-dependent derivative constants fixed before taking p to infinity.

### 190. lem:changing

Proposed location: `HotSpots/Foundations/DomainSobolev.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:changing`.

- Track uniformly comparable densities, changing means and weak lower semicontinuity.

### 191. lem:weights

Proposed location: `HotSpots/Barrel/Geometry.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:weights`.

- Normalize both densities and retain uniform positive comparison bounds.

### 192. lem:rayleigh-equality

Proposed location: `HotSpots/Foundations/NeumannSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:rayleigh-equality`.

- Vary the nonnegative Rayleigh quadratic and restore arbitrary tests by subtracting means.

### 193. prop:barrel-spectrum

Proposed location: `HotSpots/Barrel/RadialSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:changing`, `lem:energy`, `lem:radial-density-estimates`, `lem:rayleigh-equality`, `prop:radial-pullback-explicit`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:barrel-spectrum`.

- Apply only after actual geometry, lifted Rayleigh test, angular projection and radial energy are supplied.
- Use joint subsequences to exclude multiplicity and a nonzero correlation to orient the full limit.

### 194. cor:actual-barrel-spectral-discharge

Proposed location: `HotSpots/Barrel/RadialSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:convex-neumann-realization`, `lem:angular-exclusion-explicit`, `lem:changing`, `lem:geometry`, `lem:radial-density-estimates`, `lem:weights`, `prop:barrel-spectrum`, `prop:radial-pullback-explicit`, `thm:convex-smooth-density`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:actual-barrel-spectral-discharge`.

- Prove lifted base-test graph membership by smooth approximation, fiber Fubini and closedness.
- Center with the actual changing marginal and prove the denominator tends to one.
- Apply the full variational characterization for the upper eigenvalue bound.
- Supply actual angular projection, radial energy, averaged weak derivative and fixed-base compactness before the existing spectral convergence argument.

### 195. lem:limits

Proposed location: `HotSpots/Assembly/Extrema.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:limits`.

- Use compact attained signed maxima and a strictly positive limiting denominator.

### 196. prop:heatlift

Proposed location: `HotSpots/Barrel/HeatLift.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:geometry`, `lem:limits`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:heatlift`.

- Supply the actual mixed trace kernel, residual and full comparison premises from later application corollaries.
- Take p to infinity before removing the time regularization.
- Use the full fixed pullback and both boundary pieces for the signed maxima.

### 197. cor:barrel-uniform-heat-discharge

Proposed location: `HotSpots/Barrel/HeatLift.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:actual-barrel-spectral-discharge`, `cor:actual-neumann-gradient-discharge`, `cor:barrel-mixed-realization-explicit`, `cor:barrel-residual-comparison-explicit`, `cor:neumann-continuous-heat-discharge`, `prop:barrel-barrier-control-explicit`, `prop:barrel-heat-residual-weak`, `prop:heatlift`.

Prerequisite packages: `basic-analysis`, `weak-neumann-form`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:barrel-uniform-heat-discharge`.

- Instantiate the actual spectral/angular/radial prerequisites for a fixed admissible finite base.
- Derive the uniform trace-average bound from the dimension-independent gradient estimate and integral (1-s) d beta_p=1/(p+1).
- Bound the trace maxima by the normalized compactness contradiction on the fixed base.
- Apply the newly proved weak residual and closure heat continuity to the p then epsilon comparison.
- Use the fixed pullback and both boundary components for signed maxima and the positive denominator.
- This is the barrel interface for an actual given finite base; it does not construct a base with the required hot/cold ratio.

### 198. lem:neumann-two-point-contraction

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:neumann-continuous-heat-discharge`, `lem:convex-parabolic-comparison`, `thm:actual-neumann-finite-smooth-realization`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:neumann-two-point-contraction`.

- Use the actual positive-time classical heat and its established uniform initial continuity.
- Exclude a positive maximum at the diagonal, time zero and either spatial boundary with an explicit epsilon barrier.
- Use simultaneous coordinate translations to bound the Laplacian difference, then the monotone drift to obtain the exact exponential rate.

### 199. cor:actual-transverse-ou-mixing

Proposed location: `HotSpots/Core/ProductMixing.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:actual-neumann-gradient-discharge`, `lem:neumann-two-point-contraction`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:actual-transverse-ou-mixing`.

- Instantiate the actual weighted Neumann heat on the ball of radius 2 sqrt(n), with U=norm^2 and rho=2.
- Derive invariance from self-adjointness and Q_t 1=1.
- Split at time one, use the sharp gradient bound followed by two-point contraction, then integrate the diameter bound against pi_n.
- Do not infer existence or stationarity of a reflected path from this operator result.

### 200. lem:analytic-mixed-comparison

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:dirichlet-order-ideal`, `lem:positive-part-square-derivative`, `lem:spectral-heat-time-derivative`, `prop:cylinder-endpoint-trace`, `prop:resolvent-order-explicit`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:analytic-mixed-comparison`.

- Prove mixed/full resolvent domination with the actual positive-part trace kernel, then pass by Euler limits.
- Admit Dirichlet comparisons only using the proved order ideal.
- Prove parabolic comparison from L2 time differentiation and initial L2 order.
- Construct Duhamel by eigenbasis scalar identities and integrable-source approximation.

### 201. lem:analytic-product-heat

Proposed location: `HotSpots/Core/ProductMixing.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:actual-transverse-ou-mixing`, `cor:cylinder-mixed-realization`, `cor:interval-spectral-discharge`, `lem:projection-explicit`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:analytic-product-heat`.

- Prove product eigenidentities against every mixed graph test using AC slices, full smooth approximation and Fubini.
- Prove completeness by countably many fiber coefficients, without importing a tensor spectral theorem.
- Identify the actual operator, its positivity and contractions.
- Use analytic OU mixing to exclude nonconstant eigenvalues below two and combine with the uniform interval gap.
- Instantiate the existing reaction-factor projection identity with fiber operators, not a stochastic kernel.

### 202. lem:analytic-gaussian-pairing

Proposed location: `HotSpots/Core/ProductMixing.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:detector`, `lem:gaussstats`, `thm:actual-neumann-finite-smooth-realization`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:analytic-gaussian-pairing`.

- Use unnormalized restricted Gaussian measures for every variance in [1/2,1].
- Differentiate the Gaussian/actual-OU pairing and retain the boundary flux R(2-1/v_s) rho.
- Check positivity of that flux and pass endpoints through L2 continuity.
- Apply uniform static concentration only; make no path-staying assertion.

### 203. lem:analytic-interval-survival

Proposed location: `HotSpots/Core/IntervalSpectrum.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:actual-neumann-gradient-discharge`, `lem:analytic-mixed-comparison`, `prop:interval-uniform`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:analytic-interval-survival`.

- Use increasing smooth compatible approximations and the scalar derivative minimum argument.
- Identify odd extension with mixed heat via resolvents and apply the actual sharp full gradient bound.
- Check the positive reflecting flux and killed-end value of the explicit exponential supersolution.
- Use the supplied uniform interval projection for the baseline survival bound.

### 204. prop:analytic-core-normalization

Proposed location: `HotSpots/Core/Normalization.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:core-wing-pointwise-discharge`, `lem:analytic-gaussian-pairing`, `lem:analytic-interval-survival`, `lem:analytic-mixed-comparison`, `lem:analytic-product-heat`, `lem:core-mass-explicit`, `lem:core-mixed-explicit`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:analytic-core-normalization`.

- Use the actual maximum-one eigenfunction and its uniform full gradient bound.
- Control the product Rayleigh deficit by exceptional mass, then the full product spectral gap.
- Prove the longitudinal Lipschitz-spike bound and the exponential mean bound for g_n.
- Construct the positive core supersolution a_t(Q_t g+M), with integrable sharp OU gradient error.
- Evaluate at an actual maximum to prove the lower normalization bound.
- Use the exact weight-ratio test to place u_n in the product operator domain with bounded exceptional source.
- Apply Duhamel and the restricted Gaussian pairing before evaluating the integrated identity at x=A.
- Keep the discarded Gaussian mass and uniformity in variance.

### 205. prop:analytic-cold-bound

Proposed location: `HotSpots/Core/ColdBound.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:core-wing-pointwise-discharge`, `lem:analytic-interval-survival`, `lem:analytic-mixed-comparison`, `lem:core-cutoff-construction`, `lem:neumann-quadratic-moment`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:analytic-cold-bound`.

- Convert fixed statistic margins to an indicator bound by squared distance divided by n.
- Use actual full half-core quadratic moments and mixed/full domination.
- Make the moment constant independent of b and D_* only on a dimension tail chosen after them.
- Compare with constant-drift mixed interval survival and integrate the singular derivative bound.
- Choose tau first, b=4A/tau second, then D_* and finally n.

### 206. lem:analytic-ball-moments

Proposed location: `HotSpots/Foundations/NeumannHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:neumann-two-point-contraction`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:analytic-ball-moments`.

- Prove radial monotonicity by compatible increasing approximation and the radial derivative minimum argument.
- Treat the center by its zero radial derivative, never by division at r=0.
- Use invariant volume to obtain the boundary radial-deficit bound eight.
- Derive the heat variance identity on truncated positive-time intervals and pass the endpoints uniformly.

### 207. lem:analytic-boundary-detector

Proposed location: `HotSpots/Core/TransverseHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:analytic-ball-moments`, `lem:analytic-mixed-comparison`, `lem:detector`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:analytic-boundary-detector`.

- Verify smoothness of f composed with clipping because the detector vanishes near both breakpoints.
- Construct the free OU comparison by explicit finite Gaussian integrals.
- Radially flatten near the boundary and cut off near the origin.
- Compute the residual using R squared equals 4n and bound it by C(1+radial deficit)/n.
- Apply actual heat Duhamel and the boundary moment, then the operator Chebyshev inequality.
- Keep all constants uniform in n, boundary starts, times and alpha.

### 208. lem:analytic-interior-gaussian

Proposed location: `HotSpots/Core/TransverseHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:analytic-mixed-comparison`, `lem:gaussian-domain-integral`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:analytic-interior-gaussian`.

- Use actual Dirichlet/full domination.
- Prove the free Gaussian convolution tends to the bounded datum in L2.
- Check the explicit caloric exponential barrier and its boundary values.
- Admit the Dirichlet positive-part test by the explicit collar cutoff.
- Combine the weak inequalities before evaluating continuous representatives at zero.

### 209. lem:vector

Proposed location: `HotSpots/Core/Clipping.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:clipping`.

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:vector`.

- Use the Euclidean sum norm and n>0 for empirical statistics.

### 210. cor:analytic-transverse-estimates

Proposed location: `HotSpots/Core/TransverseHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `lem:analytic-ball-moments`, `lem:analytic-boundary-detector`, `lem:analytic-interior-gaussian`, `lem:vector`, `prop:analytic-cold-bound`, `prop:analytic-core-normalization`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:analytic-transverse-estimates`.

- Fix alpha before the detector, and tau before b, D_* and n.
- Use the hot average at variance 2T and the interior Gaussian comparison.
- Cover middle alpha by the smooth detector and large alpha by the radial deficit.
- Use the deterministic H-statistic identity at terminal clipping.
- Apply the same cold estimate to the longitudinal maximum r_n and retain all uniform suprema.

### 211. prop:transport

Proposed location: `HotSpots/Wings/Transport.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:transport`.

- Use the exact weighted test exp(ell Psi) eta and retain its fixed-ell admissibility.
- Pass gradients weakly and divide by the positive longitudinal coefficient only inside the wing.

### 212. cor:actual-wing-profile

Proposed location: `HotSpots/Wings/Transport.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:core-wing-pointwise-discharge`, `lem:bounded-flow-construction`, `lem:wing-flow-explicit`, `lem:wing-geometry-explicit`, `prop:characteristics-explicit`, `prop:transport`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `cor:actual-wing-profile`.

- Use actual full-cylinder precompactness and uniform core normalization.
- Every compact open-wing subset is eventually in the pure-wing region.
- Apply the exact weighted-test transport identity and the specialized radial-sign characteristic proof.
- Supply the latter flow premise by the explicit bounded-flow construction.
- Identify every cluster limit, then apply the quantitative clipping-flow estimate.
- Transfer ordinary heat on the fixed cylinder using its contraction and converging reaction factors.

### 213. prop:analytic-wing-heat

Proposed location: `HotSpots/Wings/BoundaryHeat.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:actual-wing-profile`, `cor:analytic-transverse-estimates`, `lem:analytic-product-heat`, `lem:neumann-quadratic-moment`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `prop:analytic-wing-heat`.

- Identify ordinary product heat using the full/full version of the product eigenbasis calculation.
- Use interval quadratic moments for endpoint localization at A+sqrt(m).
- Use fixed-n uniform continuity of the clipped profile, then transverse contraction.
- Cover the lateral face pointwise in the longitudinal coordinate before applying longitudinal heat.
- Localize each terminal endpoint by its moment bound uniformly for all times in [0,T].

### 214. thm:analytic-finite-base

Proposed location: `HotSpots/WeightedBase.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:actual-wing-profile`, `cor:analytic-transverse-estimates`, `prop:analytic-wing-heat`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:analytic-finite-base`.

- Apply the actual transverse estimates and the actual wing heat limits.
- Bound the early-time denominator by exp(lambda delta) and keep a strict late-time margin below one.
- Choose finite n, then m, then ell, meeting the ratio, eigenvalue, simplicity and positivity thresholds.
- Retain the neighborhood-Lipschitz convex potential requirement and signed maximum normalization.
- Freeze the entire finite base before the barrel dimension changes.

### 215. lem:finite

Proposed location: `HotSpots/Assembly/Arithmetic.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:finite`.

- Use strict error inequalities and natural subtraction only after k<=d.

### 216. lem:times

Proposed location: `HotSpots/Assembly/Arithmetic.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: No earlier supplement lemma named..

Prerequisite packages: `basic-analysis`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `lem:times`.

- Choose positive q with all explicit inequalities and split the error into thirds.

### 217. thm:analytic-main-assembly

Proposed location: `HotSpots/Main.lean`. Status: candidate_for_existing_api_composition; not_typechecked.

Dependencies: `cor:barrel-uniform-heat-discharge`, `cor:upper-gaussian-discharge`, `lem:finite`, `lem:isometry`, `lem:representatives`, `lem:times`, `prop:weak-eigen-bridge`, `thm:analytic-finite-base`.

Prerequisite packages: `basic-analysis`, `hilbert-spectral`.

Proof: [editable TeX](proofs/detailed_proofs.tex), stable label `thm:analytic-main-assembly`.

- Choose times, the finite weighted base, and the barrel error each with one third of eta.
- Use one barrel threshold for every p beyond it, then p=d-k for every sufficiently large d.
- Transport all weak-gradient and unrestricted H1-test identities to the exact Showcase Euclidean space.
- Retain a.e. simplicity for lower witnesses and signed closure/frontier maxima.
- Intersect the lower tail with fixed nonempty bounded ratio-set and upper tails before applying real-supremum laws.

## Prerequisite package meanings

- **basic-analysis**: Lebesgue integration, AC primitive/FTC, fundamental lemma for compact smooth tests, compactness and finite-dimensional calculus. Individual APIs require checking; no domain PDE theory is included.
- **ordinary-ode**: The needed bounded globally Lipschitz flow, uniqueness, finite-time extension, parameter estimates and compact-interval linear uniqueness are explicitly constructed in lem:bounded-flow-construction by uniform Picard iteration and an iterated integral inequality. Existing complete continuous-function spaces, Bochner integration and FTC suffice. No general global flow API is assumed.
- **local-lipschitz-calculus**: The pinned source contains Rademacher, Lipschitz integration by parts, real Lipschitz extension and smooth convolution differentiation. Local adaptation and the commutator are new problem-specific proof tasks.
- **interval-spectral-form**: Now constructed mathematically in prop:interval-spectral-realization and instantiated in cor:interval-spectral-discharge, from the exact weak-gradient graph, Riesz/compact spectral APIs and interval AC/Arzela-Ascoli. Formal implementation is still unverified. This does not identify a stochastic semigroup.
- **domain-sobolev**: The actual weak graph, convex smooth density/compactness, scalar chains, cylinder traces/gluing/parity, entrance zero extension and barrel parameter trace have explicit proofs. Wing upper tests use ambient smooth odd approximation, so no transverse H1 trace or trace extension operator is assumed. Broader boundary faces and pointwise regularity remain separate; do not claim all of input:sobolev. Compactly supported actual weak pairs now have a proved global zero extension and nonnegative compact smooth approximation. This is not a zero-extension theorem for arbitrary full Neumann functions.
- **core-spectral-form**: Actual mixed cylinder realization, a.e. positive simple lowest state, parity correspondence and the Gaussian-ball conditional variance proof supply core firstness. cor:core-wing-pointwise-discharge supplies continuous positive-half representatives and signed maximum-one normalization from the constructed full gradient estimate.
- **reflected-sde**: UNPROVED AND UNUSED by the current route in READY_ROUTE.md. The original reflected/killed path constructions are retained only for the alternative conditional stochastic proofs. Do not introduce them as axioms or as dependencies of the analytic construction.
- **stochastic-calculus**: UNPROVED AND UNUSED by the current route in READY_ROUTE.md. The needed lower conclusions now follow from analytic Gaussian pairings, weak supersolutions, quadratic heat moments and explicit caloric barriers.
- **transverse-heat-mixing**: The actual analytic weighted Neumann semigroup on B_(2 sqrt n), its invariant conditioned Gaussian law and the required C sqrt(n) exp(-2t) estimate are now proved in cor:actual-transverse-ou-mixing. A reflected path realization and its stationarity remain separate obligations.
- **diffusion-semigroup-identification**: UNPROVED AND UNUSED by the current route in READY_ROUTE.md. Every heat in the current proof is the actual variational operator; no transition process or expectation identity is imported.
- **wing-compactness**: Actual spectral confinement, eventual simplicity/oddness and the signed L2 limit are proved first. cor:core-wing-pointwise-discharge supplies full-cylinder uniform compactness and normalization, and cor:actual-wing-profile identifies every limit using the explicit bounded radial-sign flow and weak transport commutator. The actual ordinary heat applications are prop:analytic-wing-heat.
- **gaussian-calculus**: Existing finite-dimensional standard Gaussian/product measures, scalar densities and moments, linear-isometry invariance, finite-dimensional calculus and dominated integration. The variance inequality itself is proved in the supplement, not assumed as a missing spectral theorem.
- **polar-measure**: Pinned Mathlib Measure.toSphere, its positive finite total mass and measurePreserving_homeomorphUnitSphereProd. Normalize by p times the unit-ball volume and use volumeIoiPow(p-1). Check subtype comap, zero exceptional set and product-factor order.
- **weak-neumann-form**: The exact weak Neumann eigenfunction identity on the indicated domain, with all domain H1 pairs admitted as tests. For angular exclusion, the eigenfunction is given; no existence, positivity, mixed-core realization or min-max theorem is used.
- **hilbert-spectral**: Existing L2 completeness, Hilbert 2-norm products and closed subspaces, Riesz/adjoint, compact self-adjoint eigenspace theorem, Hilbert basis/Parseval, and elementary compactness. The resolvent, spectral ordering, min-max and form-domain consequences are proved explicitly in the supplement; no domain compact embedding is included in this package.
- **convex-domain-analysis**: Existing bounded-continuous L2 density for finite regular restricted volume, regularity under finite restriction, Haar change of variables for nonsingular linear maps and translations, smooth compact convolution differentiation, Fubini/Jensen, finite-dimensional compactness and elementary grids. Domain smooth density and compact inclusion are constructed in the supplement from these primitives; no domain extension or Rellich theorem is assumed. The local volume bound, separated-center convex cells and Nash inequality are now proved from finite compact ball covers, affine-subspace nullity and Haar ball scaling. No Nash or Sobolev embedding theorem is assumed.
- **smooth-neumann-realization**: The finite C4 realization needed by Bernstein is now constructed for the actual spectral heat in thm:actual-neumann-finite-smooth-realization, from local weak difference quotients, explicit finite reflection/embedding and elliptic estimates for finite spectral sums. No general elliptic theorem or infinite-order extension theorem is imported. The gradient, closure strong continuity and positive-time C derivatives are supplied by the following application corollaries. This does not construct a diffusion.
- **poisson-tail-comparison**: UNPROVED OPTIONAL ALTERNATIVE, no longer needed for the current main-theorem route: the restricted actual-Poisson superlevel comparison (P) in cor:upper-talenti-reduction. Its precise earlier contract is retained, but the proved Gaussian heat route supplies the needed upper bound without it. Do not create an axiom or implement this alternative merely to satisfy an obsolete dependency.

## Regeneration

From the project root, run the indexer, this plan builder, and then the main blueprint generator. They generate documentation and metadata only:

    python3 blueprint/tools/index_proof_expansions.py
    python3 blueprint/tools/build_proof_step_plan.py
    python3 blueprint/tools/build_blueprint.py

The canonical human-edited inputs are proofs/detailed_proofs.tex and proofs/expansion-specs.json. Preserve formal proof evidence outside generated files before regeneration.
